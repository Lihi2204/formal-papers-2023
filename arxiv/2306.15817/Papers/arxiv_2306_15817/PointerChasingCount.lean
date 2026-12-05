module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting and Base Bounds for `2-StepPointerChasing`

This module establishes the finite-function counting identities and base space/time lower bounds
(`1 ≤ S` for `n ≥ 21` and `n ≤ 4 * T` for `n ≥ 16`) used in the Borodin–Cook lower bound for
2-Step Pointer Chasing (Proposition 4.1, `main.tex:269-271`) of Yu and Zhan
(`arXiv:2306.15817`).
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Elementary combinatorial counting lemmas on `Fin n → Fin n` -/

/-- `r ^ r ≤ 4 ^ r * r!` for every `r : ℕ`, proved via `(1 + 1 / k) ^ k ≤ exp 1 ≤ 4`. -/
private theorem pow_self_le_four_pow_mul_factorial : ∀ r : ℕ, r ^ r ≤ 4 ^ r * r.factorial
  | 0 => by simp
  | r + 1 => by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hexp1_le4 : Real.exp 1 ≤ 4 := by
        have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
        have h2 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      have hstep : (r + 1) ^ r ≤ 4 * r ^ r := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hreal : ((r + 1 : ℝ) / (r : ℝ)) ^ r ≤ 4 := by
          have heq : (r + 1 : ℝ) / (r : ℝ) = 1 / (r : ℝ) + 1 := by field_simp [hr_pos.ne']; ring
          rw [heq]
          calc (1 / (r : ℝ) + 1) ^ r
              ≤ (Real.exp (1 / (r : ℝ))) ^ r :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) r
            _ = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; congr 1; field_simp [hr_pos.ne']
            _ ≤ 4 := hexp1_le4
        rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)] at hreal
        have hcast : (((r + 1) ^ r : ℕ) : ℝ) ≤ ((4 * r ^ r : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hcast
      have ih := pow_self_le_four_pow_mul_factorial r
      calc (r + 1) ^ (r + 1)
          = (r + 1) * (r + 1) ^ r := pow_succ' (r + 1) r
        _ ≤ (r + 1) * (4 * r ^ r) := Nat.mul_le_mul_left _ hstep
        _ = 4 * (r + 1) * r ^ r := by ring
        _ ≤ 4 * (r + 1) * (4 ^ r * r.factorial) := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (r + 1) * (r + 1).factorial := by rw [Nat.factorial_succ, pow_succ]; ring

/-- Elementary Chernoff-free binomial upper bound `r ^ r * q.choose r ≤ (4 * q) ^ r`. -/
theorem pow_self_mul_choose_le (q r : ℕ) : r ^ r * q.choose r ≤ (4 * q) ^ r := by
  by_cases hrq : r ≤ q
  · have hch : q.choose r * r.factorial ≤ q ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow q r
    have h1 := pow_self_le_four_pow_mul_factorial r
    have hmul : (r ^ r * q.choose r) * r.factorial ≤ (4 * q) ^ r * r.factorial := by
      calc (r ^ r * q.choose r) * r.factorial
          ≤ (4 ^ r * r.factorial * q.choose r) * r.factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ = 4 ^ r * (q.choose r * r.factorial) * r.factorial := by ring
        _ ≤ 4 ^ r * q ^ r * r.factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
        _ = (4 * q) ^ r * r.factorial := by rw [mul_pow]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hrq), mul_zero]
    exact Nat.zero_le _

/-- For `B ≥ 6`, `2 ^ B ≤ B!`. -/
theorem two_pow_le_factorial : ∀ {B : ℕ}, 6 ≤ B → 2 ^ B ≤ B.factorial
  | B, hB => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hB
    induction k with
    | zero => decide
    | succ k ih =>
      have hk : 2 ≤ 6 + k + 1 := by omega
      calc 2 ^ (6 + (k + 1)) = 2 * 2 ^ (6 + k) := by rw [← add_assoc, pow_succ']
        _ ≤ (6 + k + 1) * (6 + k).factorial := Nat.mul_le_mul hk (ih (by omega))
        _ = (6 + (k + 1)).factorial := by rw [← add_assoc, Nat.factorial_succ]

/-- Split functions `(U : Finset α) → β` along a subset `I ⊆ U` to count those landing in
`T x` for every `x ∈ I`: cardinality is `(∏ x ∈ I, (T x).card) * |β| ^ (|U| - |I|)`. -/
theorem card_subfun_landing_in {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (U I : Finset α) (hIU : I ⊆ U) (T : α → Finset β) :
    (Finset.univ.filter fun f : U → β ↦ ∀ x : U, x.1 ∈ I → f x ∈ T x.1).card =
      (∏ x ∈ I, (T x).card) * (Fintype.card β) ^ (U.card - I.card) := by
  let S : U → Finset β := fun x ↦ if x.1 ∈ I then T x.1 else Finset.univ
  have heq : (Finset.univ.filter fun f : U → β ↦ ∀ x : U, x.1 ∈ I → f x ∈ T x.1) =
      Fintype.piFinset S := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · intro hf x; by_cases hx : x.1 ∈ I <;> simp [hx, hf x]
    · intro hf x hx; simpa [hx] using hf x
  rw [heq, Fintype.card_piFinset]
  let IU : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ I
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : U ↦ x.1 ∈ I)]
  congr 1
  · have h1 : (∏ x ∈ IU, (S x).card) = ∏ x ∈ IU, (T x.1).card :=
      Finset.prod_congr rfl fun x hx ↦ by simp [S, (Finset.mem_filter.mp hx).2]
    change (∏ x ∈ IU, (S x).card) = _
    rw [h1]
    refine Finset.prod_bij (fun (x : U) _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, hIU ha⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · have h2 : (∏ x ∈ Finset.univ.filter (fun x : U ↦ x.1 ∉ I), (S x).card) =
        ∏ _x ∈ Finset.univ.filter (fun x : U ↦ x.1 ∉ I), Fintype.card β :=
      Finset.prod_congr rfl fun x hx ↦ by simp [S, (Finset.mem_filter.mp hx).2]
    have hcard_not : (Finset.univ.filter fun x : U ↦ x.1 ∉ I).card = U.card - I.card := by
      have hcard_in : IU.card = I.card := by
        refine Finset.card_bij (fun (x : U) _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun a ha ↦ ⟨⟨a, hIU ha⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset U)) (fun x : U ↦ x.1 ∈ I)
      rw [Finset.card_univ, Fintype.card_coe] at hadd
      change IU.card + _ = U.card at hadd
      omega
    rw [h2, Finset.prod_const, hcard_not]

/-- Bijection between `(Fin n → β)` and `((Q → β) × ((univ \ Q) → β))` for fiberwise counting. -/
def mergeRestrict {n : ℕ} {β : Type*} (Q : Finset (Fin n))
    (g : Q → β) (h : (Finset.univ \ Q : Finset (Fin n)) → β) (x : Fin n) : β :=
  if hx : x ∈ Q then g ⟨x, hx⟩ else h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩

/-- Restricting `mergeRestrict Q g h` to an element of `Q` yields `g`. -/
theorem mergeRestrict_of_mem {n : ℕ} {β : Type*} (Q : Finset (Fin n))
    (g : Q → β) (h : (Finset.univ \ Q : Finset (Fin n)) → β) {x : Fin n} (hx : x ∈ Q) :
    mergeRestrict Q g h x = g ⟨x, hx⟩ :=
  dite_eq_left hx

/-- Restricting `mergeRestrict Q g h` outside `Q` yields `h`. -/
theorem mergeRestrict_of_notMem {n : ℕ} {β : Type*} (Q : Finset (Fin n))
    (g : Q → β) (h : (Finset.univ \ Q : Finset (Fin n)) → β) {x : Fin n} (hx : x ∉ Q) :
    mergeRestrict Q g h x = h ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ :=
  dite_eq_right hx

/-- Evaluating `mergeRestrict Q g h` at `u : univ \ Q` yields `h u`. -/
theorem mergeRestrict_coe_sdiff {n : ℕ} {β : Type*} (Q : Finset (Fin n))
    (g : Q → β) (h : (Finset.univ \ Q : Finset (Fin n)) → β)
    (u : (Finset.univ \ Q : Finset (Fin n))) :
    mergeRestrict Q g h u.1 = h u :=
  dite_eq_right (Finset.mem_sdiff.mp u.2).2

/-- Decompose a filtered count over `Fin n → β` into fibers over `Q → β` and `(univ \ Q) → β`. -/
theorem card_filter_eq_sum_restrict {n : ℕ} {β : Type*} [Fintype β]
    (Q : Finset (Fin n)) (P : (Fin n → β) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ g : Q → β,
        (Finset.univ.filter fun h : (Finset.univ \ Q : Finset (Fin n)) → β ↦
          P (mergeRestrict Q g h)).card := by
  let U : Finset (Fin n) := Finset.univ \ Q
  let e : ((Q → β) × (U → β)) ≃ (Fin n → β) :=
    { toFun := fun p ↦ mergeRestrict Q p.1 p.2
      invFun := fun f ↦ (fun x ↦ f x.1, fun x ↦ f x.1)
      left_inv := fun ⟨g, h⟩ ↦ Prod.ext
        (funext fun x ↦ dite_eq_left x.2)
        (funext fun x ↦ dite_eq_right (Finset.mem_sdiff.mp x.2).2)
      right_inv := fun f ↦ funext fun x ↦ by
        by_cases hx : x ∈ Q
        · exact dite_eq_left hx
        · exact dite_eq_right hx }
  have h1 : (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : (Q → β) × (U → β) ↦ P (e p)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv e.symm fun f ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply])
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.card_filter]; rfl

/-- Sequential prefix counting bound: given `Q, I ⊆ Fin n` with `I ⊆ Q`, the number of
functions `f : Fin n → Fin n` such that every `x ∈ I` collides with an earlier `x' ∈ Q`
(`x' < x` and `f x' = f x`) is at most `Q.card ^ I.card * n ^ (n - I.card)`. -/
theorem card_repeat_subset_le {n : ℕ} (Q I : Finset (Fin n)) :
    (Finset.univ.filter fun f : Fin n → Fin n ↦
      ∀ x ∈ I, ∃ x' ∈ Q, x' < x ∧ f x' = f x).card ≤
      Q.card ^ I.card * n ^ (n - I.card) := by
  have hpref : ∀ m ≤ n,
      let Im := I.filter fun x ↦ x.val < m
      (Finset.univ.filter fun f : Fin m → Fin n ↦
        ∀ (x : Fin n) (hx : x.val < m), x ∈ I →
          ∃ (x' : Fin n) (hx' : x'.val < x.val),
            x' ∈ Q ∧ f ⟨x'.val, hx'.trans hx⟩ = f ⟨x.val, hx⟩).card ≤
        Q.card ^ Im.card * n ^ (m - Im.card) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm0 : m < n := hm
      let Im := I.filter fun x ↦ x.val < m
      let Im1 := I.filter fun x ↦ x.val < m + 1
      let P0 : (Fin m → Fin n) → Prop := fun g ↦
        ∀ (x : Fin n) (hx : x.val < m), x ∈ I →
          ∃ (x' : Fin n) (hx' : x'.val < x.val),
            x' ∈ Q ∧ g ⟨x'.val, hx'.trans hx⟩ = g ⟨x.val, hx⟩
      let P1 : (Fin (m + 1) → Fin n) → Prop := fun f ↦
        ∀ (x : Fin n) (hx : x.val < m + 1), x ∈ I →
          ∃ (x' : Fin n) (hx' : x'.val < x.val),
            x' ∈ Q ∧ f ⟨x'.val, hx'.trans hx⟩ = f ⟨x.val, hx⟩
      let xm : Fin n := ⟨m, hm0⟩
      -- Split `f : Fin (m + 1) → Fin n` into `Fin.snoc g a` (`g : Fin m → Fin n`, `a : Fin n`).
      let snocEquiv : ((Fin m → Fin n) × Fin n) ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun f ↦ (Fin.init f, f (Fin.last m))
          left_inv := fun ⟨g, a⟩ ↦ Prod.ext (by simp) (by simp)
          right_inv := fun f ↦ Fin.snoc_init_self f }
      have hcard_snoc : (Finset.univ.filter P1).card =
          ∑ g ∈ Finset.univ.filter P0,
            (Finset.univ.filter fun a : Fin n ↦ P1 (Fin.snoc g a)).card := by
        have h1 : (Finset.univ.filter P1).card =
            (Finset.univ.filter fun p : (Fin m → Fin n) × Fin n ↦ P1 (Fin.snoc p.1 p.2)).card := by
          rw [← Fintype.card_coe, ← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquiv snocEquiv.symm fun f ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change P1 f ↔ P1 (snocEquiv (snocEquiv.symm f))
            rw [snocEquiv.apply_symm_apply])
        rw [h1, Finset.card_filter, Fintype.sum_prod_type]
        have hzero : ∀ g : Fin m → Fin n, g ∉ Finset.univ.filter P0 →
            (∑ a : Fin n, if P1 (Fin.snoc g a) then 1 else 0) = 0 := by
          intro g hg
          refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun hp1 ↦ hg ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun x hx hxI ↦ ?_⟩
          obtain ⟨x', hx', hx'Q, heq⟩ := hp1 x (Nat.lt_succ_of_lt hx) hxI
          refine ⟨x', hx', hx'Q, ?_⟩
          have hc1 : (⟨x'.val, hx'.trans (Nat.lt_succ_of_lt hx)⟩ : Fin (m + 1)) =
              (⟨x'.val, hx'.trans hx⟩ : Fin m).castSucc := rfl
          have hc2 : (⟨x.val, Nat.lt_succ_of_lt hx⟩ : Fin (m + 1)) =
              (⟨x.val, hx⟩ : Fin m).castSucc := rfl
          rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
          exact heq
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P0)) (fun g _ ↦ hzero g)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.card_filter]
      have hIm_le : Im.card ≤ m := by
        calc Im.card ≤ (Finset.univ.filter fun x : Fin n ↦ x.val < m).card :=
              Finset.card_le_card fun x hx ↦
                Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
          _ = (Finset.univ.map ⟨fun i : Fin m ↦ (⟨i.val, i.isLt.trans hm0⟩ : Fin n),
                fun i j h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)⟩).card := by
              congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
              exact ⟨fun h ↦ ⟨⟨x.val, h⟩, rfl⟩, by rintro ⟨i, hi⟩; exact hi ▸ i.isLt⟩
          _ = m := by simp
      change (Finset.univ.filter P1).card ≤ Q.card ^ Im1.card * n ^ (m + 1 - Im1.card)
      rw [hcard_snoc]
      by_cases hxm : xm ∈ I
      · have hIm1 : Im1 = insert xm Im := by
          ext x
          simp only [Im1, Im, xm, Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hxI, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨hxI, h⟩
            · exact Or.inl h
          · rintro (heq | ⟨hxI, hlt⟩)
            · have hxeq : x = xm := Fin.ext heq
              exact ⟨hxeq ▸ hxm, by omega⟩
            · exact ⟨hxI, Nat.lt_succ_of_lt hlt⟩
        have hIm1_card : Im1.card = Im.card + 1 := by
          rw [hIm1, Finset.card_insert_of_notMem (by simp [Im, xm])]
        have hfib : ∀ g ∈ Finset.univ.filter P0,
            (Finset.univ.filter fun a : Fin n ↦ P1 (Fin.snoc g a)).card ≤ Q.card := by
          intro g _
          let Qprev : Finset (Fin m) :=
            Finset.univ.filter fun i : Fin m ↦ (⟨i.val, i.isLt.trans hm0⟩ : Fin n) ∈ Q
          have hsub : (Finset.univ.filter fun a : Fin n ↦ P1 (Fin.snoc g a)) ⊆
              Qprev.image g := by
            intro a ha
            obtain ⟨x', hx', hx'Q, heq⟩ := (Finset.mem_filter.mp ha).2 xm (Nat.lt_succ_self m) hxm
            have hx'm : x'.val < m := hx'
            have hc1 : (⟨x'.val, hx'.trans (Nat.lt_succ_self m)⟩ : Fin (m + 1)) =
                (⟨x'.val, hx'm⟩ : Fin m).castSucc := rfl
            have hc2 : (⟨xm.val, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
            rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact Finset.mem_image.mpr ⟨⟨x'.val, hx'm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx'Q⟩, heq⟩
          have hQprev : Qprev.card ≤ Q.card := by
            rw [← Finset.card_image_of_injective Qprev
              (f := fun i : Fin m ↦ (⟨i.val, i.isLt.trans hm0⟩ : Fin n))
              (fun i j h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))]
            exact Finset.card_le_card fun x hx ↦ by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.mp hi).2
          exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hQprev
        calc (∑ g ∈ Finset.univ.filter P0,
              (Finset.univ.filter fun a : Fin n ↦ P1 (Fin.snoc g a)).card)
            ≤ ∑ _g ∈ Finset.univ.filter P0, Q.card := Finset.sum_le_sum hfib
          _ = (Finset.univ.filter P0).card * Q.card := by simp
          _ ≤ (Q.card ^ Im.card * n ^ (m - Im.card)) * Q.card :=
              Nat.mul_le_mul_right _ (ih hm0.le)
          _ = Q.card ^ Im1.card * n ^ (m + 1 - Im1.card) := by
              rw [hIm1_card, show m + 1 - (Im.card + 1) = m - Im.card by omega, pow_succ]
              ring
      · have hIm1 : Im1 = Im := by
          ext x
          simp only [Im1, Im, Finset.mem_filter]
          refine ⟨fun ⟨hxI, hlt⟩ ↦ ⟨hxI, ?_⟩, fun ⟨hxI, hlt⟩ ↦ ⟨hxI, Nat.lt_succ_of_lt hlt⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exact (hxm ((Fin.ext h : x = xm) ▸ hxI)).elim
        calc (∑ g ∈ Finset.univ.filter P0,
              (Finset.univ.filter fun a : Fin n ↦ P1 (Fin.snoc g a)).card)
            ≤ ∑ _g ∈ Finset.univ.filter P0, n :=
              Finset.sum_le_sum fun _ _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          _ = (Finset.univ.filter P0).card * n := by simp
          _ ≤ (Q.card ^ Im.card * n ^ (m - Im.card)) * n :=
              Nat.mul_le_mul_right _ (ih hm0.le)
          _ = Q.card ^ Im1.card * n ^ (m + 1 - Im1.card) := by
              rw [hIm1, show m + 1 - Im.card = m - Im.card + 1 by omega, pow_succ]
              ring
  have hfull := hpref n le_rfl
  dsimp only at hfull
  have hIn : (I.filter fun x : Fin n ↦ x.val < n) = I :=
    Finset.filter_eq_self.mpr fun x _ ↦ x.isLt
  rw [hIn] at hfull
  refine le_trans (Finset.card_le_card fun f hf ↦ ?_) hfull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  intro x _ hxI
  obtain ⟨x', hx'Q, hlt, heq⟩ := hf x hxI
  exact ⟨x', hlt, hx'Q, heq⟩

/-! ### Auxiliary space and time bounds: `1 ≤ S` (for `n ≥ 21`) and `n ≤ 4 * T` (for `n ≥ 16`) -/

/-- No width-`1` (`S = 0`) deterministic oblivious layered branching program (of any time `T`)
can compute `twoStepPointerChasing` on at least `1 / 2` of all inputs `f : Fin n → Fin n`
when `n ≥ 21`. -/
theorem one_le_space_of_det_oblivious_twoPC {n S T : ℕ} (hn : 21 ≤ n)
    (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n))
    (hTS : P.HasTimeSpace S T) (hobl : P.IsOblivious)
    (hgood : n ^ n ≤ 2 * (Finset.univ.filter fun f : Fin n → Fin n ↦
      P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)).card) :
    1 ≤ S := by
  by_contra hS0
  have hSeq : S = 0 := by omega
  subst hSeq
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let x₀ : Fin n := ⟨0, by omega⟩
  have hw1 : ∀ t : Fin (P.time + 1), P.width t = 1 := fun t ↦
    le_antisymm ((P.hasTimeSpace_iff.mp hTS).2 t) (P.width_pos t)
  let v₀ : (t : Fin P.time) → Fin (P.width t.castSucc) := fun t ↦ ⟨0, P.width_pos t.castSucc⟩
  have hsub : ∀ (t : Fin P.time) (v : Fin (P.width t.castSucc)), v = v₀ t := fun t v ↦
    Fin.ext (by have hv : v.val < 1 := v.isLt.trans_eq (hw1 t.castSucc); dsimp [v₀]; omega)
  -- At `S = 0`, outputs for coordinate `x₀` depend purely additively on the pairs `(i, f i)`.
  let emits0 : Fin n → Fin n → Finset (Fin n) := fun i a ↦
    Finset.univ.filter fun y : Fin n ↦
      ∃ t : Fin P.time, P.obliviousQuery hobl t = i ∧ (x₀, y) ∈ P.emit t (v₀ t) a
  have hmem0 : ∀ (f : Fin n → Fin n) (y : Fin n),
      (x₀, y) ∈ P.pathOutputs f ↔ ∃ i : Fin n, y ∈ emits0 i (f i) := by
    intro f y
    rw [P.mem_pathOutputs_iff]
    simp only [emits0, Finset.mem_filter, Finset.mem_univ, true_and, P.mem_stepOutputs_iff]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨P.obliviousQuery hobl t, t, rfl, ?_⟩
      have hst : P.stateAt f t.castSucc = v₀ t := hsub t _
      have hq : P.query t (v₀ t) = P.obliviousQuery hobl t := P.query_eq_obliviousQuery hobl t _
      rwa [hst, hq] at ht
    · rintro ⟨i, t, rfl, ht⟩
      refine ⟨t, ?_⟩
      have hst : P.stateAt f t.castSucc = v₀ t := hsub t _
      have hq : P.query t (v₀ t) = P.obliviousQuery hobl t := P.query_eq_obliviousQuery hobl t _
      rwa [hst, hq]
  let A : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter fun a ↦ (emits0 i a).Nonempty
  let yOf : Fin n → Fin n → Fin n := fun i a ↦
    if h : (emits0 i a).Nonempty then h.choose else x₀
  let G : Finset (Fin n → Fin n) := Finset.univ.filter fun f : Fin n → Fin n ↦
    P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)
  have hsound : ∀ f ∈ G, ∀ i : Fin n, f i ∈ A i → f (f x₀) = yOf i (f i) := by
    intro f hf i hfi
    have hne : (emits0 i (f i)).Nonempty := (Finset.mem_filter.mp hfi).2
    have hy : yOf i (f i) ∈ emits0 i (f i) := by
      dsimp only [yOf]; rw [dite_eq_left hne]; exact hne.choose_spec
    have hmem : (x₀, yOf i (f i)) ∈ P.pathOutputs f := (hmem0 f _).mpr ⟨i, hy⟩
    rw [(Finset.mem_filter.mp hf).2, LayeredBranchingProgram.mem_vecGraph,
      twoStepPointerChasing_apply] at hmem
    exact hmem.symm
  have hcomp : ∀ f ∈ G, ∃ i : Fin n, f i ∈ A i := by
    intro f hf
    have hmem : (x₀, f (f x₀)) ∈ P.pathOutputs f := by
      rw [(Finset.mem_filter.mp hf).2, LayeredBranchingProgram.mem_vecGraph,
        twoStepPointerChasing_apply]
    obtain ⟨i, hi⟩ := (hmem0 f _).mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f (f x₀), hi⟩⟩⟩
  -- Helper counting `#{f ∈ piFinset S | f (f x₀) = y}` when `S x₀ = univ` and `∀ z ≠ i, 3*|S z| ≥
  -- n`.
  have hbox_count : ∀ (i : Fin n) (hi : i ≠ x₀) (S : Fin n → Finset (Fin n)) (y : Fin n),
      S x₀ = Finset.univ → (∀ z : Fin n, z ≠ i → n ≤ 3 * (S z).card) →
      n * ((Fintype.piFinset S).filter fun f : Fin n → Fin n ↦ f (f x₀) = y).card ≤
        5 * (Fintype.piFinset S).card := by
    intro i hi S y hSx0 hSlarge
    have hpart : ((Fintype.piFinset S).filter fun f : Fin n → Fin n ↦ f (f x₀) = y).card =
        ∑ z : Fin n, ((Fintype.piFinset S).filter fun f : Fin n → Fin n ↦
          f x₀ = z ∧ f z = y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hf, hy⟩ ↦ ⟨f x₀, hf, rfl, hy⟩, by rintro ⟨z, hf, rfl, hy⟩; exact ⟨hf, hy⟩⟩
      · intro z₁ _ z₂ _ hne
        exact Finset.disjoint_left.mpr fun f h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hterm_any : ∀ z : Fin n,
        n * ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y).card ≤
          (Fintype.piFinset S).card := by
      intro z
      let Sz : Fin n → Finset (Fin n) := Function.update S x₀ {z}
      have hsub_z : ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y) ⊆
          Fintype.piFinset Sz := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfS, hfx0, _⟩
        rw [Fintype.mem_piFinset] at hfS ⊢
        intro w
        by_cases hw : w = x₀
        · subst hw; simp [Sz, hfx0]
        · simpa [Sz, Function.update_of_ne hw] using hfS w
      have hcard_z : n * (Fintype.piFinset Sz).card = (Fintype.piFinset S).card := by
        rw [Fintype.card_piFinset, Fintype.card_piFinset,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀),
          ← Finset.mul_prod_erase Finset.univ (fun w ↦ (S w).card) (Finset.mem_univ x₀)]
        simp only [Sz, Function.update_self, Finset.card_singleton, one_mul, hSx0,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
      exact (Nat.mul_le_mul_left n (Finset.card_le_card hsub_z)).trans_eq hcard_z
    have hterm_other : ∀ z : Fin n, z ≠ x₀ → z ≠ i →
        n ^ 2 * ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y).card ≤
          3 * (Fintype.piFinset S).card := by
      intro z hzx hzi
      by_cases hyS : y ∈ S z
      · let Szy : Fin n → Finset (Fin n) := Function.update (Function.update S x₀ {z}) z {y}
        have hsub_zy : ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y) ⊆
            Fintype.piFinset Szy := by
          intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfS, hfx0, hfz⟩
          rw [Fintype.mem_piFinset] at hfS ⊢
          intro w
          by_cases hwz : w = z
          · subst hwz; simp [Szy, hfz]
          · by_cases hwx : w = x₀
            · subst hwx; simp [Szy, Function.update_of_ne hwz, hfx0]
            · simpa [Szy, Function.update_of_ne hwz, Function.update_of_ne hwx] using hfS w
        have hprod : n * (S z).card * (Fintype.piFinset Szy).card =
            (Fintype.piFinset S).card := by
          have hmem_z : z ∈ Finset.univ.erase x₀ :=
            Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩
          rw [Fintype.card_piFinset, Fintype.card_piFinset,
            ← Finset.mul_prod_erase Finset.univ (fun w ↦ (Szy w).card) (Finset.mem_univ x₀),
            ← Finset.mul_prod_erase (Finset.univ.erase x₀) (fun w ↦ (Szy w).card) hmem_z,
            ← Finset.mul_prod_erase Finset.univ (fun w ↦ (S w).card) (Finset.mem_univ x₀),
            ← Finset.mul_prod_erase (Finset.univ.erase x₀) (fun w ↦ (S w).card) hmem_z]
          have h1 : (Szy x₀).card = 1 := by simp [Szy, Function.update_of_ne hzx.symm]
          have h2 : (Szy z).card = 1 := by simp [Szy]
          have h3 : (S x₀).card = n := by rw [hSx0, Finset.card_univ, Fintype.card_fin]
          have hrest : (∏ w ∈ (Finset.univ.erase x₀).erase z, (Szy w).card) =
              ∏ w ∈ (Finset.univ.erase x₀).erase z, (S w).card :=
            Finset.prod_congr rfl fun w hw ↦ by
              have hwz : w ≠ z := Finset.ne_of_mem_erase hw
              have hwx : w ≠ x₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
              simp [Szy, Function.update_of_ne hwz, Function.update_of_ne hwx]
          rw [h1, h2, h3, hrest]; ring
        calc n ^ 2 * ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y).card
            ≤ n ^ 2 * (Fintype.piFinset Szy).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_zy)
          _ = n * n * (Fintype.piFinset Szy).card := by ring
          _ ≤ n * (3 * (S z).card) * (Fintype.piFinset Szy).card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (hSlarge z hzi))
          _ = 3 * (n * (S z).card * (Fintype.piFinset Szy).card) := by ring
          _ = 3 * (Fintype.piFinset S).card := by rw [hprod]
      · have hemp : ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
          rcases Finset.mem_filter.mp hf with ⟨hfS, _, hfz⟩
          exact hyS (hfz ▸ (Fintype.mem_piFinset.mp hfS) z)
        rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    -- Multiply `hpart` by `n ^ 2` and sum over `{x₀, i}` (`≤ 2 n |Box|`) and the rest (`≤ 3 n
    -- |Box|`).
    suffices hn2 : n ^ 2 * ((Fintype.piFinset S).filter fun f ↦ f (f x₀) = y).card ≤
        n * (5 * (Fintype.piFinset S).card) by
      rw [sq, mul_assoc] at hn2
      exact Nat.le_of_mul_le_mul_left hn2 (by omega)
    rw [hpart, Finset.mul_sum]
    let pair : Finset (Fin n) := {x₀, i}
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ pair)]
    have hs1 : (∑ z ∈ Finset.univ.filter (· ∈ pair),
          n ^ 2 * ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y).card) ≤
        2 * n * (Fintype.piFinset S).card := by
      calc _ ≤ ∑ _z ∈ Finset.univ.filter (· ∈ pair), n * (Fintype.piFinset S).card := by
              refine Finset.sum_le_sum fun z _ ↦ ?_
              rw [sq, mul_assoc]; exact Nat.mul_le_mul_left n (hterm_any z)
        _ = (Finset.univ.filter (· ∈ pair)).card * (n * (Fintype.piFinset S).card) := by simp
        _ ≤ 2 * (n * (Fintype.piFinset S).card) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Finset.filter_univ_mem]
            exact Finset.card_le_two
        _ = 2 * n * (Fintype.piFinset S).card := by ring
    have hs2 : (∑ z ∈ Finset.univ.filter (· ∉ pair),
          n ^ 2 * ((Fintype.piFinset S).filter fun f ↦ f x₀ = z ∧ f z = y).card) ≤
        3 * n * (Fintype.piFinset S).card := by
      calc _ ≤ ∑ _z ∈ Finset.univ.filter (· ∉ pair), 3 * (Fintype.piFinset S).card := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have hnot : z ∉ pair := (Finset.mem_filter.mp hz).2
              simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              exact hterm_other z hnot.1 hnot.2
        _ = (Finset.univ.filter (· ∉ pair)).card * (3 * (Fintype.piFinset S).card) := by simp
        _ ≤ n * (3 * (Fintype.piFinset S).card) :=
            Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
        _ = 3 * n * (Fintype.piFinset S).card := by ring
    linarith
  -- Case split on whether some `i₀ ≠ x₀` has `3 * |A i₀| ≥ 2 * n`.
  by_cases hheavy : ∃ i₀ : Fin n, i₀ ≠ x₀ ∧ 2 * n ≤ 3 * (A i₀).card
  · obtain ⟨i₀, hi₀, hA0⟩ := hheavy
    -- On each fiber `f i₀ = a` with `a ∈ A i₀`, at most `5 n ^ (n - 2)` inputs are in `G`,
    -- leaving at least `(n - 5) n ^ (n - 2)` inputs outside `G`.
    let Gc : Finset (Fin n → Fin n) := Finset.univ \ G
    have hfiber_bad : ∀ a ∈ A i₀,
        (n - 5) * n ^ (n - 2) ≤ (Gc.filter fun f ↦ f i₀ = a).card := by
      intro a ha
      let Sa : Fin n → Finset (Fin n) := Function.update (fun _ ↦ Finset.univ) i₀ {a}
      have hSa_card : (Fintype.piFinset Sa).card = n ^ (n - 1) := by
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [Sa, Function.update_self, Finset.card_singleton, one_mul]
        have hrest : (∏ w ∈ Finset.univ.erase i₀, (Function.update
            (fun _ : Fin n ↦ (Finset.univ : Finset (Fin n))) i₀ {a} w).card) =
            ∏ _w ∈ Finset.univ.erase i₀, n :=
          Finset.prod_congr rfl fun w hw ↦ by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
        rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hG_in : (G.filter fun f ↦ f i₀ = a) ⊆
          (Fintype.piFinset Sa).filter fun f ↦ f (f x₀) = yOf i₀ a := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfG, hfa⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, ?_⟩
        · by_cases hw : w = i₀
          · subst hw; simp [Sa, hfa]
          · simp [Sa, Function.update_of_ne hw]
        · rw [← hfa]; exact hsound f hfG i₀ (hfa ▸ ha)
      have hub := hbox_count i₀ hi₀ Sa (yOf i₀ a)
        (by simp [Sa, Function.update_of_ne hi₀.symm])
        (fun z hzi ↦ by simp [Sa, Function.update_of_ne hzi]; omega)
      have hG_le : (G.filter fun f ↦ f i₀ = a).card ≤ 5 * n ^ (n - 2) := by
        have h1 : n * (G.filter fun f ↦ f i₀ = a).card ≤ n * (5 * n ^ (n - 2)) := by
          calc n * (G.filter fun f ↦ f i₀ = a).card
              ≤ 5 * (Fintype.piFinset Sa).card :=
                (Nat.mul_le_mul_left n (Finset.card_le_card hG_in)).trans hub
            _ = 5 * n ^ (n - 1) := by rw [hSa_card]
            _ = n * (5 * n ^ (n - 2)) := by
                have : n - 1 = (n - 2) + 1 := by omega
                rw [this, pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hpart_a : (G.filter fun f ↦ f i₀ = a).card + (Gc.filter fun f ↦ f i₀ = a).card =
          n ^ (n - 1) := by
        have hun : (G.filter fun f ↦ f i₀ = a) ∪ (Gc.filter fun f ↦ f i₀ = a) =
            Fintype.piFinset Sa := by
          ext f
          simp only [Gc, Sa, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_univ, true_and, Fintype.mem_piFinset]
          constructor
          · rintro (⟨_, hfa⟩ | ⟨_, hfa⟩) w <;>
              (by_cases hw : w = i₀; · subst hw; simp [hfa]
               · simp [Function.update_of_ne hw])
          · intro hf
            have hfa : f i₀ = a := by simpa using hf i₀
            by_cases hfG : f ∈ G
            · exact Or.inl ⟨hfG, hfa⟩
            · exact Or.inr ⟨hfG, hfa⟩
        have hdisj : Disjoint (G.filter fun f ↦ f i₀ = a) (Gc.filter fun f ↦ f i₀ = a) :=
          Finset.disjoint_left.mpr fun f h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
        rw [← Finset.card_union_of_disjoint hdisj, hun, hSa_card]
      have hn1 : n ^ (n - 1) = n * n ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]; rw [pow_succ']
      have hsub5 : (n - 5) * n ^ (n - 2) + 5 * n ^ (n - 2) = n ^ (n - 1) := by
        rw [hn1, ← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hGc_lb : (A i₀).card * ((n - 5) * n ^ (n - 2)) ≤ Gc.card := by
      have hdisj : Set.PairwiseDisjoint (A i₀ : Set (Fin n))
          (fun a ↦ Gc.filter fun f ↦ f i₀ = a) := fun a _ b _ hne ↦
        Finset.disjoint_left.mpr fun f h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc (A i₀).card * ((n - 5) * n ^ (n - 2))
          = ∑ _a ∈ A i₀, (n - 5) * n ^ (n - 2) := by simp
        _ ≤ ∑ a ∈ A i₀, (Gc.filter fun f ↦ f i₀ = a).card := Finset.sum_le_sum hfiber_bad
        _ = ((A i₀).biUnion fun a ↦ Gc.filter fun f ↦ f i₀ = a).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ Gc.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
            Finset.filter_subset _ _)
    have h6Gc : 3 * n ^ n < 6 * Gc.card := by
      have hn_split : n ^ n = n * (n * n ^ (n - 2)) := by
        calc n ^ n = n ^ ((n - 2) + 2) := congrArg (n ^ ·) (by omega)
          _ = n * (n * n ^ (n - 2)) := by rw [pow_add]; ring
      have h1 : 4 * n * (n - 5) * n ^ (n - 2) ≤ 6 * Gc.card := by
        calc 4 * n * (n - 5) * n ^ (n - 2)
            = 2 * (2 * n) * ((n - 5) * n ^ (n - 2)) := by ring
          _ ≤ 2 * (3 * (A i₀).card) * ((n - 5) * n ^ (n - 2)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA0)
          _ = 6 * ((A i₀).card * ((n - 5) * n ^ (n - 2))) := by ring
          _ ≤ 6 * Gc.card := Nat.mul_le_mul_left 6 hGc_lb
      have h2 : 3 * n * n < 4 * n * (n - 5) := by
        have hlt : 3 * n < 4 * (n - 5) := by omega
        calc 3 * n * n = n * (3 * n) := by ring
          _ < n * (4 * (n - 5)) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = 4 * n * (n - 5) := by ring
      have hpos : 0 < n ^ (n - 2) := pow_pos (by omega) _
      calc 3 * n ^ n = (3 * n * n) * n ^ (n - 2) := by rw [hn_split]; ring
        _ < (4 * n * (n - 5)) * n ^ (n - 2) := Nat.mul_lt_mul_of_pos_right h2 hpos
        _ ≤ 6 * Gc.card := h1
    have hsum : G.card + Gc.card = n ^ n := by
      dsimp only [Gc]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
      exact Nat.add_sub_of_le ((Finset.card_le_univ G).trans_eq (by simp))
    change n ^ n ≤ 2 * G.card at hgood
    omega
  · -- All `i ≠ x₀` satisfy `3 * |A i| < 2 * n`, so `3 * |univ \ A i| ≥ n + 1 ≥ n`!
    push Not at hheavy
    have hcomp_large : ∀ i : Fin n, i ≠ x₀ → n ≤ 3 * (Finset.univ \ A i).card := by
      intro i hi
      have hlt := hheavy i hi
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hle : (A i).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    -- Partition `G` into `G0 = {f ∈ G | ∀ i ≠ x₀, f i ∉ A i}` and `G1 = G \ G0`.
    let G0 : Finset (Fin n → Fin n) := G.filter fun f ↦ ∀ i : Fin n, i ≠ x₀ → f i ∉ A i
    let G1 : Finset (Fin n → Fin n) := G.filter fun f ↦ ∃ i : Fin n, i ≠ x₀ ∧ f i ∈ A i
    have hG_le : G.card ≤ G0.card + G1.card := by
      refine (Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_union_le G0 G1)
      by_cases h : ∀ i : Fin n, i ≠ x₀ → f i ∉ A i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h⟩)
      · push Not at h
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h⟩)
    -- Bound `G0.card ≤ 2 * n ^ (n - 1)`: every `f ∈ G0` satisfies `f x₀ ∈ A x₀` so `f(f x₀) = yOf
    -- x₀ (f x₀)`.
    have hG0_le : G0.card ≤ 2 * n ^ (n - 1) := by
      have hsub0 : G0 ⊆ Finset.univ.biUnion fun a : Fin n ↦
          Finset.univ.filter fun f : Fin n → Fin n ↦ f x₀ = a ∧ (a ≠ x₀ → f a = yOf x₀ a) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfG, hnone⟩
        obtain ⟨i, hfi⟩ := hcomp f hfG
        have hix : i = x₀ := by by_contra hne; exact hnone i hne hfi
        subst hix
        exact Finset.mem_biUnion.mpr ⟨f x₀, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ ↦ hsound f hfG x₀ hfi⟩⟩
      calc G0.card ≤ ∑ a : Fin n, (Finset.univ.filter fun f : Fin n → Fin n ↦
              f x₀ = a ∧ (a ≠ x₀ → f a = yOf x₀ a)).card :=
            (Finset.card_le_card hsub0).trans Finset.card_biUnion_le
        _ = (Finset.univ.filter fun f : Fin n → Fin n ↦ f x₀ = x₀).card +
            ∑ a ∈ Finset.univ.erase x₀,
              (Finset.univ.filter fun f : Fin n → Fin n ↦ f x₀ = a ∧ f a = yOf x₀ a).card := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
            congr 1
            · congr 1; ext f; simp
            · refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hne : a ≠ x₀ := Finset.ne_of_mem_erase ha
              congr 1; ext f; simp [hne]
        _ ≤ n ^ (n - 1) + ∑ _a ∈ Finset.univ.erase x₀, n ^ (n - 2) := by
            refine Nat.add_le_add ?_ (Finset.sum_le_sum fun a ha ↦ ?_)
            · have h1 := card_subfun_landing_in (Finset.univ : Finset (Fin n)) {x₀}
                (Finset.subset_univ _) (fun _ ↦ {x₀})
              simp only [Finset.prod_singleton, Finset.card_singleton, one_mul, Finset.card_univ,
                Fintype.card_fin] at h1
              rw [← h1, ← Fintype.card_coe, ← Fintype.card_coe]
              exact (Fintype.card_congr (Equiv.subtypeEquiv
                { toFun := fun f (x : (Finset.univ : Finset (Fin n))) ↦ f x.1
                  invFun := fun g x ↦ g ⟨x, Finset.mem_univ x⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
                fun f ↦ by simp)).le
            · have hne : a ≠ x₀ := Finset.ne_of_mem_erase ha
              let T : Fin n → Finset (Fin n) := fun w ↦ if w = x₀ then {a} else {yOf x₀ a}
              have h1 := card_subfun_landing_in (Finset.univ : Finset (Fin n)) {x₀, a}
                (Finset.subset_univ _) T
              have hprod1 : (∏ w ∈ ({x₀, a} : Finset (Fin n)), (T w).card) = 1 :=
                Finset.prod_eq_one fun w _ ↦ by dsimp [T]; split_ifs <;> simp
              rw [hprod1, one_mul, Finset.card_univ, Fintype.card_fin,
                Finset.card_pair hne.symm] at h1
              rw [← h1, ← Fintype.card_coe, ← Fintype.card_coe]
              exact (Fintype.card_congr (Equiv.subtypeEquiv
                { toFun := fun f (x : (Finset.univ : Finset (Fin n))) ↦ f x.1
                  invFun := fun g x ↦ g ⟨x, Finset.mem_univ x⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
                fun f ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
                    Finset.mem_insert, Finset.mem_singleton, T]
                  constructor
                  · rintro ⟨h1, h2⟩ w _ (rfl | rfl)
                    · simp [h1]
                    · simp [hne, h2]
                  · intro h
                    exact ⟨by simpa using h x₀ trivial (Or.inl rfl),
                      by simpa [hne] using h a trivial (Or.inr rfl)⟩)).le
        _ ≤ 2 * n ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
            have hmul : (n - 1) * n ^ (n - 2) ≤ n ^ (n - 1) := by
              calc (n - 1) * n ^ (n - 2) ≤ n * n ^ (n - 2) := Nat.mul_le_mul_right _ (by omega)
                _ = n ^ (n - 1) := by
                    conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega]; rw [pow_succ']
            omega
    -- Bound `n * G1.card ≤ 5 * n ^ n` by partitioning on the minimum `i ≠ x₀` with `f i ∈ A i`.
    let boxS : Fin n → Fin n → Fin n → Finset (Fin n) := fun i a w ↦
      if w = i then {a}
      else if w < i ∧ w ≠ x₀ then Finset.univ \ A w
      else Finset.univ
    let pairs : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p ↦ p.1 ≠ x₀ ∧ p.2 ∈ A p.1
    have hboxes_disj : Set.PairwiseDisjoint (pairs : Set (Fin n × Fin n))
        (fun p ↦ Fintype.piFinset (boxS p.1 p.2)) := by
      rintro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
      rw [Fintype.mem_piFinset] at hf₁ hf₂
      rcases Finset.mem_filter.mp h₁ with ⟨_, hi₁x, ha₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, hi₂x, ha₂⟩
      have hfi₁ : f i₁ = a₁ := by simpa [boxS] using hf₁ i₁
      have hfi₂ : f i₂ = a₂ := by simpa [boxS] using hf₂ i₂
      by_cases hii : i₁ = i₂
      · subst hii; exact hne (Prod.ext rfl (hfi₁.symm.trans hfi₂))
      · rcases lt_or_gt_of_ne hii with hlt | hlt
        · have hnot := hf₂ i₁
          dsimp only [boxS] at hnot
          rw [ite_eq_right hii, ite_eq_left ⟨hlt, hi₁x⟩] at hnot
          exact (Finset.mem_sdiff.mp hnot).2 (hfi₁ ▸ ha₁)
        · have hnot := hf₁ i₂
          dsimp only [boxS] at hnot
          rw [ite_eq_right (Ne.symm hii), ite_eq_left ⟨hlt, hi₂x⟩] at hnot
          exact (Finset.mem_sdiff.mp hnot).2 (hfi₂ ▸ ha₂)
    have hG1_cov : G1 ⊆ pairs.biUnion fun p ↦
        (Fintype.piFinset (boxS p.1 p.2)).filter fun f ↦ f (f x₀) = yOf p.1 p.2 := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfG, hex⟩
      let hits : Finset (Fin n) := Finset.univ.filter fun i ↦ i ≠ x₀ ∧ f i ∈ A i
      have hne : hits.Nonempty := by
        obtain ⟨i, h1, h2⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩⟩
      let i0 := hits.min' hne
      rcases (Finset.mem_filter.mp (Finset.min'_mem hits hne)).2 with ⟨hi0x, hfi0⟩
      refine Finset.mem_biUnion.mpr ⟨(i0, f i0),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0x, hfi0⟩,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, hsound f hfG i0 hfi0⟩⟩
      dsimp only [boxS]
      split_ifs with hwi hlt
      · subst hwi; exact Finset.mem_singleton_self _
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hfw ↦ ?_⟩
        exact not_le_of_gt hlt.1 (Finset.min'_le hits w
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt.2, hfw⟩))
      · exact Finset.mem_univ _
    have hG1_le : G1.card ≤ 5 * n ^ (n - 1) := by
      have hnG1 : n * G1.card ≤ n * (5 * n ^ (n - 1)) := by
        calc n * G1.card
            ≤ n * ∑ p ∈ pairs, ((Fintype.piFinset (boxS p.1 p.2)).filter
                fun f ↦ f (f x₀) = yOf p.1 p.2).card :=
              Nat.mul_le_mul_left n ((Finset.card_le_card hG1_cov).trans Finset.card_biUnion_le)
          _ = ∑ p ∈ pairs, n * ((Fintype.piFinset (boxS p.1 p.2)).filter
                fun f ↦ f (f x₀) = yOf p.1 p.2).card := Finset.mul_sum _ _ _
          _ ≤ ∑ p ∈ pairs, 5 * (Fintype.piFinset (boxS p.1 p.2)).card := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpx : p.1 ≠ x₀ := (Finset.mem_filter.mp hp).2.1
              refine hbox_count p.1 hpx (boxS p.1 p.2) (yOf p.1 p.2) ?_ ?_
              · simp [boxS, hpx.symm]
              · intro z hzi
                dsimp only [boxS]; rw [ite_eq_right hzi]
                split_ifs with hz
                · exact hcomp_large z hz.2
                · rw [Finset.card_univ, Fintype.card_fin]; omega
          _ = 5 * (pairs.biUnion fun p ↦ Fintype.piFinset (boxS p.1 p.2)).card := by
              rw [← Finset.mul_sum, Finset.card_biUnion hboxes_disj]
          _ ≤ 5 * n ^ n := by
              refine Nat.mul_le_mul_left 5 ?_
              exact (Finset.card_le_univ _).trans_eq (by simp)
          _ = n * (5 * n ^ (n - 1)) := by
              have hnn1 : n ^ n = n * n ^ (n - 1) := by
                calc n ^ n = n ^ ((n - 1) + 1) := congrArg (n ^ ·) (by omega)
                  _ = n * n ^ (n - 1) := pow_succ' n (n - 1)
              rw [hnn1]; ring
      exact Nat.le_of_mul_le_mul_left hnG1 (by omega)
    have h2G : 2 * G.card ≤ 14 * n ^ (n - 1) := by omega
    have hnn : n ^ n = n * n ^ (n - 1) := by
      calc n ^ n = n ^ ((n - 1) + 1) := congrArg (n ^ ·) (by omega)
        _ = n * n ^ (n - 1) := pow_succ' n (n - 1)
    have hgt : 14 * n ^ (n - 1) < n * n ^ (n - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    change n ^ n ≤ 2 * G.card at hgood
    omega

/-- Any deterministic oblivious branching program computing `twoStepPointerChasing` on at least
`1 / 2` of all inputs `f : Fin n → Fin n` (`n ≥ 16`) satisfies `n ≤ 4 * T`. -/
theorem time_lb_of_det_oblivious_twoPC {n S T : ℕ} (hn : 16 ≤ n)
    (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n))
    (hTS : P.HasTimeSpace S T) (hobl : P.IsOblivious)
    (hgood : n ^ n ≤ 2 * (Finset.univ.filter fun f : Fin n → Fin n ↦
      P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)).card) :
    n ≤ 4 * T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hPt_le : P.time ≤ T := (P.hasTimeSpace_iff.mp hTS).1
  suffices h : n ≤ 4 * P.time from h.trans (Nat.mul_le_mul_left 4 hPt_le)
  by_contra! hlt
  let Q : Finset (Fin n) := Finset.univ.image (P.obliviousQuery hobl)
  have hQ_card : 4 * Q.card < n := by
    have : Q.card ≤ P.time := Finset.card_image_le.trans_eq (by simp)
    omega
  let U : Finset (Fin n) := Finset.univ \ Q
  have hU_card : U.card = n - Q.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ : U := ⟨hU_ne.choose, hU_ne.choose_spec⟩
  let IsGood : (Fin n → Fin n) → Prop := fun f ↦
    P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)
  -- For fixed `g : Q → Fin n`, all extensions `mergeRestrict Q g h` emit the exact same output set!
  have hfib : ∀ g : Q → Fin n,
      2 * (Finset.univ.filter fun h : U → Fin n ↦ IsGood (mergeRestrict Q g h)).card <
        n ^ U.card := by
    intro g
    let S_g := Finset.univ.filter fun h : U → Fin n ↦ IsGood (mergeRestrict Q g h)
    by_cases hne : S_g.Nonempty
    · let h1 := hne.choose
      have hh1 : IsGood (mergeRestrict Q g h1) := (Finset.mem_filter.mp hne.choose_spec).2
      let y₀ : Fin n := twoStepPointerChasing (mergeRestrict Q g h1) x₀.1
      have hsub : S_g ⊆ Finset.univ.filter fun h : U → Fin n ↦
          mergeRestrict Q g h (mergeRestrict Q g h x₀.1) = y₀ := by
        intro h hh
        have hhG : IsGood (mergeRestrict Q g h) := (Finset.mem_filter.mp hh).2
        have hout : P.pathOutputs (mergeRestrict Q g h) =
            P.pathOutputs (mergeRestrict Q g h1) :=
          P.pathOutputs_congr_of_isOblivious hobl fun t ↦ by
            have hq : P.obliviousQuery hobl t ∈ Q :=
              Finset.mem_image_of_mem _ (Finset.mem_univ t)
            simp [mergeRestrict, hq]
        have hmem : (x₀.1, y₀) ∈ P.pathOutputs (mergeRestrict Q g h) := by
          rw [hout, hh1, LayeredBranchingProgram.mem_vecGraph]
        rw [hhG, LayeredBranchingProgram.mem_vecGraph, twoStepPointerChasing_apply] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hmem.symm⟩
      -- Count `h : U → Fin n` with `f(h x₀) = y₀`: either `h x₀ ∈ Q ∪ {x₀}` or `h x₀ = z ∈ U \
      -- {x₀}`
      -- with `h z = y₀`.
      have hcnt : (Finset.univ.filter fun h : U → Fin n ↦
          mergeRestrict Q g h (mergeRestrict Q g h x₀.1) = y₀).card ≤
          (Q.card + 2) * n ^ (U.card - 1) := by
        have hx0_notQ : x₀.1 ∉ Q := (Finset.mem_sdiff.mp x₀.2).2
        let E1 := Finset.univ.filter fun h : U → Fin n ↦ h x₀ ∈ insert x₀.1 Q
        let E2' := (Finset.univ.erase x₀).biUnion fun z : U ↦
          Finset.univ.filter fun h : U → Fin n ↦ h x₀ = z.1 ∧ h z = y₀
        have hcov : (Finset.univ.filter fun h : U → Fin n ↦
            mergeRestrict Q g h (mergeRestrict Q g h x₀.1) = y₀) ⊆ E1 ∪ E2' := by
          intro h hh
          have heq := (Finset.mem_filter.mp hh).2
          have hfx0 : mergeRestrict Q g h x₀.1 = h x₀ := dite_eq_right hx0_notQ
          rw [hfx0] at heq
          by_cases h1 : h x₀ ∈ insert x₀.1 Q
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩)
          · simp only [Finset.mem_insert, not_or] at h1
            have hzU : h x₀ ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1.2⟩
            let z : U := ⟨h x₀, hzU⟩
            have hzx : z ≠ x₀ := fun e ↦ h1.1 (congrArg Subtype.val e)
            rw [mergeRestrict, dite_eq_right h1.2] at heq
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
              Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ h, rfl, heq⟩⟩)
        have hE1 : E1.card ≤ (Q.card + 1) * n ^ (U.card - 1) := by
          have hc := card_subfun_landing_in U {x₀.1} (Finset.singleton_subset_iff.mpr x₀.2)
            (fun _ ↦ insert x₀.1 Q)
          simp only [Finset.prod_singleton, Finset.card_singleton, Fintype.card_fin] at hc
          have hsame : E1 = Finset.univ.filter
              fun h : U → Fin n ↦ ∀ w : U, w.1 ∈ ({x₀.1} : Finset (Fin n)) →
                h w ∈ insert x₀.1 Q := by
            ext h; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton]
            exact ⟨fun hh w hw ↦ Subtype.ext hw ▸ hh, fun hh ↦ hh x₀ rfl⟩
          rw [hsame, hc]
          exact Nat.mul_le_mul_right _ (Finset.card_insert_le _ _)
        have hE2 : E2'.card ≤ n ^ (U.card - 1) := by
          have hpair : ∀ z ∈ Finset.univ.erase x₀,
              (Finset.univ.filter fun h : U → Fin n ↦ h x₀ = z.1 ∧ h z = y₀).card =
                n ^ (U.card - 2) := by
            intro z hz
            have hzx : z.1 ≠ x₀.1 := fun e ↦ (Finset.ne_of_mem_erase hz) (Subtype.ext e)
            have hIU : ({x₀.1, z.1} : Finset (Fin n)) ⊆ U := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw
              · exact x₀.2
              · rw [Finset.mem_singleton.mp hw]; exact z.2
            let Tz : Fin n → Finset (Fin n) := fun w ↦ if w = x₀.1 then {z.1} else {y₀}
            have hc := card_subfun_landing_in U {x₀.1, z.1} hIU Tz
            have hp1 : (∏ w ∈ ({x₀.1, z.1} : Finset (Fin n)), (Tz w).card) = 1 :=
              Finset.prod_eq_one fun w _ ↦ by dsimp [Tz]; split_ifs <;> simp
            rw [hp1, one_mul, Fintype.card_fin, Finset.card_pair hzx.symm] at hc
            rw [← hc]; congr 1; ext h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Tz]
            constructor
            · rintro ⟨h1, h2⟩ w (hw | hw)
              · have hwe : w = x₀ := Subtype.ext hw; subst hwe; simp [h1]
              · have hwe : w = z := Subtype.ext hw; subst hwe; simp [hzx, h2]
            · intro hh
              exact ⟨by simpa using hh x₀ (Or.inl rfl), by simpa [hzx] using hh z (Or.inr rfl)⟩
          calc E2'.card ≤ ∑ z ∈ Finset.univ.erase x₀,
                (Finset.univ.filter fun h : U → Fin n ↦ h x₀ = z.1 ∧ h z = y₀).card :=
                Finset.card_biUnion_le
            _ = (U.card - 1) * n ^ (U.card - 2) := by
                rw [Finset.sum_congr rfl hpair, Finset.sum_const,
                  Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
                  Fintype.card_coe, smul_eq_mul]
            _ ≤ n * n ^ (U.card - 2) := Nat.mul_le_mul_right _ (by omega)
            _ = n ^ (U.card - 1) := by
                conv_rhs => rw [show U.card - 1 = (U.card - 2) + 1 by omega]; rw [pow_succ']
        calc _ ≤ E1.card + E2'.card := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
          _ ≤ (Q.card + 2) * n ^ (U.card - 1) := by
              have : (Q.card + 1) * n ^ (U.card - 1) + n ^ (U.card - 1) =
                (Q.card + 2) * n ^ (U.card - 1) := by ring
              omega
      have hlt_n : 2 * (Q.card + 2) < n := by omega
      calc 2 * S_g.card ≤ 2 * ((Q.card + 2) * n ^ (U.card - 1)) :=
            Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans hcnt)
        _ = (2 * (Q.card + 2)) * n ^ (U.card - 1) := by ring
        _ < n * n ^ (U.card - 1) :=
            Nat.mul_lt_mul_of_pos_right hlt_n (pow_pos (by omega) _)
        _ = n ^ U.card := by
            conv_rhs => rw [show U.card = (U.card - 1) + 1 by omega]; rw [pow_succ']
    · have hemp : S_g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change 2 * S_g.card < n ^ U.card
      rw [hemp, Finset.card_empty, mul_zero]
      exact pow_pos (by omega) _
  have htot : 2 * (Finset.univ.filter IsGood).card < n ^ n := by
    rw [card_filter_eq_sum_restrict Q IsGood, Finset.mul_sum]
    calc (∑ g : Q → Fin n,
          2 * (Finset.univ.filter fun h : U → Fin n ↦ IsGood (mergeRestrict Q g h)).card)
        < ∑ _g : Q → Fin n, n ^ U.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ hfib g
      _ = n ^ Q.card * n ^ U.card := by simp
      _ = n ^ n := by rw [← pow_add, hU_card, Nat.add_sub_of_le (by omega)]
  change n ^ n ≤ 2 * (Finset.univ.filter IsGood).card at hgood
  omega

end Papers.arxiv_2306_15817
