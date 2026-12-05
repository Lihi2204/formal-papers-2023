module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex-Like Code Construction and Asymptotic List-Recovery Lower Bound

Formalizes Section 5 (`list-dec-constr.tex`) and
`\label{thm:informal-lb}` (`intro.tex`) of `arXiv:2309.01800v1`:
`balancedCols`, `simplexCode`, `constrConst`, `balancedCols_card`,
`balancedCols_card_mul_factorial`, `simplexCode_card`, `constrConst_eq_partition_sum`,
`constrConst_pos`, `card_balancedCols_filter_eq`, `multinomial_ratio_asymp`,
`codeConstruction_avgOut_eq`, `exists_listRecoverable_simplexCode`, and
`exists_code_listRecoverable_inv_eps`.

## Formalization Notes

- `\label{thm:list-dec-qary-postplotkin-constr}` (`list-dec-constr.tex`) and
  `\label{thm:informal-lb}` (`intro.tex`) omit `ℓ < L` (present in `\label{thm:informal-ub}` and
  required for positivity: at `q = 3, ℓ = 2, L = 2`, `constrConst 3 2 2 = 0` and no `(p, 2, 2)`
  code of size `≥ 2` exists). Both theorems are formalized under `1 ≤ ℓ`, `ℓ < q`, and `ℓ < L`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01800

open Finset Function
open scoped Nat

/-! ### 1. Balanced Columns, Simplex-Like Code, and Fiber Counting -/

/-- Balanced columns: length-`q * m` vectors over `Fin q` in which every symbol occurs `m`
times. -/
def balancedCols (q m : ℕ) : Finset (Fin (q * m) → Fin q) :=
  Finset.univ.filter fun v ↦ ∀ a : Fin q, (Finset.univ.filter fun i ↦ v i = a).card = m

theorem balancedCols_def (q m : ℕ) :
    balancedCols q m = Finset.univ.filter fun v ↦
      ∀ a : Fin q, (Finset.univ.filter fun i ↦ v i = a).card = m := rfl

@[simp, grind =]
theorem mem_balancedCols_iff {q m : ℕ} {v : Fin (q * m) → Fin q} :
    v ∈ balancedCols q m ↔ ∀ a : Fin q, (Finset.univ.filter fun i ↦ v i = a).card = m := by
  simp [balancedCols_def]

/-- Simplex-like codebook `C ⊆ [q]^n` of `q * m` codewords whose columns are all balanced
vectors of length `q * m` (`list-dec-constr.tex`, Section 5). -/
noncomputable def simplexCode (q m : ℕ) : Finset (Fin (balancedCols q m).card → Fin q) :=
  let e := (balancedCols q m).equivFin
  Finset.univ.image fun i : Fin (q * m) ↦ fun j ↦ (e.symm j).1 i

theorem simplexCode_def (q m : ℕ) :
    simplexCode q m = let e := (balancedCols q m).equivFin
      Finset.univ.image fun i : Fin (q * m) ↦ fun j ↦ (e.symm j).1 i := rfl

private def countSet (n q : ℕ) (f : Fin q → ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v ↦ ∀ a : Fin q, (Finset.univ.filter fun i ↦ v i = a).card = f a

private lemma mem_countSet_iff {n q : ℕ} {f : Fin q → ℕ} {v : Fin n → Fin q} :
    v ∈ countSet n q f ↔ ∀ a : Fin q, (Finset.univ.filter fun i ↦ v i = a).card = f a := by
  simp [countSet]

private lemma card_cons_filter {n q : ℕ} (a : Fin q) (w : Fin n → Fin q) (b : Fin q) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ (Fin.cons a w : Fin (n + 1) → Fin q) i = b).card =
      (if a = b then 1 else 0) + (Finset.univ.filter fun i : Fin n ↦ w i = b).card := by
  rw [card_filter, Fin.sum_univ_succ, Fin.cons_zero, card_filter]; simp only [Fin.cons_succ]

private lemma card_countSet (n q : ℕ) (f : Fin q → ℕ) (hsum : ∑ a : Fin q, f a = n) :
    (countSet n q f).card = Nat.multinomial Finset.univ f := by
  induction n generalizing f with
  | zero =>
    have hf0 : ∀ a, f a = 0 := fun a ↦ sum_eq_zero_iff.mp hsum a (mem_univ a)
    rw [Nat.multinomial_congr (g := fun _ ↦ 0) fun a _ ↦ hf0 a, show countSet 0 q f = Finset.univ
      from eq_univ_iff_forall.mpr fun _ ↦ mem_countSet_iff.mpr fun a ↦ by simp [hf0 a], card_univ]
    simp [Nat.multinomial]
  | succ n ih =>
    have hupd : ∀ a, 0 < f a → ∑ b : Fin q, Function.update f a (f a - 1) b = n := fun a _ ↦ by
      have h1 := add_sum_erase Finset.univ (Function.update f a (f a - 1)) (mem_univ a)
      have h2 := add_sum_erase Finset.univ f (mem_univ a)
      have h3 : ∑ b ∈ Finset.univ.erase a, Function.update f a (f a - 1) b =
          ∑ b ∈ Finset.univ.erase a, f b :=
        sum_congr rfl fun b hb ↦ update_of_ne (mem_erase.mp hb).1 _ f
      rw [update_self, h3] at h1; rw [← h2] at hsum; rw [← h1]; omega
    let step := (Finset.univ.filter (0 < f ·)).sigma
      fun a ↦ countSet n q (Function.update f a (f a - 1))
    have hcard_eq : (countSet (n + 1) q f).card = step.card := by
      refine (card_bij (fun p _ ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → Fin q)) ?_ ?_ ?_).symm
      · intro ⟨a, w⟩ hp
        simp only [step, mem_sigma, mem_filter, mem_univ, true_and, mem_countSet_iff] at hp
        refine mem_countSet_iff.mpr fun b ↦ ?_; rw [card_cons_filter, hp.2 b]
        rcases eq_or_ne b a with rfl | hba
        · simp only [↓reduceIte, update_self]
          have ha_pos : 0 < f b := hp.1
          omega
        · simp only [hba.symm, ↓reduceIte, update_of_ne hba, zero_add]
      · intro ⟨a₁, _⟩ _ ⟨a₂, _⟩ _ hEq
        have ha : a₁ = a₂ := by simpa using congrFun hEq 0
        subst ha; exact congrArg (Sigma.mk a₁) (funext fun i ↦ by simpa using congrFun hEq i.succ)
      · intro v hv; rw [mem_countSet_iff] at hv
        refine ⟨⟨v 0, Fin.tail v⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (hv (v 0)) ▸ card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩,
          mem_countSet_iff.mpr fun b ↦ ?_⟩, Fin.cons_self_tail v⟩
        have hvb := hv b; rw [← Fin.cons_self_tail v, card_cons_filter] at hvb
        rcases eq_or_ne b (v 0) with rfl | hbv
        · simp only [↓reduceIte, update_self] at hvb ⊢; omega
        · simp only [hbv.symm, ↓reduceIte, zero_add] at hvb
          rw [update_of_ne hbv, hvb]
    have hmul_id : ∀ a ∈ Finset.univ.filter (0 < f ·),
        (n + 1) * Nat.multinomial Finset.univ (Function.update f a (f a - 1)) =
          f a * Nat.multinomial Finset.univ f := fun a ha ↦ by
      let g := Function.update f a (f a - 1)
      have hprod_g : f a * ∏ b : Fin q, (g b)! = ∏ b : Fin q, (f b)! := by
        rw [← mul_prod_erase _ _ (mem_univ a), ← mul_prod_erase Finset.univ (fun b ↦ (f b)!)
          (mem_univ a), prod_congr rfl fun b hb ↦ congrArg Nat.factorial
          (update_of_ne (mem_erase.mp hb).1 _ f), ← mul_assoc]
        dsimp only [g]; rw [update_self, Nat.mul_factorial_pred (mem_filter.mp ha).2.ne']
      exact Nat.eq_of_mul_eq_mul_right (prod_pos fun _ _ ↦ Nat.factorial_pos _) <| by
        rw [mul_assoc, mul_comm (Nat.multinomial _ g), Nat.multinomial_spec,
          hupd a (mem_filter.mp ha).2, ← Nat.factorial_succ, ← hsum, ← Nat.multinomial_spec,
          ← hprod_g]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) <| by
      rw [hcard_eq, card_sigma, mul_sum, sum_congr rfl fun a ha ↦
        (congrArg ((n + 1) * ·) (ih _ (hupd a (mem_filter.mp ha).2))).trans (hmul_id a ha),
        Nat.succ_eq_add_one, ← hsum, sum_mul, sum_filter]
      exact sum_congr rfl fun a _ ↦ by split_ifs with ha <;> [rfl; simp [show f a = 0 by omega]]

/-- Number of balanced columns (`list-dec-constr.tex`). -/
theorem balancedCols_card (q m : ℕ) :
    (balancedCols q m).card = Nat.multinomial Finset.univ (fun _ : Fin q ↦ m) :=
  card_countSet (q * m) q (fun _ ↦ m) (by simp)

private lemma balancedCols_card_pos {q m : ℕ} : 0 < (balancedCols q m).card := by
  rw [balancedCols_card]; exact Nat.multinomial_pos _ _

/-- Factorial identity `(balancedCols q m).card * (m!)^q = (q * m)!`. -/
theorem balancedCols_card_mul_factorial (q m : ℕ) :
    (balancedCols q m).card * (m.factorial) ^ q = (q * m).factorial := by
  rw [balancedCols_card, mul_comm]
  simpa using Nat.multinomial_spec (Finset.univ : Finset (Fin q)) (fun _ : Fin q ↦ m)

/-- For `2 ≤ q` and `1 ≤ m`, `simplexCode q m` has cardinality `q * m`. -/
theorem simplexCode_card {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : (simplexCode q m).card = q * m := by
  classical
  rw [simplexCode_def]; let e := (balancedCols q m).equivFin
  obtain ⟨v₀, hv₀⟩ : (balancedCols q m).Nonempty := card_pos.mp balancedCols_card_pos
  have hinj : Function.Injective (fun i : Fin (q * m) ↦ fun j ↦ (e.symm j).1 i) := by
    intro i₁ i₂ hEq; by_contra hne
    obtain ⟨col, hcol_mem, hcol_ne⟩ : ∃ col ∈ balancedCols q m, col i₁ ≠ col i₂ := by
      by_cases h0 : v₀ i₁ = v₀ i₂
      · let b : Fin q := if v₀ i₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hb_ne : b ≠ v₀ i₁ := by
          dsimp only [b]; split_ifs with h <;> [simp [h, Fin.ext_iff]; exact Ne.symm h]
        have hcard_b := (mem_balancedCols_iff.mp hv₀) b
        obtain ⟨k, hk⟩ := card_pos.mp (by
          omega : 0 < (Finset.univ.filter fun k : Fin (q * m) ↦ v₀ k = b).card)
        have hki₁ : k ≠ i₁ := fun h ↦ hb_ne ((mem_filter.mp hk).2.symm.trans (congrArg v₀ h))
        refine ⟨v₀ ∘ Equiv.swap i₂ k, mem_balancedCols_iff.mpr fun a ↦ ?_, by
          simp [Equiv.swap_apply_of_ne_of_ne hne hki₁.symm, (mem_filter.mp hk).2, hb_ne.symm]⟩
        rw [card_filter]; simp only [comp_apply]
        rw [Fintype.sum_equiv (Equiv.swap i₂ k) _ (fun i ↦ if v₀ i = a then 1 else 0)
          fun _ ↦ rfl, ← card_filter]; exact (mem_balancedCols_iff.mp hv₀) a
      · exact ⟨v₀, hv₀, h0⟩
    have hj := congrFun hEq (e ⟨col, hcol_mem⟩); dsimp only at hj
    rw [congrArg Subtype.val (e.symm_apply_apply ⟨col, hcol_mem⟩)] at hj; exact hcol_ne hj
  rw [card_image_of_injective Finset.univ hinj, card_univ, Fintype.card_fin]

/-! ### 2. Asymptotic Prefactor `constrConst` and Positivity -/

/-- Explicit lower-bound prefactor `c_{q, ℓ, L}` (`list-dec-constr.tex`). -/
noncomputable def constrConst (q ℓ L : ℕ) : ℝ :=
  (q : ℝ)⁻¹ ^ L * ∑ u : Fin L → Fin q, ((plurL ℓ u : ℝ) / (L : ℝ)) *
    ((∑ a : Fin q, (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ)) -
      (Nat.choose L 2 : ℝ) / (q : ℝ))

theorem constrConst_def (q ℓ L : ℕ) :
    constrConst q ℓ L = (q : ℝ)⁻¹ ^ L * ∑ u : Fin L → Fin q, ((plurL ℓ u : ℝ) / (L : ℝ)) *
      ((∑ a : Fin q, (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ)) -
        (Nat.choose L 2 : ℝ) / (q : ℝ)) := rfl

/-- Partition-sum formulation of `constrConst q ℓ L` over `A_{q, L}`. -/
theorem constrConst_eq_partition_sum (q ℓ L : ℕ) :
    constrConst q ℓ L =
      (q : ℝ)⁻¹ ^ L * ∑ a ∈ piAntidiag (Finset.univ : Finset (Fin q)) L,
        ((Finset.univ.sup fun A : LSet q ℓ ↦ ∑ i ∈ A.1, a i : ℕ) : ℝ) / (L : ℝ) *
          (Nat.multinomial Finset.univ a : ℝ) *
          ((∑ i : Fin q, (Nat.choose (a i) 2 : ℝ)) - (Nat.choose L 2 : ℝ) / (q : ℝ)) := by
  classical
  let symCnt : (Fin L → Fin q) → (Fin q → ℕ) :=
    fun u i ↦ (Finset.univ.filter fun r : Fin L ↦ u r = i).card
  have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin L → Fin q)),
      symCnt u ∈ piAntidiag (Finset.univ : Finset (Fin q)) L := fun u _ ↦
    mem_piAntidiag.mpr ⟨by
      simpa [symCnt] using sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset (Fin L)) (Finset.univ : Finset (Fin q)) u, fun _ _ ↦ mem_univ _⟩
  have hplur : ∀ u : Fin L → Fin q,
      plurL ℓ u = Finset.univ.sup fun A : LSet q ℓ ↦ ∑ i ∈ A.1, symCnt u i := fun u ↦ by
    rw [plurL_def]; exact sup_congr rfl fun A _ ↦
      (sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin L)) A.1 u).symm
  rw [constrConst_def]; congr 1
  rw [← sum_fiberwise_of_maps_to hmaps (f := fun u : Fin L → Fin q ↦ ((plurL ℓ u : ℝ) / L) *
    ((∑ a : Fin q, (Nat.choose (symCnt u a) 2 : ℝ)) - (Nat.choose L 2 : ℝ) / q))]
  refine sum_congr rfl fun a ha ↦ ?_
  have hfib : (Finset.univ.filter fun u : Fin L → Fin q ↦ symCnt u = a).card =
      Nat.multinomial Finset.univ a := by
    rw [show (Finset.univ.filter fun u : Fin L → Fin q ↦ symCnt u = a) = countSet L q a by
      ext u; simp [symCnt, mem_countSet_iff, funext_iff]]
    exact card_countSet L q a (by simpa using (mem_piAntidiag.mp ha).1)
  rw [sum_congr rfl fun u hu ↦ by rw [hplur u, (mem_filter.mp hu).2],
    sum_const, nsmul_eq_mul, hfib]; ring

private lemma choose_two_eq_sum_lt {ι : Type*} [LinearOrder ι] (S : Finset ι) :
    S.card.choose 2 = ∑ r ∈ S, ∑ s ∈ S, if r < s then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, ih, sum_insert ha,
      sum_insert ha]; simp only [lt_irrefl, ↓reduceIte, zero_add]
    simp_rw [sum_insert ha]; rw [sum_add_distrib]
    have hcard : (∑ s ∈ S, if a < s then 1 else 0) + (∑ r ∈ S, if r < a then 1 else 0) =
        S.card := by
      rw [← sum_add_distrib, card_eq_sum_ones]; refine sum_congr rfl fun x hx ↦ ?_
      rcases lt_trichotomy a x with h | rfl | h <;>
        [simp [h, h.not_gt]; exact absurd hx ha; simp [h, h.not_gt]]
    omega

private lemma sum_choose_two_counts_eq {q L : ℕ} (u : Fin L → Fin q) :
    ∑ a : Fin q, (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ) =
      ∑ r : Fin L, ∑ s : Fin L, if r < s then (if u r = u s then (1 : ℝ) else 0) else 0 := by
  suffices h : ∑ a : Fin q, Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 =
      ∑ r : Fin L, ∑ s : Fin L, if r < s then (if u r = u s then 1 else 0) else 0 by
    exact_mod_cast h
  simp_rw [choose_two_eq_sum_lt, sum_filter]; rw [sum_comm]; refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_eq_single (u r) (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp only [↓reduceIte]
  exact sum_congr rfl fun s _ ↦
    by by_cases h : u r = u s <;> by_cases hrs : r < s <;> simp [h, hrs, Ne.symm]

private lemma plurL_comp_perm {q ℓ L : ℕ} (σ : Equiv.Perm (Fin L)) (u : Fin L → Fin q) :
    plurL ℓ (u ∘ σ) = plurL ℓ u := by
  rw [plurL_def, plurL_def]; exact sup_congr rfl fun A _ ↦ by
    rw [card_filter, card_filter]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private def pairExtend {q L : ℕ} (x y : Fin q) (v : Fin (L - 2) → Fin q) : Fin L → Fin q :=
  fun i ↦ if _ : i.1 = 0 then x else if _ : i.1 = 1 then y else v ⟨i.1 - 2, by omega⟩

private lemma pairExtend_filter_card {q L : ℕ} (hL2 : 2 ≤ L) (x' y' : Fin q)
    (v : Fin (L - 2) → Fin q) (P : Fin q → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin L ↦ P (pairExtend x' y' v i)).card =
      (if P x' then 1 else 0) + (if P y' then 1 else 0) +
        (Finset.univ.filter fun k : Fin (L - 2) ↦ P (v k)).card := by
  let r₀ : Fin L := ⟨0, by omega⟩; let r₁ : Fin L := ⟨1, by omega⟩
  rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ r₀), ← add_sum_erase _ _
    (mem_erase.mpr ⟨by simp [r₀, r₁, Fin.ext_iff], mem_univ r₁⟩), ← add_assoc,
    show pairExtend x' y' v r₀ = x' by simp [pairExtend, r₀],
    show pairExtend x' y' v r₁ = y' by simp [pairExtend, r₁]]; congr 1
  refine (sum_bij (fun k _ ↦ (⟨k.1 + 2, by omega⟩ : Fin L))
    (fun k _ ↦ mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only [r₁]; omega),
      mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only [r₀]; omega), mem_univ _⟩⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)) (fun i hi ↦
      have h0 : i.1 ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
      ⟨⟨i.1 - 2, by have := i.2; omega⟩, mem_univ _,
        Fin.ext (by dsimp only; omega)⟩) (fun k _ ↦ by simp [pairExtend])).symm

private lemma pairExtend_plurL_ineq {q ℓ L : ℕ} (hℓq : ℓ ≤ q) (hL2 : 2 ≤ L)
    (x y : Fin q) (v : Fin (L - 2) → Fin q) :
    2 * plurL ℓ (pairExtend x y v) ≤
      plurL ℓ (pairExtend x x v) + plurL ℓ (pairExtend y y v) := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_subset_card_eq (s := (Finset.univ : Finset (Fin q))) (by simpa)
  have hne : (Finset.univ : Finset (LSet q ℓ)).Nonempty := ⟨⟨A₀, hA₀.2⟩, mem_univ _⟩
  obtain ⟨A, _, hAeq⟩ := exists_mem_eq_sup' hne
    fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ pairExtend x y v i ∈ A.1).card
  have hle : ∀ z : Fin q, (if z ∈ A.1 then 1 else 0) + (if z ∈ A.1 then 1 else 0) +
      (Finset.univ.filter fun k : Fin (L - 2) ↦ v k ∈ A.1).card ≤
      plurL ℓ (pairExtend z z v) := fun z ↦ by
    rw [← pairExtend_filter_card hL2 z z v (· ∈ A.1), plurL_def]
    exact Finset.le_sup (f := fun B : LSet q ℓ ↦
      (Finset.univ.filter fun i : Fin L ↦ pairExtend z z v i ∈ B.1).card) (mem_univ A)
  have hxy := add_le_add (hle x) (hle y)
  rw [plurL_def, ← sup'_eq_sup hne, hAeq, pairExtend_filter_card hL2 (P := (· ∈ A.1))]; omega

private lemma exists_pairExtend_strict {q ℓ L : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) :
    ∃ (v : Fin (L - 2) → Fin q) (x y : Fin q),
      2 * plurL ℓ (pairExtend x y v) <
        plurL ℓ (pairExtend x x v) + plurL ℓ (pairExtend y y v) := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hL2 : 2 ≤ L := by omega
  let x₀ : Fin q := ⟨0, by omega⟩; let y₀ : Fin q := ⟨1, by omega⟩
  have hxy : x₀ ≠ y₀ := by simp [x₀, y₀, Fin.ext_iff]
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1; let b := (L - 2) / 2; let a := (L - 2) - b
    let v₀ : Fin (L - 2) → Fin q := fun k ↦ if k.1 < b then y₀ else x₀
    have hsub1 : (Finset.univ.filter fun k : Fin (L - 2) ↦ v₀ k = y₀).card = b :=
      (card_bij (fun k hk ↦ (⟨k.1, by
        have hk' := (mem_filter.mp hk).2; dsimp only [v₀] at hk'
        split_ifs at hk' with h <;> [exact h; exact absurd hk' hxy]⟩ : Fin b))
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun r _ ↦
          ⟨⟨r.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp [v₀, r.2]⟩, rfl⟩)).trans (by simp)
    have hsub0 : (Finset.univ.filter fun k : Fin (L - 2) ↦ v₀ k = x₀).card = a := by
      have htot := (Finset.univ : Finset (Fin (L - 2))).card_filter_add_card_filter_not
        (v₀ · = y₀)
      rw [hsub1, show Finset.univ.filter (fun k : Fin (L - 2) ↦ ¬ v₀ k = y₀) = Finset.univ.filter
        fun k : Fin (L - 2) ↦ v₀ k = x₀ by
          ext k; simp only [mem_filter, mem_univ, true_and, v₀]; split_ifs <;> simp [hxy, hxy.symm],
        card_univ, Fintype.card_fin] at htot; omega
    have hbound : ∀ (z : Fin q) (cz : ℕ), (Finset.univ.filter fun k ↦ v₀ k = z).card = cz →
        cz + 2 ≤ plurL 1 (pairExtend z z v₀) := fun z cz hcz ↦ by
      rw [plurL_def]; refine le_trans ?_ (Finset.le_sup (f := fun A : LSet q 1 ↦
        (Finset.univ.filter fun i : Fin L ↦ pairExtend z z v₀ i ∈ A.1).card)
        (mem_univ ⟨{z}, card_singleton z⟩))
      rw [pairExtend_filter_card hL2 (P := (· ∈ ({z} : Finset (Fin q)))),
        show Finset.univ.filter (fun k : Fin (L - 2) ↦ v₀ k ∈ ({z} : Finset (Fin q))) =
          Finset.univ.filter (fun k ↦ v₀ k = z) by ext k; simp, hcz]; simp; omega
    have hxx := hbound x₀ a hsub0
    have hyy := hbound y₀ b hsub1
    have hxy_le : plurL 1 (pairExtend x₀ y₀ v₀) ≤ a + 1 := by
      rw [plurL_def, Finset.sup_le_iff]; intro A _; obtain ⟨c, hc⟩ := card_eq_one.mp A.2
      rw [show (Finset.univ.filter fun i : Fin L ↦ pairExtend x₀ y₀ v₀ i ∈ A.1).card =
          (Finset.univ.filter fun i : Fin L ↦ pairExtend x₀ y₀ v₀ i = c).card by
        congr 1; ext i; simp [hc], pairExtend_filter_card hL2 (P := (· = c))]
      rcases eq_or_ne c x₀ with rfl | hcx
      · simp [hxy.symm, hsub0]; omega
      · rcases eq_or_ne c y₀ with rfl | hcy
        · simp [hxy, hsub1]; omega
        · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun k _ hkc ↦ by
            dsimp only [v₀] at hkc; split_ifs at hkc <;> [exact hcy hkc.symm; exact hcx hkc.symm])]
          simp [Ne.symm hcx, Ne.symm hcy]
    exact ⟨v₀, x₀, y₀, by omega⟩
  · have hℓ2 : 2 ≤ ℓ := by omega
    let v₀ : Fin (L - 2) → Fin q := fun k ↦
      if _ : k.1 < ℓ - 1 then ⟨k.1 + 2, by omega⟩ else ⟨2, by omega⟩
    let tailSet : Finset (Fin q) :=
      (Finset.univ : Finset (Fin (ℓ - 1))).image fun t ↦ ⟨t.1 + 2, by omega⟩
    have htail_card : tailSet.card = ℓ - 1 := by
      rw [card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
        card_univ, Fintype.card_fin]
    have hsame : ∀ z : Fin q, z ∉ tailSet → L ≤ plurL ℓ (pairExtend z z v₀) := fun z hz ↦ by
      let B : LSet q ℓ := ⟨insert z tailSet, by rw [card_insert_of_notMem hz, htail_card]; omega⟩
      rw [plurL_def]; refine le_trans ?_ (Finset.le_sup (f := fun A : LSet q ℓ ↦
        (Finset.univ.filter fun i : Fin L ↦ pairExtend z z v₀ i ∈ A.1).card) (mem_univ B))
      rw [filter_eq_self.mpr fun i _ ↦ ?_, card_univ, Fintype.card_fin]
      dsimp only [pairExtend, B]; split_ifs <;> [exact mem_insert_self _ _;
        exact mem_insert_self _ _; exact mem_insert_of_mem (mem_image.mpr (by
          dsimp only [v₀]; split_ifs with hk <;>
            [exact ⟨⟨i.1 - 2, hk⟩, mem_univ _, rfl⟩; exact ⟨⟨0, by omega⟩, mem_univ _, rfl⟩]))]
    have hplur_xx := hsame x₀ (by simp [tailSet, x₀, Fin.ext_iff])
    have hplur_yy := hsame y₀ (by
      simp only [tailSet, y₀, mem_image, mem_univ, true_and, not_exists]
      intro t ht; have := Fin.mk.inj ht; omega)
    have hplur_xy : plurL ℓ (pairExtend x₀ y₀ v₀) ≤ L - 1 := by
      rw [plurL_def, Finset.sup_le_iff]; intro A _
      let S : Finset (Fin q) := (Finset.univ : Finset (Fin (ℓ + 1))).image fun t ↦ ⟨t.1, by omega⟩
      have hS_card : S.card = ℓ + 1 := by
        rw [card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
          card_univ, Fintype.card_fin]
      obtain ⟨c, hcS, hcA⟩ : ∃ c ∈ S, c ∉ A.1 := by
        by_contra! hsub; have hle := card_le_card hsub; rw [hS_card, A.2] at hle; omega
      obtain ⟨t, _, rfl⟩ := mem_image.mp hcS
      have ht_val : pairExtend x₀ y₀ v₀ ⟨t.1, by omega⟩ = ⟨t.1, by omega⟩ := by
        dsimp only [pairExtend, v₀]; by_cases hc0 : t.1 = 0 <;> [simp [x₀, hc0];
          by_cases hc1 : t.1 = 1 <;> [simp [y₀, hc1];
            (simp [hc0, hc1, show t.1 - 2 < ℓ - 1 by omega, Fin.ext_iff]; omega)]]
      have hlt := card_lt_card ((ssubset_iff_of_subset
        (subset_univ (Finset.univ.filter fun i : Fin L ↦ pairExtend x₀ y₀ v₀ i ∈ A.1))).mpr
        ⟨⟨t.1, by omega⟩, mem_univ _, by simpa [ht_val] using hcA⟩)
      rw [card_univ, Fintype.card_fin] at hlt; omega
    exact ⟨v₀, x₀, y₀, by omega⟩

/-- Positivity of `constrConst q ℓ L` under `1 ≤ ℓ`, `ℓ < q`, and `ℓ < L`
(`list-dec-constr.tex`). -/
theorem constrConst_pos {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) :
    0 < constrConst q ℓ L := by
  have hL2 : 2 ≤ L := by omega
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let r₀ : Fin L := ⟨0, by omega⟩; let r₁ : Fin L := ⟨1, by omega⟩
  have hr01 : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
  let S_pair : Fin L → Fin L → ℝ := fun r s ↦
    ∑ u : Fin L → Fin q, (plurL ℓ u : ℝ) * ((if u r = u s then (1 : ℝ) else 0) - (q : ℝ)⁻¹)
  have hpair_symm : ∀ r s : Fin L, r < s → S_pair r s = S_pair r₀ r₁ := fun r s hrs ↦ by
    let τ₁ := Equiv.swap r₀ r; let t := τ₁.symm s
    have ht0 : t ≠ r₀ := fun ht ↦ ne_of_lt hrs <| by
      have hs : s = τ₁ t := (τ₁.apply_symm_apply s).symm; rw [hs, ht]; simp [τ₁]
    let σ : Equiv.Perm (Fin L) := (Equiv.swap r₁ t).trans τ₁
    refine Fintype.sum_equiv
      ⟨fun u ↦ u ∘ σ, fun u ↦ u ∘ σ.symm, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
      _ _ fun u ↦ by simp only [Equiv.coe_fn_mk, comp_apply, plurL_comp_perm σ u,
        show σ r₀ = r by simp [σ, Equiv.swap_apply_of_ne_of_ne hr01 ht0.symm, τ₁],
        show σ r₁ = s by simp [σ, t]]
  have hL_choose : (Nat.choose L 2 : ℝ) =
      ∑ r : Fin L, ∑ s : Fin L, if r < s then (1 : ℝ) else 0 := by
    have h := choose_two_eq_sum_lt (Finset.univ : Finset (Fin L))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hsum_eq : ∑ u : Fin L → Fin q, ((plurL ℓ u : ℝ) / (L : ℝ)) *
      ((∑ a : Fin q, (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ)) -
        (Nat.choose L 2 : ℝ) / (q : ℝ)) = (L : ℝ)⁻¹ * (Nat.choose L 2 : ℝ) * S_pair r₀ r₁ := by
    have h1 : ∀ u : Fin L → Fin q,
        (∑ a : Fin q, (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ)) -
          (Nat.choose L 2 : ℝ) / (q : ℝ) = ∑ r : Fin L, ∑ s : Fin L,
            if r < s then ((if u r = u s then (1 : ℝ) else 0) - (q : ℝ)⁻¹) else 0 := fun u ↦ by
      rw [sum_choose_two_counts_eq u, hL_choose, div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ ↦ by
        rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    simp_rw [h1, div_eq_mul_inv, mul_comm (plurL ℓ _ : ℝ) (L : ℝ)⁻¹, mul_assoc, ← mul_sum]
    congr 1; simp_rw [mul_sum]; rw [sum_comm]
    trans ∑ r : Fin L, ∑ s : Fin L, if r < s then S_pair r₀ r₁ else 0
    · refine sum_congr rfl fun r _ ↦ ?_; rw [sum_comm]
      exact sum_congr rfl fun s _ ↦ by split_ifs with hrs <;> [exact hpair_symm r s hrs; simp]
    · rw [hL_choose]; simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  let e_split : ((Fin (L - 2) → Fin q) × Fin q × Fin q) ≃ (Fin L → Fin q) :=
    { toFun := fun p ↦ pairExtend p.2.1 p.2.2 p.1
      invFun := fun u ↦ (fun k ↦ u ⟨k.1 + 2, by omega⟩, u r₀, u r₁)
      left_inv := fun ⟨v, x, y⟩ ↦ Prod.ext (funext fun k ↦ by simp [pairExtend])
        (Prod.ext (by simp [pairExtend, r₀]) (by simp [pairExtend, r₁]))
      right_inv := fun u ↦ funext fun i ↦ by
        dsimp only [pairExtend]; split_ifs with h0 h1
        · exact congrArg u (Fin.ext h0.symm)
        · exact congrArg u (Fin.ext h1.symm)
        · exact congrArg u (Fin.ext (by dsimp only; omega)) }
  have h2q_eq : 2 * (q : ℝ) * S_pair r₀ r₁ = ∑ v : Fin (L - 2) → Fin q, ∑ x : Fin q, ∑ y : Fin q,
      ((plurL ℓ (pairExtend x x v) : ℝ) + (plurL ℓ (pairExtend y y v) : ℝ) -
        2 * (plurL ℓ (pairExtend x y v) : ℝ)) := by
    have hS01 : S_pair r₀ r₁ = ∑ v : Fin (L - 2) → Fin q, ∑ x : Fin q, ∑ y : Fin q,
        (plurL ℓ (pairExtend x y v) : ℝ) * ((if x = y then (1 : ℝ) else 0) - (q : ℝ)⁻¹) := by
      dsimp only [S_pair]
      rw [← Fintype.sum_equiv e_split _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]; exact sum_congr rfl fun v _ ↦ sum_congr rfl fun x _ ↦
        sum_congr rfl fun y _ ↦ by
          dsimp only [e_split, Equiv.coe_fn_mk]; simp [pairExtend, r₀, r₁]
    rw [hS01, mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
    simp_rw [show ∀ x : Fin q, ∑ y : Fin q, (plurL ℓ (pairExtend x y v) : ℝ) *
      ((if x = y then (1 : ℝ) else 0) - (q : ℝ)⁻¹) = (plurL ℓ (pairExtend x x v) : ℝ) -
        (q : ℝ)⁻¹ * ∑ y : Fin q, (plurL ℓ (pairExtend x y v) : ℝ) from fun x ↦ by
      simp_rw [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ,
        ite_true, ← sum_mul, mul_comm _ (q : ℝ)⁻¹], sum_sub_distrib, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    field_simp [hqpos.ne']; ring
  obtain ⟨v₀, x₀, y₀, hstrict⟩ := exists_pairExtend_strict hℓ hℓq hL
  have hnn : ∀ v x y, (0 : ℝ) ≤ (plurL ℓ (pairExtend x x v) : ℝ) +
      (plurL ℓ (pairExtend y y v) : ℝ) - 2 * (plurL ℓ (pairExtend x y v) : ℝ) := fun v x y ↦
    sub_nonneg.mpr (by exact_mod_cast pairExtend_plurL_ineq hℓq.le hL2 x y v)
  have h2q_pos : 0 < 2 * (q : ℝ) * S_pair r₀ r₁ := by
    rw [h2q_eq]
    exact sum_pos' (fun v _ ↦ sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ hnn v x y)
      ⟨v₀, mem_univ _, sum_pos' (fun x _ ↦ sum_nonneg fun y _ ↦ hnn v₀ x y)
        ⟨x₀, mem_univ _, sum_pos' (fun y _ ↦ hnn v₀ x₀ y)
          ⟨y₀, mem_univ _, sub_pos.mpr (by exact_mod_cast hstrict)⟩⟩⟩
  have hS01_pos : 0 < S_pair r₀ r₁ := by nlinarith
  have hchoose_pos : (0 : ℝ) < (Nat.choose L 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hL2)
  rw [constrConst_def, hsum_eq]; positivity

/-! ### 3. Column Count Formula, Divided Ratio Asymptotics, and Main Code Theorems -/

private lemma sum_sub_cnt {q m L : ℕ} (cnt : Fin q → ℕ)
    (hsum : ∑ a : Fin q, cnt a = L) (hm : ∀ a : Fin q, cnt a ≤ m) :
    ∑ a : Fin q, (m - cnt a) = q * m - L := by
  have hadd := sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ Nat.sub_add_cancel (hm a)
  rw [sum_add_distrib, hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega

/-- For any injective choice of `L` rows `c : Fin L → Fin (q * m)` and symbol pattern `u`,
the number of balanced columns matching `u` on `c` is the multinomial coefficient on the
remaining `q * m - L` coordinates. -/
theorem card_balancedCols_filter_eq {q m L : ℕ} (c : Fin L → Fin (q * m))
    (hc : Function.Injective c) (u : Fin L → Fin q)
    (hm : ∀ a : Fin q, (Finset.univ.filter fun r : Fin L ↦ u r = a).card ≤ m) :
    ((balancedCols q m).filter fun col ↦ ∀ r : Fin L, col (c r) = u r).card =
      Nat.multinomial Finset.univ
        fun a : Fin q ↦ m - (Finset.univ.filter fun r : Fin L ↦ u r = a).card := by
  classical
  let cnt : Fin q → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin L ↦ u r = a).card
  let imgC := Finset.univ.image c; let s := Finset.univ \ imgC
  have hs_card : s.card = q * m - L := by
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hc]; simp
  have hsum_cnt : ∑ a : Fin q, cnt a = L := by
    simpa [cnt] using sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin L)) (Finset.univ : Finset (Fin q)) u
  have himg_eq : ∀ col : Fin (q * m) → Fin q, (∀ r : Fin L, col (c r) = u r) →
      ∀ a : Fin q, (imgC.filter fun i ↦ col i = a).card = cnt a := fun col hcol a ↦ by
    rw [show imgC.filter (fun i ↦ col i = a) = (Finset.univ.filter fun r ↦ u r = a).image c by
      ext i; simp only [imgC, mem_filter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨r, hr⟩, hci⟩ ↦ ⟨r, (hcol r).symm.trans (hr ▸ hci), hr⟩,
        fun ⟨r, hr, hri⟩ ↦ ⟨⟨r, hri⟩, hri ▸ (hcol r).trans hr⟩⟩, card_image_of_injective _ hc]
  have hsplit_eq : ∀ (col : Fin (q * m) → Fin q) (a : Fin q),
      (s.filter fun i ↦ col i = a).card + (imgC.filter fun i ↦ col i = a).card =
        (Finset.univ.filter fun i ↦ col i = a).card := fun col a ↦ by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 ↦
      (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1)]
    congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
  let e : Fin (q * m - L) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  have hs_cnt : ∀ (col : Fin (q * m) → Fin q) (a : Fin q), (Finset.univ.filter fun k :
      Fin (q * m - L) ↦ col (e k).1 = a).card = (s.filter fun i ↦ col i = a).card := fun col a ↦
    card_bij (fun k _ ↦ (e k).1) (fun k hk ↦ mem_filter.mpr ⟨(e k).2, (mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ⟨e.symm ⟨i,
        (mem_filter.mp hi).1⟩, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩,
        by simp⟩)
  rw [← card_countSet (q * m - L) q (fun a ↦ m - cnt a) (sum_sub_cnt cnt hsum_cnt hm)]
  refine card_bij (fun col _ ↦ fun k ↦ col (e k).1) ?_ ?_ ?_
  · intro col hcol; rw [mem_filter, mem_balancedCols_iff] at hcol
    exact mem_countSet_iff.mpr fun a ↦ Nat.eq_sub_of_add_eq
      (by rw [hs_cnt, ← himg_eq col hcol.2 a, hsplit_eq, hcol.1 a])
  · intro col₁ hcol₁ col₂ hcol₂ hEq; refine funext fun i ↦ ?_
    by_cases his : i ∈ s
    · simpa using congrFun hEq (e.symm ⟨i, his⟩)
    · obtain ⟨r, _, rfl⟩ := mem_image.mp (show i ∈ imgC by
        by_contra hni; exact his (mem_sdiff.mpr ⟨mem_univ _, hni⟩))
      rw [(mem_filter.mp hcol₁).2 r, (mem_filter.mp hcol₂).2 r]
  · intro w hw; rw [mem_countSet_iff] at hw
    have hi_img : ∀ i : Fin (q * m), i ∉ s → ∃ r : Fin L, c r = i := fun i his ↦ by
      by_contra hni; exact his (mem_sdiff.mpr ⟨mem_univ _, by simpa [imgC] using hni⟩)
    let col : Fin (q * m) → Fin q := fun i ↦
      if his : i ∈ s then w (e.symm ⟨i, his⟩) else u (hi_img i his).choose
    have hcol_c : ∀ r : Fin L, col (c r) = u r := fun r ↦ by
      have hnis : c r ∉ s := fun h ↦ (mem_sdiff.mp h).2 (mem_image_of_mem c (mem_univ r))
      simp only [col, hnis, ↓reduceDIte]; exact congrArg u (hc (hi_img (c r) hnis).choose_spec)
    have hcol_e : ∀ k : Fin (q * m - L), col (e k).1 = w k := fun k ↦ by
      simp only [col, (e k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    refine ⟨col, mem_filter.mpr ⟨mem_balancedCols_iff.mpr fun a ↦ ?_, hcol_c⟩, funext hcol_e⟩
    rw [← hsplit_eq col a, show (s.filter fun i ↦ col i = a).card = m - cnt a from by
      rw [← hs_cnt col a, ← hw a]; congr 1; ext k; simp [hcol_e k], himg_eq col hcol_c a,
      Nat.sub_add_cancel (hm a)]

private lemma prod_one_sub_mul_approx {ι : Type*} (s : Finset ι) (α : ι → ℝ) (t : ℝ)
    (hα_nonneg : ∀ i ∈ s, 0 ≤ α i) (hαt_le : ∀ i ∈ s, α i * t ≤ 1) (ht : 0 ≤ t) :
    |∏ i ∈ s, (1 - α i * t) - (1 - (∑ i ∈ s, α i) * t)| ≤ (∑ i ∈ s, α i) ^ 2 * t ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hα_s : ∀ j ∈ s, 0 ≤ α j := fun j hj ↦ hα_nonneg j (mem_insert_of_mem hj)
    have hih := ih hα_s (fun j hj ↦ hαt_le j (mem_insert_of_mem hj))
    have hαi := hα_nonneg i (mem_insert_self i s)
    have h1_abs : |1 - α i * t| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hαt_le i (mem_insert_self i s)))]
      linarith [mul_nonneg hαi ht]
    rw [prod_insert hi, sum_insert hi, show (1 - α i * t) * (∏ j ∈ s, (1 - α j * t)) -
      (1 - (α i + ∑ j ∈ s, α j) * t) = (1 - α i * t) * ((∏ j ∈ s, (1 - α j * t)) -
        (1 - (∑ j ∈ s, α j) * t)) + α i * (∑ j ∈ s, α j) * t ^ 2 by ring]
    have hS_nn := sum_nonneg hα_s
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ α i * (∑ j ∈ s, α j) * t ^ 2)]
    nlinarith [mul_le_mul h1_abs hih (abs_nonneg _) zero_le_one, sq_nonneg (α i * t),
      mul_nonneg (mul_nonneg hαi hS_nn) (sq_nonneg t)]

private lemma descFactorial_div_pow (M k : ℕ) (hk : k ≤ M) (hM : (0 : ℝ) < M) :
    (M.descFactorial k : ℝ) / (M : ℝ) ^ k = ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (M : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, show (M : ℝ) ^ k =
    ∏ _i ∈ Finset.range k, (M : ℝ) by rw [prod_const, card_range], ← prod_div_distrib]
  exact prod_congr rfl fun i hi ↦ by
    rw [Nat.cast_sub ((mem_range.mp hi).le.trans hk)]; field_simp [hM.ne']

private lemma div_one_sub_approx {L : ℕ} {A D S_A S_D t : ℝ}
    (hD_pos : 0 < D) (hD_lb : (1 / 2 : ℝ) ^ L ≤ D)
    (hA_ap : |A - (1 - S_A * t)| ≤ S_A ^ 2 * t ^ 2)
    (hD_ap : |D - (1 - S_D * t)| ≤ S_D ^ 2 * t ^ 2)
    (hSA_nn : 0 ≤ S_A) (hSA_le : S_A ≤ (L : ℝ) ^ 2)
    (hSD_nn : 0 ≤ S_D) (hSD_le : S_D ≤ (L : ℝ) ^ 2) (ht_nn : 0 ≤ t) (ht1 : t ≤ 1) :
    |A / D - (1 + (S_D - S_A) * t)| ≤ (2 : ℝ) ^ L * (3 * (L : ℝ) ^ 4 + (L : ℝ) ^ 6) * t ^ 2 := by
  let R_A := A - (1 - S_A * t); let R_D := D - (1 - S_D * t); let L2 : ℝ := (L : ℝ) ^ 2
  have hRA : |R_A| ≤ L2 ^ 2 * t ^ 2 :=
    hA_ap.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t))
  have hRD : |R_D| ≤ L2 ^ 2 * t ^ 2 :=
    hD_ap.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t))
  have hdiff : |S_D - S_A| ≤ L2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlin : |1 + (S_D - S_A) * t| ≤ 1 + L2 :=
    (abs_add_le _ _).trans (by rw [abs_one, abs_mul, abs_of_nonneg ht_nn]; nlinarith)
  have hquad : |S_D * (S_D - S_A) * t ^ 2| ≤ L2 ^ 2 * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hSD_nn, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hSD_le hdiff (abs_nonneg _) (by positivity))
      (sq_nonneg t)).trans_eq (by ring)
  rw [show A / D - (1 + (S_D - S_A) * t) = (R_A - R_D * (1 + (S_D - S_A) * t) +
      S_D * (S_D - S_A) * t ^ 2) / D by dsimp [R_A, R_D]; field_simp [hD_pos.ne']; ring,
    abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have hnum : |R_A - R_D * (1 + (S_D - S_A) * t) + S_D * (S_D - S_A) * t ^ 2| ≤
      (2 : ℝ) ^ L * (3 * (L : ℝ) ^ 4 + (L : ℝ) ^ 6) * t ^ 2 * (1 / 2 : ℝ) ^ L := by
    have hsub : |R_A - R_D * (1 + (S_D - S_A) * t)| ≤ |R_A| + |R_D * (1 + (S_D - S_A) * t)| := by
      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have htri : |R_A - R_D * (1 + (S_D - S_A) * t) + S_D * (S_D - S_A) * t ^ 2| ≤
        L2 ^ 2 * t ^ 2 + L2 ^ 2 * t ^ 2 * (1 + L2) + L2 ^ 2 * t ^ 2 :=
      calc |R_A - R_D * (1 + (S_D - S_A) * t) + S_D * (S_D - S_A) * t ^ 2|
          ≤ |R_A - R_D * (1 + (S_D - S_A) * t)| + |S_D * (S_D - S_A) * t ^ 2| :=
            abs_add_le _ _
        _ ≤ (|R_A| + |R_D * (1 + (S_D - S_A) * t)|) + L2 ^ 2 * t ^ 2 :=
            add_le_add hsub hquad
        _ = |R_A| + |R_D| * |1 + (S_D - S_A) * t| + L2 ^ 2 * t ^ 2 := by rw [abs_mul]
        _ ≤ L2 ^ 2 * t ^ 2 + L2 ^ 2 * t ^ 2 * (1 + L2) + L2 ^ 2 * t ^ 2 := by gcongr
    refine htri.trans_eq ?_
    rw [show (2 : ℝ) ^ L * (3 * (L : ℝ) ^ 4 + (L : ℝ) ^ 6) * t ^ 2 * (1 / 2 : ℝ) ^ L =
      ((2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L) * ((3 * (L : ℝ) ^ 4 + (L : ℝ) ^ 6) * t ^ 2) by ring,
      show (2 : ℝ) ^ L * (1 / 2 : ℝ) ^ L = 1 by rw [← mul_pow]; norm_num]; dsimp [L2]; ring
  exact hnum.trans (mul_le_mul_of_nonneg_left hD_lb (by positivity))

/-- Elementary polynomial `O(m⁻²)` asymptotic for the normalized balanced-column count ratio
(`list-dec-constr.tex`, Section 5). -/
theorem multinomial_ratio_asymp {q L : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ m : ℕ, 2 * L ≤ m → ∀ u : Fin L → Fin q,
      |(Nat.multinomial Finset.univ
          (fun a : Fin q ↦ m - (Finset.univ.filter fun r : Fin L ↦ u r = a).card) : ℝ) /
          ((balancedCols q m).card : ℝ) -
        (q : ℝ)⁻¹ ^ L * (1 + ((Nat.choose L 2 : ℝ) / (q : ℝ) -
          ∑ a : Fin q,
            (Nat.choose (Finset.univ.filter fun r : Fin L ↦ u r = a).card 2 : ℝ)) /
          (m : ℝ))| ≤ C_rem / (m : ℝ) ^ 2 := by
  classical
  let C_rem : ℝ := (2 : ℝ) ^ L * (3 * (L : ℝ) ^ 4 + (L : ℝ) ^ 6)
  refine ⟨C_rem, by positivity, fun m hm u ↦ ?_⟩
  let cnt : Fin q → ℕ := fun a ↦ (Finset.univ.filter fun r : Fin L ↦ u r = a).card
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2L : (2 : ℝ) * L ≤ m := by exact_mod_cast hm
  have hL_qm : L ≤ q * m := (by omega : L ≤ m).trans (Nat.le_mul_of_pos_left m hq)
  have hcnt_sum : ∑ a : Fin q, cnt a = L := by
    simpa [cnt] using sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin L)) (Finset.univ : Finset (Fin q)) u
  have hcnt_le : ∀ a : Fin q, cnt a ≤ L := fun a ↦ by
    simpa [cnt] using card_filter_le (Finset.univ : Finset (Fin L)) (fun r ↦ u r = a)
  have hcnt_m : ∀ a : Fin q, cnt a ≤ m := fun a ↦ (hcnt_le a).trans (by omega)
  let K := Nat.multinomial Finset.univ (fun a : Fin q ↦ m - cnt a); let N := (balancedCols q m).card
  have hnat_id : K * (q * m).descFactorial L = N * ∏ a : Fin q, m.descFactorial (cnt a) := by
    have hK_spec : K * ∏ a : Fin q, (m - cnt a)! = (q * m - L)! := by
      have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin q)) (fun a ↦ m - cnt a)
      rw [sum_sub_cnt cnt hcnt_sum hcnt_m, mul_comm] at hs; exact hs
    have hprod_fac : (∏ a : Fin q, (m - cnt a)!) * (∏ a : Fin q, m.descFactorial (cnt a)) =
        (m !) ^ q := by
      rw [← prod_mul_distrib]; simp [fun a ↦ Nat.factorial_mul_descFactorial (hcnt_m a)]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos m) q) <| by
      calc (K * (q * m).descFactorial L) * (m !) ^ q
          = (K * ∏ a, (m - cnt a)!) * (q * m).descFactorial L * ∏ a, m.descFactorial (cnt a) :=
            by rw [← hprod_fac]; ring
        _ = (N * ∏ a, m.descFactorial (cnt a)) * (m !) ^ q := by
            rw [hK_spec, Nat.factorial_mul_descFactorial hL_qm,
              ← balancedCols_card_mul_factorial q m]; ring
  let t : ℝ := (m : ℝ)⁻¹
  let sNum := (Finset.univ : Finset (Fin q)).sigma fun a ↦ Finset.range (cnt a)
  let αNum : (Σ _ : Fin q, ℕ) → ℝ := fun p ↦ (p.2 : ℝ)
  let A : ℝ := ∏ p ∈ sNum, (1 - αNum p * t)
  let sDen := Finset.range L; let αDen : ℕ → ℝ := fun k ↦ (k : ℝ) / (q : ℝ)
  let D : ℝ := ∏ k ∈ sDen, (1 - αDen k * t)
  have hNum_eq : (∏ a : Fin q, (m.descFactorial (cnt a) : ℝ)) / (m : ℝ) ^ L = A := by
    rw [show (m : ℝ) ^ L = ∏ a : Fin q, (m : ℝ) ^ cnt a by rw [← hcnt_sum, prod_pow_eq_pow_sum],
      ← prod_div_distrib]
    simp_rw [fun a ↦ descFactorial_div_pow m (cnt a) (hcnt_m a) hmR_pos, div_eq_mul_inv]
    exact (prod_sigma Finset.univ (fun a ↦ Finset.range (cnt a)) (fun p ↦ 1 - (p.2 : ℝ) * t)).symm
  have hDen_eq : ((q * m).descFactorial L : ℝ) / ((q : ℝ) ^ L * (m : ℝ) ^ L) = D := by
    have h1 := descFactorial_div_pow (q * m) L hL_qm (Nat.cast_pos.mpr (by nlinarith))
    rw [Nat.cast_mul, mul_pow] at h1
    exact h1.trans (prod_congr rfl fun k _ ↦ by dsimp only [αDen, t]; ring)
  have hD_lb : (1 / 2 : ℝ) ^ L ≤ D := by
    rw [show (1 / 2 : ℝ) ^ L = ∏ _k ∈ sDen, (1 / 2 : ℝ) by rw [prod_const, card_range]]
    refine prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k hk ↦ ?_
    have hk_le : (k : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hk).le
    have hk_qm : (k : ℝ) / ((q : ℝ) * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    dsimp only [αDen, t]
    linarith [show (k : ℝ) / (q : ℝ) * (m : ℝ)⁻¹ = (k : ℝ) / ((q : ℝ) * (m : ℝ)) by ring]
  have hratio_eq : (K : ℝ) / (N : ℝ) = (q : ℝ)⁻¹ ^ L * (A / D) := by
    rw [show (K : ℝ) / (N : ℝ) = (∏ a : Fin q, (m.descFactorial (cnt a) : ℝ)) /
        ((q * m).descFactorial L : ℝ) from by
      rw [div_eq_div_iff (Nat.cast_pos.mpr balancedCols_card_pos).ne'
        (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hL_qm)).ne']
      exact_mod_cast hnat_id.trans (mul_comm _ _), ← hNum_eq, ← hDen_eq, inv_pow]
    field_simp [hqR_pos.ne', hmR_pos.ne']
  let S_A : ℝ := ∑ a : Fin q, (Nat.choose (cnt a) 2 : ℝ)
  let S_D : ℝ := (Nat.choose L 2 : ℝ) / (q : ℝ)
  have hsum_num : ∑ p ∈ sNum, αNum p = S_A := by
    rw [sum_sigma]; refine sum_congr rfl fun a _ ↦ ?_
    dsimp only [αNum]; rw [← Nat.cast_sum, sum_range_id, Nat.choose_two_right]
  have hsum_den : ∑ k ∈ sDen, αDen k = S_D := by
    dsimp only [sDen, αDen, S_D]; rw [← sum_div, ← Nat.cast_sum, sum_range_id, Nat.choose_two_right]
  have hA_approx : |A - (1 - S_A * t)| ≤ S_A ^ 2 * t ^ 2 := by
    rw [← hsum_num]; refine prod_one_sub_mul_approx sNum αNum t (fun _ _ ↦ Nat.cast_nonneg _)
      (fun p hp ↦ ?_) (by positivity)
    have hp_le : (p.2 : ℝ) ≤ L := by
      exact_mod_cast (mem_range.mp (mem_sigma.mp hp).2).le.trans (hcnt_le p.1)
    dsimp only [αNum, t]; rw [← div_eq_mul_inv, div_le_one hmR_pos]; linarith
  have hD_approx : |D - (1 - S_D * t)| ≤ S_D ^ 2 * t ^ 2 := by
    rw [← hsum_den]; refine prod_one_sub_mul_approx sDen αDen t (fun _ _ ↦ by positivity)
      (fun k hk ↦ ?_) (by positivity)
    have hk_le : (k : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hk).le
    rw [show αDen k * t = (k : ℝ) / ((q : ℝ) * (m : ℝ)) by dsimp only [αDen, t]; ring,
      div_le_one (by positivity)]; nlinarith
  have hSA_le : S_A ≤ (L : ℝ) ^ 2 := by
    have hs_card : sNum.card = L := by rw [card_sigma]; simp_rw [card_range]; exact hcnt_sum
    have hle : ∑ p ∈ sNum, αNum p ≤ ∑ _p ∈ sNum, (L : ℝ) := sum_le_sum fun p hp ↦ by
      dsimp only [αNum]; exact_mod_cast (mem_range.mp (mem_sigma.mp hp).2).le.trans (hcnt_le p.1)
    rw [hsum_num, sum_const, hs_card, nsmul_eq_mul, ← sq] at hle; exact hle
  have hSD_le : S_D ≤ (L : ℝ) ^ 2 := by
    have hle : ∑ k ∈ sDen, αDen k ≤ ∑ _k ∈ sDen, (L : ℝ) := sum_le_sum fun k hk ↦
      div_le_self (Nat.cast_nonneg _) hq1 |>.trans (by exact_mod_cast (mem_range.mp hk).le)
    rw [hsum_den, sum_const, card_range, nsmul_eq_mul, ← sq] at hle; exact hle
  have hdiv_bound := div_one_sub_approx (lt_of_lt_of_le (by positivity) hD_lb) hD_lb hA_approx
    hD_approx (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hSA_le (by positivity) hSD_le
    (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m)))
  rw [hratio_eq, div_eq_mul_inv]
  change |(q : ℝ)⁻¹ ^ L * (A / D) - (q : ℝ)⁻¹ ^ L * (1 + (S_D - S_A) * t)| ≤ C_rem * ((m : ℝ) ^ 2)⁻¹
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1)) hdiv_bound
    (abs_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [t]; rw [one_mul, inv_pow]

/-- Exact formula for `avgOut` of any injective `L`-tuple of codewords in `simplexCode q m`
(`list-dec-constr.tex`, Section 5). -/
theorem codeConstruction_avgOut_eq {q ℓ L m : ℕ} (hℓq : ℓ ≤ q)
    (hL : 1 ≤ L) (hm : L ≤ m) {c : Fin L → Fin (balancedCols q m).card → Fin q}
    (hc_inj : Function.Injective c) (hc_mem : ∀ r, c r ∈ simplexCode q m) :
    avgOut (ℓ := ℓ) c =
      1 - (L : ℝ)⁻¹ * ∑ u : Fin L → Fin q, (plurL ℓ u : ℝ) *
        ((Nat.multinomial Finset.univ
          (fun a : Fin q ↦ m - (Finset.univ.filter fun r : Fin L ↦ u r = a).card) : ℝ) /
          ((balancedCols q m).card : ℝ)) := by
  classical
  let e := (balancedCols q m).equivFin
  have hrow_ex : ∀ r : Fin L, ∃ i : Fin (q * m), c r = fun j ↦ (e.symm j).1 i := fun r ↦ by
    have hr := hc_mem r; rw [simplexCode_def] at hr
    obtain ⟨i, _, hi⟩ := mem_image.mp hr; exact ⟨i, hi.symm⟩
  choose rowIdx hrowIdx using hrow_ex
  have hrow_inj : Function.Injective rowIdx := fun a b h ↦ hc_inj (by rw [hrowIdx a, hrowIdx b, h])
  have hfib_card : ∀ u : Fin L → Fin q,
      (Finset.univ.filter fun j : Fin (balancedCols q m).card ↦ (fun r ↦ c r j) = u).card =
        Nat.multinomial Finset.univ
          (fun a : Fin q ↦ m - (Finset.univ.filter fun r : Fin L ↦ u r = a).card) := fun u ↦ by
    rw [← card_balancedCols_filter_eq rowIdx hrow_inj u fun a ↦
      (card_filter_le (Finset.univ : Finset (Fin L)) (fun r ↦ u r = a)).trans (by simpa using hm)]
    refine card_bij (fun j _ ↦ (e.symm j).1) (fun j hj ↦ mem_filter.mpr ⟨(e.symm j).2, fun r ↦ by
      rw [← congrFun (mem_filter.mp hj).2 r, hrowIdx r]⟩) (fun _ _ _ _ h ↦
        e.symm.injective (Subtype.ext h)) (fun col hcol ↦ by
      rcases mem_filter.mp hcol with ⟨hb, hu⟩
      refine ⟨e ⟨col, hb⟩, mem_filter.mpr ⟨mem_univ _, funext fun r ↦ ?_⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨col, hb⟩)⟩
      rw [hrowIdx r]
      exact (congrArg (fun v : Fin (q * m) → Fin q ↦ v (rowIdx r))
        (congrArg Subtype.val (e.symm_apply_apply ⟨col, hb⟩))).trans (hu r))
  rw [avgOut_eq_sum_sub_plurL hℓq hL balancedCols_card_pos c, ← sum_fiberwise_of_maps_to
    (g := fun j r ↦ c r j) (t := (Finset.univ : Finset (Fin L → Fin q))) (fun _ _ ↦ mem_univ _),
    sum_congr rfl fun u _ ↦ by
      rw [sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2], sum_const, nsmul_eq_mul,
        hfib_card u, mul_comm], mul_assoc, mul_sum]
  congr 1; congr 1; exact sum_congr rfl fun u _ ↦ by ring

/-- Repaired `\label{thm:list-dec-qary-postplotkin-constr}`: for `1 ≤ ℓ`, `ℓ < q`, and `ℓ < L`,
for all sufficiently large `m`, `simplexCode q m` has blocklength `n` satisfying
`n * (m!)^q = (q * m)!`, size `q * m`, and list-recovery radius
`pStarLR q ℓ L + constrConst q ℓ L / m - C_err / m ^ 2`. -/
theorem exists_listRecoverable_simplexCode {q ℓ L : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) :
    ∃ (m₀ : ℕ) (C_err : ℝ), 0 ≤ C_err ∧
      ∀ m ≥ m₀, ∃ (n : ℕ) (C : Finset (Fin n → Fin q)),
        n * (m.factorial) ^ q = (q * m).factorial ∧ C.card = q * m ∧
        IsListRecoverable C
          (pStarLR q ℓ L + constrConst q ℓ L / (m : ℝ) - C_err / (m : ℝ) ^ 2) ℓ L := by
  have hq2 : 2 ≤ q := by omega
  have hL1 : 1 ≤ L := by omega
  obtain ⟨C_rem, hC_rem_nn, hratio⟩ := multinomial_ratio_asymp (by omega : 1 ≤ q) hL1
  have hc0_pos : 0 < constrConst q ℓ L := constrConst_pos hℓ hℓq hL
  let C_err : ℝ := (q : ℝ) ^ L * C_rem + 1
  let m₀ : ℕ := max (2 * L) (Nat.ceil (C_err / constrConst q ℓ L) + 1)
  refine ⟨m₀, C_err, by positivity, fun m hm ↦ ?_⟩
  have hm_2L : 2 * L ≤ m := (le_max_left _ _).trans hm
  have hm_1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_1
  have hm_gt : C_err / constrConst q ℓ L < (m : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hm)))
  let n : ℕ := (balancedCols q m).card; let C : Finset (Fin n → Fin q) := simplexCode q m
  let p : ℝ := pStarLR q ℓ L + constrConst q ℓ L / (m : ℝ) - C_err / (m : ℝ) ^ 2
  have hn_pos : 0 < n := balancedCols_card_pos
  have hp_nonneg : 0 ≤ p := by
    have hpStar_pos : 0 < pStarLR q ℓ L := pStarLR_pos hℓ hℓq hL
    have hmul : C_err < constrConst q ℓ L * (m : ℝ) :=
      mul_comm _ (m : ℝ) ▸ (div_lt_iff₀ hc0_pos).mp hm_gt
    have hsub : C_err / (m : ℝ) ^ 2 < constrConst q ℓ L / (m : ℝ) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]; nlinarith
    dsimp only [p]; linarith
  refine ⟨n, C, balancedCols_card_mul_factorial q m, simplexCode_card hq2 hm_1, ?_⟩
  rw [isListRecoverable_iff_lt_radLR hℓq.le hn_pos hp_nonneg]; intro c hc_inj hc_mem
  have havg_eq := codeConstruction_avgOut_eq hℓq.le hL1 (by omega) hc_inj hc_mem
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL1).ne'
  let cnt : (Fin L → Fin q) → Fin q → ℕ := fun u a ↦ (Finset.univ.filter fun r ↦ u r = a).card
  let adj : (Fin L → Fin q) → ℝ :=
    fun u ↦ (Nat.choose L 2 : ℝ) / (q : ℝ) - ∑ a : Fin q, (Nat.choose (cnt u a) 2 : ℝ)
  let ratio : (Fin L → Fin q) → ℝ := fun u ↦
    (Nat.multinomial Finset.univ (fun a : Fin q ↦ m - cnt u a) : ℝ) / ((balancedCols q m).card : ℝ)
  let approx : (Fin L → Fin q) → ℝ := fun u ↦ (q : ℝ)⁻¹ ^ L * (1 + adj u / (m : ℝ))
  have hp_form : pStarLR q ℓ L + constrConst q ℓ L / (m : ℝ) =
      1 - (L : ℝ)⁻¹ * ∑ u : Fin L → Fin q, (plurL ℓ u : ℝ) * approx u := by
    rw [pStarLR_def, constrConst_def]
    have hadj : ∀ u : Fin L → Fin q, (∑ a : Fin q, (Nat.choose (Finset.univ.filter
        fun r : Fin L ↦ u r = a).card 2 : ℝ)) - (Nat.choose L 2 : ℝ) / (q : ℝ) = -adj u :=
      fun u ↦ by dsimp only [adj, cnt]; ring
    simp_rw [hadj]
    have hterm : ∀ u : Fin L → Fin q, (plurL ℓ u : ℝ) * approx u =
        (q : ℝ)⁻¹ ^ L * (plurL ℓ u : ℝ) - (L : ℝ) * ((q : ℝ)⁻¹ ^ L * (m : ℝ)⁻¹) *
          (((plurL ℓ u : ℝ) / (L : ℝ)) * (-adj u)) := fun u ↦ by
      dsimp only [approx]; field_simp [hL_ne, hm_pos.ne']; ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum]; field_simp [hL_ne, hm_pos.ne']; ring
  have hdiff_bound : |avgOut (ℓ := ℓ) c - (pStarLR q ℓ L + constrConst q ℓ L / (m : ℝ))| ≤
      (q : ℝ) ^ L * C_rem / (m : ℝ) ^ 2 := by
    rw [havg_eq, hp_form]
    have hsub_eq : (1 - (L : ℝ)⁻¹ * ∑ u, (plurL ℓ u : ℝ) * ratio u) -
        (1 - (L : ℝ)⁻¹ * ∑ u, (plurL ℓ u : ℝ) * approx u) =
        (L : ℝ)⁻¹ * ∑ u, (plurL ℓ u : ℝ) * (approx u - ratio u) := by
      rw [show ∀ a b c : ℝ, (1 - a * b) - (1 - a * c) = a * (c - b) from fun _ _ _ ↦ by ring,
        ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun u _ ↦ by ring
    change |(1 - (L : ℝ)⁻¹ * ∑ u, (plurL ℓ u : ℝ) * ratio u) -
        (1 - (L : ℝ)⁻¹ * ∑ u, (plurL ℓ u : ℝ) * approx u)| ≤ _
    rw [hsub_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc (L : ℝ)⁻¹ * |∑ u : Fin L → Fin q, (plurL ℓ u : ℝ) * (approx u - ratio u)|
        ≤ (L : ℝ)⁻¹ * ∑ u : Fin L → Fin q, |(plurL ℓ u : ℝ) * (approx u - ratio u)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (L : ℝ)⁻¹ * ∑ _u : Fin L → Fin q, (L : ℝ) * (C_rem / (m : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ ?_) (by positivity)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hr := hratio m hm_2L u; rw [abs_sub_comm] at hr
          exact mul_le_mul (by exact_mod_cast plurL_le u) hr (abs_nonneg _) (by positivity)
      _ = (q : ℝ) ^ L * C_rem / (m : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]; field_simp [hL_ne]
  have hp_lt_avg : p < avgOut (ℓ := ℓ) c := by
    have h1 := (abs_sub_le_iff.mp hdiff_bound).2
    have hdiv_pos : 0 < (1 : ℝ) / (m : ℝ) ^ 2 := by positivity
    dsimp only [p, C_err]; rw [add_div]; linarith
  exact lt_of_lt_of_le hp_lt_avg (avgOut_le_radLR hℓq.le (by omega) c)

private lemma isListRecoverable_mono {q n ℓ L : ℕ} {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂)
    {C : Finset (Fin n → Fin q)} (hC : IsListRecoverable C p₂ ℓ L) :
    IsListRecoverable C p₁ ℓ L := by
  rw [isListRecoverable_iff] at hC ⊢; intro Y
  refine (card_le_card fun c hc ↦ mem_inter.mpr ⟨(mem_inter.mp hc).1, mem_listRecBall.mpr
    ((mem_listRecBall.mp (mem_inter.mp hc).2).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))))⟩).trans_lt (hC Y)

/-- Repaired `\label{thm:informal-lb}`: for fixed `1 ≤ ℓ`, `ℓ < q`, and `ℓ < L`, there exists
`c_lb > 0` such that for every `ε > 0` there is a `(pStarLR q ℓ L + ε, ℓ, L)`-list-recoverable
code of size at least `c_lb / ε`. -/
theorem exists_code_listRecoverable_inv_eps {q ℓ L : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) :
    ∃ c_lb : ℝ, 0 < c_lb ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (C : Finset (Fin n → Fin q)),
        IsListRecoverable C (pStarLR q ℓ L + ε) ℓ L ∧ c_lb / ε ≤ (C.card : ℝ) := by
  classical
  obtain ⟨m₀, C_err, _, hsimplex⟩ := exists_listRecoverable_simplexCode hℓ hℓq hL
  let c₀ : ℝ := constrConst q ℓ L
  have hc₀_pos : 0 < c₀ := constrConst_pos hℓ hℓq hL
  let M₁ : ℕ := max m₀ (max 1 (Nat.ceil (2 * C_err / c₀)))
  have hM₁_bound : 2 * C_err / c₀ ≤ (M₁ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  let ε₀ : ℝ := c₀ / (2 * ((M₁ : ℝ) + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  let c_lb : ℝ := min ((q : ℝ) * c₀ / 4) (((L - 1 : ℕ) : ℝ) * ε₀)
  have hc_lb_pos : 0 < c_lb := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hL1 : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨c_lb, hc_lb_pos, fun ε hε ↦ ?_⟩
  by_cases hsmall : ε ≤ ε₀
  · have hratio_ge : (M₁ : ℝ) + 1 ≤ c₀ / (2 * ε) := by
      dsimp only [ε₀] at hsmall; rw [le_div_iff₀ (by positivity)] at hsmall ⊢; linarith
    let m : ℕ := Nat.floor (c₀ / (2 * ε))
    have hm_ge : M₁ + 1 ≤ m := Nat.le_floor (by exact_mod_cast hratio_ge)
    have hm_1 : 1 ≤ m :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hm_ge.trans' (Nat.le_succ M₁))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_1
    have hC_err_le : C_err / (m : ℝ) ^ 2 ≤ c₀ / (2 * (m : ℝ)) := by
      have h2C : 2 * C_err ≤ c₀ * (m : ℝ) := ((div_le_iff₀' hc₀_pos).mp hM₁_bound).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : M₁ ≤ m)) hc₀_pos.le)
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]; nlinarith
    have hε_le : ε ≤ c₀ / (2 * (m : ℝ)) := by
      have hm_fl : (m : ℝ) ≤ c₀ / (2 * ε) := Nat.floor_le (by positivity)
      rw [le_div_iff₀ (by positivity)] at hm_fl ⊢; linarith
    have hrad_le : pStarLR q ℓ L + ε ≤ pStarLR q ℓ L + c₀ / (m : ℝ) - C_err / (m : ℝ) ^ 2 := by
      have hhalf : c₀ / (m : ℝ) - c₀ / (2 * (m : ℝ)) = c₀ / (2 * (m : ℝ)) := by ring
      linarith
    have hm_lb : c₀ / (4 * ε) ≤ (m : ℝ) := by
      have hlt : c₀ / (2 * ε) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1m : (1 : ℝ) ≤ m := by exact_mod_cast hm_1
      have hdiv : c₀ / (2 * ε) ≤ 2 * (m : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)] at hdiv ⊢; linarith
    obtain ⟨n, C, _, hC_card, hC_LR⟩ :=
      hsimplex m ((le_max_left _ _).trans (hm_ge.trans' (Nat.le_succ M₁)))
    refine ⟨n, C, isListRecoverable_mono hrad_le hC_LR, ?_⟩
    calc c_lb / ε ≤ ((q : ℝ) * c₀ / 4) / ε := div_le_div_of_nonneg_right (min_le_left _ _) hε.le
      _ ≤ (q : ℝ) * (m : ℝ) := by
          rw [show ((q : ℝ) * c₀ / 4) / ε = (q : ℝ) * (c₀ / (4 * ε)) by ring]
          exact mul_le_mul_of_nonneg_left hm_lb (by positivity)
      _ = (C.card : ℝ) := by rw [hC_card, Nat.cast_mul]
  · let w : Fin (L - 1) → Fin L → Fin q := fun k i ↦
      if i.1 = k.1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hw_inj : Function.Injective w := fun k₁ k₂ hEq ↦ by
      have h := congrFun hEq ⟨k₁.1, by omega⟩; simp only [w, ↓reduceIte] at h
      split_ifs at h with h12
      · exact Fin.ext h12
      · exact absurd h (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩)
    let C : Finset (Fin L → Fin q) := Finset.univ.image w
    have hC_card : C.card = L - 1 := by
      rw [card_image_of_injective Finset.univ hw_inj, card_univ, Fintype.card_fin]
    refine ⟨L, C, ?_, ?_⟩
    · rw [isListRecoverable_iff]; intro Y
      exact lt_of_le_of_lt (card_le_card inter_subset_left) (by rw [hC_card]; omega)
    · calc c_lb / ε ≤ (((L - 1 : ℕ) : ℝ) * ε₀) / ε :=
            div_le_div_of_nonneg_right (min_le_right _ _) hε.le
        _ ≤ (((L - 1 : ℕ) : ℝ) * ε) / ε := by gcongr; exact (lt_of_not_ge hsmall).le
        _ = (C.card : ℝ) := by rw [hC_card, mul_div_cancel_right₀ _ hε.ne']

end Papers.arxiv_2309_01800
