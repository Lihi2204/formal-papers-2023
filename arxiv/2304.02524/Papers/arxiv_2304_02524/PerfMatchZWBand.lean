module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.PerfMatchZWBridge

import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq

/-!
# Appendix C (Part 3a): ZW-Calculus Band Contractions for `xsatToPerfMatchGraph`

This module proves the band-contraction identities (`zw_merge_chain_eq`,
`perfMatch_zwCoreGraph_mod_after_z3`) contracting the `Z_1`-merge chain, reducing every
`diag(1, 2)` chain modulo `2^(L + 1) + 1`, and eliminating `e2` negation edges and `Z_3`
copy gadgets (`Theorem 8`, `qpl_paper.tex:769–811`).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Basic Equivs, Modular Algebra, and Core Gadget Identities -/

private def finProdEquiv_zw (n k : ℕ) : Fin (n * k) ≃ Fin n × Fin k where
  toFun p :=
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Fin.elim0 (finCongr (Nat.mul_zero n) p)
      · exact hk
    (⟨p.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm n k ▸ p.2)⟩, ⟨p.1 % k, Nat.mod_lt _ hk⟩)
  invFun q :=
    ⟨q.1.1 * k + q.2.1, by
      calc q.1.1 * k + q.2.1 < q.1.1 * k + k := Nat.add_lt_add_left q.2.2 _
        _ = (q.1.1 + 1) * k := (Nat.succ_mul q.1.1 k).symm
        _ ≤ n * k := Nat.mul_le_mul_right k q.1.2⟩
  left_inv p := by ext; simp [Nat.div_add_mod']
  right_inv q := by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) q.2.2
    ext
    · simp [Nat.mul_comm q.1.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt q.2.2]
    · simp [Nat.mod_eq_of_lt q.2.2]

private lemma wInt_map_finRange {α : Type*} (n : ℕ) (g : Fin n → α) (β : α → Bool) :
    wInt ((List.finRange n).map g).length (fun j ↦ β ((List.finRange n).map g)[j]) =
      wInt n (fun i ↦ β (g i)) := by
  have hlen : ((List.finRange n).map g).length = n := by simp
  let e : Fin ((List.finRange n).map g).length ≃ Fin n := finCongr hlen
  have heq : ∀ j : Fin ((List.finRange n).map g).length,
      ((List.finRange n).map g)[j] = g (e j) := fun j ↦ by
    change ((List.finRange n).map g)[j.1]'j.2 = g ⟨j.1, _⟩
    rw [List.getElem_map, List.getElem_finRange]; rfl
  rw [wInt_def, wInt_def]
  congr 1; congr 1
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq] at hj ⊢; exact hj)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun k hk ↦ ⟨e.symm k, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq, Equiv.apply_symm_apply] at hk ⊢
      exact hk, e.apply_symm_apply k⟩)

private lemma modEq_finset_prod {ι : Type*} (s : Finset ι) {M : ℤ} (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD M]) : (∏ i ∈ s, f i) ≡ ∏ i ∈ s, g i [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma modEq_finset_sum {ι : Type*} (s : Finset ι) {M : ℤ} (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD M]) : (∑ i ∈ s, f i) ≡ ∑ i ∈ s, g i [ZMOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma zw_z1_dot_eq_one (x : Bool) :
    (∑ z : Bool, zwZInt 2 ![x, z] * zwZInt 1 ![z]) = 1 := by
  cases x <;> decide

private lemma zw_z2_diag_split {nOne c tp : ℕ} (F : Fin (nOne + 2 * c + tp) → ℤ) :
    (∏ d : Fin (nOne + 2 * c + tp), F d) =
      (∏ i : Fin nOne, F ⟨i.1, by omega⟩) *
      (∏ k : Fin c,
        F ⟨nOne + 2 * k.1, by omega⟩ * F ⟨nOne + 2 * k.1 + 1, by omega⟩) *
      (∏ f : Fin tp, F ⟨nOne + 2 * c + f.1, by omega⟩) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  congr 1; congr 1
  let e : Fin (2 * c) ≃ Fin c × Fin 2 :=
    (finCongr (Nat.mul_comm 2 c)).trans (finProdEquiv_zw c 2)
  have hprod : (∏ i : Fin (2 * c), F (Fin.castAdd tp (Fin.natAdd nOne i))) =
      ∏ q : Fin c × Fin 2, F ⟨nOne + (q.1.1 * 2 + q.2.1), by omega⟩ :=
    Fintype.prod_equiv e _ _ (fun i ↦ by
      congr 1; ext
      dsimp only [e, finProdEquiv_zw, Equiv.trans_apply, finCongr_apply,
        Fin.val_castAdd, Fin.val_natAdd, Fin.val_cast]
      simp [Nat.div_add_mod'])
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_two]
  congr 1
  · congr 1; ext; dsimp only; omega
  · congr 1; ext; dsimp only; omega

private lemma zw_z3_core_gadget_eq_int (in0 out1 lit2 : Bool) :
    (∑ z1p3 : Bool, ∑ f3 : Fin 8 → Bool, ∑ f6 : Fin 4 → Bool,
      wInt 2 ![in0, f3 0] * wInt 2 ![out1, f3 1] *
      wInt 3 ![lit2, f3 2, f6 0] * wInt 3 ![z1p3, f3 3, f6 2] *
      wInt 3 ![f3 1, f3 4, f3 5] * wInt 3 ![f3 0, f3 6, f3 7] *
      wInt 4 ![f3 3, f3 4, f3 6, f6 1] * wInt 4 ![f3 2, f3 5, f3 7, f6 3] *
      zwZInt 2 ![f6 0, f6 1] * zwZInt 2 ![f6 2, f6 3] * zwZInt 1 ![z1p3]) =
    2 * zwZInt 3 ![in0, lit2, out1] := by
  let e : (Fin 8 → Bool) × (Fin 4 → Bool) ≃
      Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
    { toFun := fun ⟨f3, f6⟩ ↦
        (f3 0, f3 1, f3 2, f6 0, f6 1, f3 3, f6 2, f6 3, f3 5, f3 7, f3 6, f3 4)
      invFun := fun t ↦
        (![t.1, t.2.1, t.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2,
           t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1],
         ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1])
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (funext fun i ↦ by fin_cases i <;> rfl) (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ↦ rfl }
  have hsum12 : ∀ G : (Bool × Bool × Bool × Bool × Bool × Bool ×
      Bool × Bool × Bool × Bool × Bool × Bool) → ℤ,
      (∑ t, G t) = ∑ a0, ∑ a1, ∑ a2, ∑ b0, ∑ b1, ∑ a3, ∑ b2, ∑ b3,
        ∑ a5, ∑ a7, ∑ a6, ∑ a4,
          G (a0, a1, a2, b0, b1, a3, b2, b3, a5, a7, a6, a4) := by
    intro G; iterate 10 (rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [Fintype.sum_prod_type]
  rw [zw_z3_gadget_eq_int]
  refine Finset.sum_congr rfl fun z1p3 _ ↦ ?_
  let H (a0 a1 a2 b0 b1 a3 b2 b3 a5 a7 a6 a4 : Bool) : ℤ :=
    wInt 2 ![in0, a0] * wInt 2 ![out1, a1] *
    wInt 3 ![lit2, a2, b0] * wInt 3 ![z1p3, a3, b2] *
    wInt 3 ![a5, a4, a1] * wInt 3 ![a7, a6, a0] *
    wInt 4 ![a5, a7, a2, b3] * wInt 4 ![a6, a4, b1, a3] *
    zwZInt 1 ![z1p3] * zwZInt 2 ![b0, b1] * zwZInt 2 ![b2, b3]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e _
    (fun t ↦ H t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1
      t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2)
    fun ⟨f3, f6⟩ ↦ ?_).trans (hsum12 _)
  simp only [e, H, Equiv.coe_fn_mk]
  have h4 : wInt 3 ![f3 1, f3 4, f3 5] = wInt 3 ![f3 5, f3 4, f3 1] :=
    wInt_of_bij ![2, 1, 0] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  have h5 : wInt 3 ![f3 0, f3 6, f3 7] = wInt 3 ![f3 7, f3 6, f3 0] :=
    wInt_of_bij ![2, 1, 0] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  have h6 : wInt 4 ![f3 3, f3 4, f3 6, f6 1] = wInt 4 ![f3 6, f3 4, f6 1, f3 3] :=
    wInt_of_bij ![3, 1, 0, 2] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  have h7 : wInt 4 ![f3 2, f3 5, f3 7, f6 3] = wInt 4 ![f3 5, f3 7, f3 2, f6 3] :=
    wInt_of_bij ![2, 0, 1, 3] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  rw [h4, h5, h6, h7]; ring1

/-! ### 2. Wire Decomposition and Band Contractions -/

private def zwWireFromMid (Cs : CNF ℕ)
    (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f4 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool)
    (f5 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (f8 : Fin ((zwFlatLits Cs).length - 1) → Fin 4 → Bool)
    (f9 : Fin ((zwFlatLits Cs).length - 1) → Fin 2 → Bool)
    (zFinal : Bool) : ZWEdgeIdx Cs → Bool
  | .e1 e => f1 e
  | .e2 idx => f2 idx
  | .e3 k r => f3 k r
  | .e4 d s r => f4 d s r
  | .e5 d s => f5 d s
  | .e6 k r => f6 k r
  | .e7 f r => f7 f r
  | .e8 j r => f8 j r
  | .e9 j r => f9 j r
  | .e10 _ => zFinal

private def zwPreWireEquiv (Cs : CNF ℕ) :
    ({x : ZWEdgeIdx Cs // ∀ r, x ≠ .e10 r} → Bool) ≃
      (Fin (zwFlatLits Cs).length → Bool) ×
      (Fin (zwNegOccs (zwFlatLits Cs)).length → Bool) ×
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool) ×
      (Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool) ×
      (Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool) ×
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool) ×
      (Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool) ×
      (Fin ((zwFlatLits Cs).length - 1) → Fin 4 → Bool) ×
      (Fin ((zwFlatLits Cs).length - 1) → Fin 2 → Bool) where
  toFun f :=
    (fun e ↦ f ⟨.e1 e, fun r h ↦ by cases h⟩,
     fun idx ↦ f ⟨.e2 idx, fun r h ↦ by cases h⟩,
     fun k r ↦ f ⟨.e3 k r, fun r' h ↦ by cases h⟩,
     fun d s r ↦ f ⟨.e4 d s r, fun r' h ↦ by cases h⟩,
     fun d s ↦ f ⟨.e5 d s, fun r' h ↦ by cases h⟩,
     fun k r ↦ f ⟨.e6 k r, fun r' h ↦ by cases h⟩,
     fun g r ↦ f ⟨.e7 g r, fun r' h ↦ by cases h⟩,
     fun j r ↦ f ⟨.e8 j r, fun r' h ↦ by cases h⟩,
     fun j r ↦ f ⟨.e9 j r, fun r' h ↦ by cases h⟩)
  invFun t x :=
    match hx : x.1 with
    | .e1 e => t.1 e
    | .e2 idx => t.2.1 idx
    | .e3 k r => t.2.2.1 k r
    | .e4 d s r => t.2.2.2.1 d s r
    | .e5 d s => t.2.2.2.2.1 d s
    | .e6 k r => t.2.2.2.2.2.1 k r
    | .e7 g r => t.2.2.2.2.2.2.1 g r
    | .e8 j r => t.2.2.2.2.2.2.2.1 j r
    | .e9 j r => t.2.2.2.2.2.2.2.2 j r
    | .e10 r => False.elim (x.2 r hx)
  left_inv f := by
    ext x; rcases x with ⟨x, hx⟩; cases x with
    | e10 r => exact absurd rfl (hx r)
    | _ => rfl
  right_inv t := by
    rcases t with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩; rfl

private def zwPreWireFn (Cs : CNF ℕ)
    (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f4 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool)
    (f5 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (f8 : Fin ((zwFlatLits Cs).length - 1) → Fin 4 → Bool)
    (f9 : Fin ((zwFlatLits Cs).length - 1) → Fin 2 → Bool)
    (zFinal : Bool) : ZWEdgeIdx Cs → Bool
  | .e10 _ => zFinal
  | y => if h : ∀ r, y ≠ .e10 r then
      (zwPreWireEquiv Cs).symm (f1, f2, f3, f4, f5, f6, f7, f8, f9) ⟨y, h⟩ else false

private lemma zwWireFromMid_eq_preWire (Cs : CNF ℕ)
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal) (x : ZWEdgeIdx Cs) :
    zwPreWireFn Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal x =
      zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal x := by
  cases x with
  | e10 r => rfl
  | _ => dsimp only [zwPreWireFn]; rw [dite_eq_left (fun _ h' ↦ by cases h')]; rfl

private def mergeWireEquiv (k' : ℕ) :
    (Fin k' → Fin 2 → Bool) × Bool ≃ (Fin (k' + 1) → Bool) × (Fin k' → Bool) :=
  match k' with
  | 0 =>
    { toFun := fun p ↦ (fun _ ↦ p.2, Fin.elim0)
      invFun := fun q ↦ (Fin.elim0, q.1 0)
      left_inv := fun _ ↦ Prod.ext (funext fun j ↦ Fin.elim0 j) rfl
      right_inv := fun _ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (funext fun j ↦ Fin.elim0 j) }
  | k'' + 1 =>
    { toFun := fun p ↦
        (fun i ↦ if _ : i.1 = 0 then p.1 ⟨0, Nat.succ_pos _⟩ 0
                 else p.1 ⟨i.1 - 1, by omega⟩ 1,
         fun j ↦ if hj : j.1 + 1 < k'' + 1 then p.1 ⟨j.1 + 1, hj⟩ 0 else p.2)
      invFun := fun q ↦
        (fun j r ↦ if r.1 = 0 then
            if _ : j.1 = 0 then q.1 0 else q.2 ⟨j.1 - 1, by omega⟩
          else q.1 ⟨j.1 + 1, by omega⟩,
         q.2 ⟨k'', Nat.lt_succ_self _⟩)
      left_inv := fun ⟨f9, zf⟩ ↦ by
        refine Prod.ext (funext fun j ↦ funext fun r ↦ ?_) ?_
        · fin_cases r
          · by_cases hj0 : j.1 = 0
            · obtain rfl : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj0; rfl
            · dsimp only
              simp only [↓reduceIte, hj0,
                show j.1 - 1 + 1 < k'' + 1 by omega, ↓reduceDIte]
              exact congrArg (fun x ↦ f9 x 0) (Fin.ext (by dsimp only; omega))
          · dsimp only
            simp only [Nat.one_ne_zero, ↓reduceIte,
              show ¬(j.1 + 1 = 0) by omega, ↓reduceDIte]
            exact congrArg (fun x ↦ f9 x 1) (Fin.ext (by dsimp only; omega))
        · dsimp only; simp only [lt_irrefl, ↓reduceDIte]
      right_inv := fun ⟨zIn, zOut⟩ ↦ by
        refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
        · by_cases hi0 : i.1 = 0
          · obtain rfl : i = 0 := Fin.ext hi0; rfl
          · dsimp only
            simp only [hi0, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]
            exact congrArg zIn (Fin.ext (by dsimp only; omega))
        · by_cases hj : j.1 + 1 < k'' + 1
          · dsimp only
            simp only [hj, Fin.val_zero, show ¬(j.1 + 1 = 0) by omega, ↓reduceIte, ↓reduceDIte]
            exact congrArg zOut (Fin.ext (by dsimp only; omega))
          · dsimp only; simp only [hj, ↓reduceDIte]
            exact congrArg zOut (Fin.ext (by dsimp only; omega)) }

private def diag4RotEquiv : (Fin 6 → Bool) ≃ (Fin 6 → Bool) where
  toFun w i := match i.1 with | 3 => w 4 | 4 => w 5 | 5 => w 3 | _ => w i
  invFun w i := match i.1 with | 3 => w 5 | 4 => w 3 | 5 => w 4 | _ => w i
  left_inv w := funext fun i ↦ by fin_cases i <;> rfl
  right_inv w := funext fun i ↦ by fin_cases i <;> rfl

private lemma zwVFactor_clause {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (β : ZWEdgeIdx Cs → Bool) (u : Fin Cs.length) :
    zwVFactor Cs β u.1 =
      wInt Cs[u.1].length
        (fun i ↦ β (.e1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩)) := by
  rw [zwVFactor_def, wInt_of_perm_map (incZWEdges_clause hCs hne u) β, wInt_map_finRange]

private lemma zwVFactor_neg {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (β : ZWEdgeIdx Cs → Bool) (idx : Fin (zwNegOccs (zwFlatLits Cs)).length) :
    zwVFactor Cs β (zwBaseNeg Cs + idx.1) =
      wInt 2 ![β (.e1 ⟨(zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2,
        (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩), β (.e2 idx)] := by
  rw [zwVFactor_def, wInt_of_perm_map (incZWEdges_neg hCs hne idx) β]
  exact wInt_list2 β _ _

private lemma zwVFactor_z3 {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (β : ZWEdgeIdx Cs → Bool) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    (∏ r : Fin 8, zwVFactor Cs β (zwZ3V Cs k.1 r.1)) =
      wInt 2 ![β (zwZ3In0Edge Cs k), β (.e3 k ⟨0, by omega⟩)] *
      wInt 2 ![β (zwZ3Out1Edge Cs (zwFlatLits_pos_of_ne_nil hCs hne) k), β (.e3 k ⟨1, by omega⟩)] *
      wInt 3 ![β (zwPosOrNegEdge Cs ⟨(zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2,
        (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩),
        β (.e3 k ⟨2, by omega⟩), β (.e6 k ⟨0, by omega⟩)] *
      wInt 3 ![β (zwZ1PortEdge Cs (zwFlatLits_pos_of_ne_nil hCs hne)
        ⟨(zwOneOccs (zwFlatLits Cs)).length + (zwLastMultiOccs (zwFlatLits Cs)).length + k.1, by
          have hsum := (zw_nOne_add_nMulti_add_c_eq (zwFlatLits Cs)).2
          have := k.2; omega⟩),
        β (.e3 k ⟨3, by omega⟩), β (.e6 k ⟨2, by omega⟩)] *
      wInt 3 ![β (.e3 k ⟨1, by omega⟩), β (.e3 k ⟨4, by omega⟩), β (.e3 k ⟨5, by omega⟩)] *
      wInt 3 ![β (.e3 k ⟨0, by omega⟩), β (.e3 k ⟨6, by omega⟩), β (.e3 k ⟨7, by omega⟩)] *
      wInt 4 ![β (.e3 k ⟨3, by omega⟩), β (.e3 k ⟨4, by omega⟩),
        β (.e3 k ⟨6, by omega⟩), β (.e6 k ⟨1, by omega⟩)] *
      wInt 4 ![β (.e3 k ⟨2, by omega⟩), β (.e3 k ⟨5, by omega⟩),
        β (.e3 k ⟨7, by omega⟩), β (.e6 k ⟨3, by omega⟩)] := by
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hr : ∀ r : Fin 8, zwVFactor Cs β (zwZ3V Cs k.1 r.1) =
      wInt (zwZ3IncidentList Cs hL k r).length
        (fun j ↦ β (zwZ3IncidentList Cs hL k r)[j]) := fun r ↦ by
    rw [zwVFactor_def]; exact wInt_of_perm_map (incZWEdges_z3 hCs hne k r) β
  have h0 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 0 = [_, _] from rfl) β).trans (wInt_list2 β _ _)
  have h1 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 1 = [_, _] from rfl) β).trans (wInt_list2 β _ _)
  have h2 : wInt (zwZ3IncidentList Cs hL k 2).length
      (fun j ↦ β (zwZ3IncidentList Cs hL k 2)[j]) =
      wInt 3 ![β (zwPosOrNegEdge Cs ⟨(zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2,
          (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩),
        β (.e3 k ⟨2, by omega⟩), β (.e6 k ⟨0, by omega⟩)] := by
    rw [wInt_list_eq_of_eq (show zwZ3IncidentList Cs hL k 2 = [_, _, _] from rfl), wInt_list3]
  have h3 : wInt (zwZ3IncidentList Cs hL k 3).length
      (fun j ↦ β (zwZ3IncidentList Cs hL k 3)[j]) =
      wInt 3 ![β (zwZ1PortEdge Cs hL
          ⟨(zwOneOccs (zwFlatLits Cs)).length + (zwLastMultiOccs (zwFlatLits Cs)).length + k.1, by
            have hsum := (zw_nOne_add_nMulti_add_c_eq (zwFlatLits Cs)).2
            have := k.2; omega⟩),
        β (.e3 k ⟨3, by omega⟩), β (.e6 k ⟨2, by omega⟩)] := by
    rw [wInt_list_eq_of_eq (show zwZ3IncidentList Cs hL k 3 = [_, _, _] from rfl), wInt_list3]
  have h4 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 4 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  have h5 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 5 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  have h6 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 6 = [_, _, _, _] from rfl) β).trans (wInt_list4 β _ _ _ _)
  have h7 := (wInt_list_eq_of_eq
    (show zwZ3IncidentList Cs hL k 7 = [_, _, _, _] from rfl) β).trans (wInt_list4 β _ _ _ _)
  rw [Fin.prod_univ_eight]; simp_rw [hr]; rw [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma zwVFactor_diag {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal) (d : Fin (zwNumZ2 (zwFlatLits Cs))) :
    let β := zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
    let hL := zwFlatLits_pos_of_ne_nil hCs hne
    (∏ s : Fin ((zwFlatLits Cs).length + 1),
      ∏ r : Fin 6, zwVFactor Cs β (zwDiagV Cs d.1 s.1 r.1)) =
      diag12Prod (zwFlatLits Cs).length (β (zwDiagStartEdge Cs d))
        (β (zwDiagEndEdge Cs hL d)) (f5 d) (fun s ↦ diag4RotEquiv (f4 d s)) := by
  intro β hL
  rw [diag12Prod_def]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hr : ∀ r : Fin 6, zwVFactor Cs β (zwDiagV Cs d.1 s.1 r.1) =
      wInt (zwDiagIncidentList Cs hL d s r).length
        (fun j ↦ β (zwDiagIncidentList Cs hL d s r)[j]) := fun r ↦ by
    rw [zwVFactor_def]; exact wInt_of_perm_map (incZWEdges_diag hCs hne d s r) β
  have h0 : wInt (zwDiagIncidentList Cs hL d s 0).length
      (fun j ↦ β (zwDiagIncidentList Cs hL d s 0)[j]) =
      wInt 2 ![if _h0 : s.1 = 0 then β (zwDiagStartEdge Cs d) else f5 d ⟨s.1 - 1, by omega⟩,
        f4 d s ⟨0, by omega⟩] := by
    rw [wInt_list_eq_of_eq (show zwDiagIncidentList Cs hL d s 0 = [_, _] from rfl), wInt_list2]
    congr 1; ext i; fin_cases i <;> dsimp only <;> [split_ifs <;> rfl; rfl]
  have h1 : wInt (zwDiagIncidentList Cs hL d s 1).length
      (fun j ↦ β (zwDiagIncidentList Cs hL d s 1)[j]) =
      wInt 2 ![if hsL : s.1 + 1 = (zwFlatLits Cs).length + 1 then β (zwDiagEndEdge Cs hL d)
          else f5 d ⟨s.1, by have := s.2; omega⟩,
        f4 d s ⟨1, by omega⟩] := by
    rw [wInt_list_eq_of_eq (show zwDiagIncidentList Cs hL d s 1 = [_, _] from rfl), wInt_list2]
    congr 1; ext i; fin_cases i <;> dsimp only
    · split_ifs with ha hb <;> first | rfl | omega
    · rfl
  have h2 := (wInt_list_eq_of_eq
    (show zwDiagIncidentList Cs hL d s 2 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  have h3 := (wInt_list_eq_of_eq
    (show zwDiagIncidentList Cs hL d s 3 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  have h4 := (wInt_list_eq_of_eq
    (show zwDiagIncidentList Cs hL d s 4 = [_, _] from rfl) β).trans (wInt_list2 β _ _)
  have h5 : wInt (zwDiagIncidentList Cs hL d s 5).length
      (fun j ↦ β (zwDiagIncidentList Cs hL d s 5)[j]) =
      wInt 2 ![diag4RotEquiv (f4 d s) 4, diag4RotEquiv (f4 d s) 5] := by
    rw [wInt_list_eq_of_eq (show zwDiagIncidentList Cs hL d s 5 = [_, _] from rfl), wInt_list2]
    exact wInt_of_bij ![1, 0] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  rw [Fin.prod_univ_six]; simp_rw [hr]; rw [h0, h1, h2, h3, h4, h5, diag12Step_def]; rfl

private lemma zwVFactor_merge {Cs : CNF ℕ} (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ [])
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal) (j : Fin ((zwFlatLits Cs).length - 1)) :
    let β := zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
    (∏ r : Fin 4, zwVFactor Cs β (zwMergeV Cs j.1 r.1)) =
      z1MergeStep (f9 j 0) (f9 j 1) (β (zwMergeOutEdge Cs j)) (f8 j) := by
  intro β
  have hr : ∀ r : Fin 4, zwVFactor Cs β (zwMergeV Cs j.1 r.1) =
      wInt (zwMergeIncidentList Cs j r).length
        (fun i ↦ β (zwMergeIncidentList Cs j r)[i]) := fun r ↦ by
    rw [zwVFactor_def]; exact wInt_of_perm_map (incZWEdges_merge hCs hne j r) β
  have h0 := (wInt_list_eq_of_eq
    (show zwMergeIncidentList Cs j 0 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  have h1 := (wInt_list_eq_of_eq
    (show zwMergeIncidentList Cs j 1 = [_, _] from rfl) β).trans (wInt_list2 β _ _)
  have h2 : wInt (zwMergeIncidentList Cs j 2).length
      (fun i ↦ β (zwMergeIncidentList Cs j 2)[i]) =
      wInt 3 ![f8 j ⟨3, by omega⟩, f8 j ⟨0, by omega⟩, f8 j ⟨2, by omega⟩] := by
    rw [wInt_list_eq_of_eq (show zwMergeIncidentList Cs j 2 = [_, _, _] from rfl), wInt_list3]
    exact wInt_of_bij ![1, 2, 0] (by decide) (by decide) _ _ (fun i ↦ by fin_cases i <;> rfl)
  have h3 := (wInt_list_eq_of_eq
    (show zwMergeIncidentList Cs j 3 = [_, _, _] from rfl) β).trans (wInt_list3 β _ _ _)
  rw [Fin.prod_univ_four]; simp_rw [hr]; rw [h0, h1, h2, h3, z1MergeStep_def]; rfl

private def zwPadZIn (L : ℕ) (zIn : Fin L → Bool) : Fin ((L - 1) + 1) → Bool :=
  fun i ↦ if h : i.1 < L then zIn ⟨i.1, h⟩ else false

private lemma zwPadZIn_restrict (L : ℕ) (hL : 0 < L) (w : Fin ((L - 1) + 1) → Bool) :
    zwPadZIn L (fun p : Fin L ↦ w ⟨p.1, by omega⟩) = w := by
  funext i; dsimp only [zwPadZIn]; simp only [show i.1 < L by omega, ↓reduceDIte]

private lemma mergeWireEquiv_symm_snd_one {L : ℕ} (hL : L = 1)
    (zIn : Fin L → Bool) (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).2 = zIn ⟨0, by omega⟩ := by
  subst hL; rfl

private lemma mergeWireEquiv_symm_fst_zero {L : ℕ} (hL : 2 ≤ L)
    (zIn : Fin L → Bool) (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).1 ⟨0, by omega⟩ 0 =
      zIn ⟨0, by omega⟩ := by
  obtain ⟨k'', rfl⟩ : ∃ k'', L = k'' + 2 := ⟨L - 2, by omega⟩; rfl

private lemma mergeWireEquiv_symm_fst_succ {L : ℕ} {p : ℕ} (hp0 : p ≠ 0) (hpL : p < L)
    (zIn : Fin L → Bool) (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).1 ⟨p - 1, by omega⟩ 1 =
      zIn ⟨p, hpL⟩ := by
  obtain ⟨k'', rfl⟩ : ∃ k'', L = k'' + 2 := ⟨L - 2, by omega⟩
  change ((mergeWireEquiv (k'' + 1)).symm (zwPadZIn (k'' + 2) zIn, zOut)).1
    ⟨p - 1, by omega⟩ 1 = _
  dsimp only [mergeWireEquiv]
  simp only [Equiv.coe_fn_symm_mk, zwPadZIn, show p - 1 + 1 < k'' + 2 by omega, ↓reduceDIte]
  exact congrArg zIn (Fin.ext (by dsimp only; omega))

private lemma mergeWireEquiv_symm_fst_succ0 {L : ℕ} {j : ℕ} (hj : j + 1 < L - 1)
    (zIn : Fin L → Bool) (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).1 ⟨j + 1, hj⟩ 0 =
      zOut ⟨j, by omega⟩ := by
  obtain ⟨k'', rfl⟩ : ∃ k'', L = k'' + 2 := ⟨L - 2, by omega⟩
  change ((mergeWireEquiv (k'' + 1)).symm (zwPadZIn (k'' + 2) zIn, zOut)).1
    ⟨j + 1, hj⟩ 0 = _
  dsimp only [mergeWireEquiv]
  simp only [Equiv.coe_fn_symm_mk, show ¬(j + 1 = 0) by omega, ↓reduceDIte]
  exact congrArg zOut (Fin.ext (by dsimp only; omega))

private lemma mergeWireEquiv_symm_snd {L : ℕ} (hL : 2 ≤ L)
    (zIn : Fin L → Bool) (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).2 = zOut ⟨L - 2, by omega⟩ := by
  obtain ⟨k'', rfl⟩ : ∃ k'', L = k'' + 2 := ⟨L - 2, by omega⟩; rfl

private lemma zwZ1PortEdge_wire_eq {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 f8)
    (zIn : Fin (zwFlatLits Cs).length → Bool)
    (zOut : Fin ((zwFlatLits Cs).length - 1) → Bool)
    (p : Fin (zwFlatLits Cs).length) :
    let q := (mergeWireEquiv ((zwFlatLits Cs).length - 1)).symm (zwPadZIn _ zIn, zOut)
    zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 q.1 q.2 (zwZ1PortEdge Cs hL p) = zIn p := by
  rw [zwZ1PortEdge_def]
  by_cases hL1 : (zwFlatLits Cs).length = 1
  · simp only [hL1, ↓reduceDIte, zwWireFromMid]
    rw [show p = ⟨0, by omega⟩ from Fin.ext (by omega)]
    exact mergeWireEquiv_symm_snd_one hL1 zIn zOut
  · have hL2 : 2 ≤ (zwFlatLits Cs).length := by omega
    simp only [hL1, ↓reduceDIte]
    by_cases hp0 : p.1 = 0
    · simp only [hp0, ↓reduceDIte, zwWireFromMid]
      rw [show p = ⟨0, hL⟩ from Fin.ext hp0]
      exact mergeWireEquiv_symm_fst_zero hL2 zIn zOut
    · simp only [hp0, ↓reduceDIte, zwWireFromMid]
      exact mergeWireEquiv_symm_fst_succ hp0 p.2 zIn zOut

private lemma zwMergeOutEdge_wire_eq {Cs : CNF ℕ}
    (f1 f2 f3 f4 f5 f6 f7 f8)
    (zIn : Fin (zwFlatLits Cs).length → Bool)
    (zOut : Fin ((zwFlatLits Cs).length - 1) → Bool)
    (j : Fin ((zwFlatLits Cs).length - 1)) :
    let q := (mergeWireEquiv ((zwFlatLits Cs).length - 1)).symm (zwPadZIn _ zIn, zOut)
    zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 q.1 q.2 (zwMergeOutEdge Cs j) = zOut j := by
  have hL2 : 2 ≤ (zwFlatLits Cs).length := by have := j.2; omega
  rw [zwMergeOutEdge_def]
  by_cases hj : j.1 + 1 < (zwFlatLits Cs).length - 1
  · simp only [hj, ↓reduceDIte, zwWireFromMid]
    exact mergeWireEquiv_symm_fst_succ0 hj zIn zOut
  · simp only [hj, ↓reduceDIte, zwWireFromMid]
    have hj_eq : j = ⟨(zwFlatLits Cs).length - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq]
    exact mergeWireEquiv_symm_snd hL2 zIn zOut

private lemma z1FinalWire_wire_eq (L : ℕ) (hL : 0 < L) (zIn : Fin L → Bool)
    (zOut : Fin (L - 1) → Bool) :
    ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).2 =
      z1FinalWire (L - 1) (zwPadZIn L zIn) zOut := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [z1FinalWire_def]; cases L' <;> rfl

private lemma zwZ1PortEdge_eq_zIn_of_lt {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 f8 zIn zOut) {p : ℕ} (hp : p < (zwFlatLits Cs).length) :
    let q := (mergeWireEquiv ((zwFlatLits Cs).length - 1)).symm (zwPadZIn _ zIn, zOut)
    zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 q.1 q.2 (zwZ1PortEdge Cs hL ⟨p, hp⟩) =
      zIn ⟨p, hp⟩ :=
  zwZ1PortEdge_wire_eq hL f1 f2 f3 f4 f5 f6 f7 f8 zIn zOut ⟨p, hp⟩

private lemma zw_merge_chain_eq {L : ℕ} (hL : 0 < L)
    (G : (Fin L → Bool) → ℤ) :
    (∑ f9 : Fin (L - 1) → Fin 2 → Bool, ∑ zFinal : Bool, ∑ f8 : Fin (L - 1) → Fin 4 → Bool,
      G (fun p ↦ (mergeWireEquiv (L - 1) (f9, zFinal)).1 ⟨p.1, by omega⟩) *
      (∏ j : Fin (L - 1),
        z1MergeStep (f9 j 0) (f9 j 1)
          (if hj : j.1 + 1 < L - 1 then f9 ⟨j.1 + 1, hj⟩ 0 else zFinal) (f8 j)) *
      zwZInt 1 ![zFinal]) =
    (∑ zIn : Fin L → Bool, G zIn * ∏ i : Fin L, zwZInt 1 ![zIn i]) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  simp only [Nat.succ_sub_one]
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv (mergeWireEquiv L') _
    (fun q ↦ ∑ mw : Fin L' → Fin 4 → Bool,
      G q.1 * z1MergeProd L' q.1 q.2 mw * zwZInt 1 ![z1FinalWire L' q.1 q.2])
    (fun ⟨f9, zf⟩ ↦ ?_)]
  · rw [Fintype.sum_prod_type, ← sum_z1MergeProd L' G]
  · dsimp only
    refine Finset.sum_congr rfl fun mw _ ↦ ?_
    have hfin : zf =
        z1FinalWire L' (mergeWireEquiv L' (f9, zf)).1 (mergeWireEquiv L' (f9, zf)).2 := by
      have hl := congrArg Prod.snd ((mergeWireEquiv L').left_inv (f9, zf)).symm
      cases L' <;> exact hl
    have hG_eq : G (fun p ↦ (mergeWireEquiv L' (f9, zf)).1 ⟨p.1, p.2⟩) =
        G (mergeWireEquiv L' (f9, zf)).1 := by congr 1
    rw [hG_eq]
    cases L' with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, z1MergeProd_def, z1FinalWire_def,
        ↓reduceDIte]; rfl
    | succ k'' =>
      rw [← hfin, z1MergeProd_def]; congr 1; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [mergeWireEquiv]
      simp only [Equiv.coe_fn_mk, Fin.val_zero, Nat.succ_ne_zero, ↓reduceDIte]
      have h1 : (if _h0 : j.1 = 0 then f9 ⟨0, Nat.succ_pos k''⟩ 0
          else if hj : j.1 - 1 + 1 < k'' + 1 then f9 ⟨j.1 - 1 + 1, hj⟩ 0 else zf) = f9 j 0 := by
        split_ifs with h0 hj <;> first
          | exact absurd j.2 (by omega)
          | exact congrArg (fun x ↦ f9 x 0) (Fin.ext (by dsimp only; omega))
      have h2 : f9 ⟨j.1 + 1 - 1, by omega⟩ 1 = f9 j 1 :=
        congrArg (fun x ↦ f9 x 1) (Fin.ext (by dsimp only; omega))
      rw [h1, h2]

/-! ### 3. Eliminating `f2`, `diag(1,2)`, Degree-1 `Z_1`, and `Z_3` Gadgets -/

/-- Polarity-adjusted Boolean value of `f1` at literal `e`. -/ @[expose]
def litVal (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (e : Fin (zwFlatLits Cs).length) : Bool :=
  if ((zwFlatLits Cs).getD e.1 (0, false)).2 then f1 e else !(f1 e)

lemma litVal_def (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (e : Fin (zwFlatLits Cs).length) :
    litVal Cs f1 e = if ((zwFlatLits Cs).getD e.1 (0, false)).2 then f1 e else !(f1 e) := rfl

/-- Product of clause `wInt` factors over `Cs`. -/ @[expose]
def clauseProd (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool) : ℤ :=
  ∏ u : Fin Cs.length, wInt Cs[u.1].length
    (fun i ↦ f1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩)

lemma clauseProd_eq_ite {Cs : CNF ℕ} (f1 : Fin (zwFlatLits Cs).length → Bool) :
    clauseProd Cs f1 =
      if ∀ u : Fin Cs.length,
        (Finset.univ.filter fun i : Fin Cs[u.1].length ↦
          f1 ⟨zwLitPrefixLen Cs u.1 + i.1, (zwFlatLits_getElem Cs u.2 i.2).1⟩ = true).card = 1
      then 1 else 0 := by
  dsimp only [clauseProd]; simp_rw [wInt_def]
  split_ifs with h
  · exact Finset.prod_eq_one fun u _ ↦ by simp [h u]
  · push Not at h; obtain ⟨u, hu⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

private def zwMidBeta (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f4 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool)
    (f5 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zIn : Fin (zwFlatLits Cs).length → Bool) : ZWEdgeIdx Cs → Bool :=
  let q := (mergeWireEquiv ((zwFlatLits Cs).length - 1)).symm (zwPadZIn _ zIn, fun _ ↦ false)
  zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 (fun _ _ ↦ false) q.1 q.2

private def zwF2Of (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool) :
    Fin (zwNegOccs (zwFlatLits Cs)).length → Bool :=
  fun idx ↦ !(f1 ⟨(zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2,
    (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩)

private def z3WCoreFactor (in0 out1 lit2 z1p3 : Bool)
    (f3 : Fin 8 → Bool) (f6 : Fin 4 → Bool) : ℤ :=
  wInt 2 ![in0, f3 0] * wInt 2 ![out1, f3 1] *
  wInt 3 ![lit2, f3 2, f6 0] * wInt 3 ![z1p3, f3 3, f6 2] *
  wInt 3 ![f3 1, f3 4, f3 5] * wInt 3 ![f3 0, f3 6, f3 7] *
  wInt 4 ![f3 3, f3 4, f3 6, f6 1] * wInt 4 ![f3 2, f3 5, f3 7, f6 3]

/-- Flat-literal index of the `k`-th non-first occurrence. -/ @[expose]
def z3OccIdx {Cs : CNF ℕ} (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    Fin (zwFlatLits Cs).length :=
  ⟨(zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2, (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩

lemma z3OccIdx_def {Cs : CNF ℕ} (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    z3OccIdx k = ⟨(zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2,
      (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩ := rfl

/-- Flat-literal index of the occurrence preceding `k`. -/ @[expose]
def z3PrevOccIdx {Cs : CNF ℕ} (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    Fin (zwFlatLits Cs).length :=
  ⟨(zwPrevOccs (zwFlatLits Cs)
      ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)).reverse.getD 0 0,
    (mem_zwPrevOccs.mp (zwPredOcc_spec (List.getElem_mem k.2)).1).1.trans
      (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩

lemma z3PrevOccIdx_def {Cs : CNF ℕ} (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    z3PrevOccIdx k = ⟨(zwPrevOccs (zwFlatLits Cs)
        ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2)).reverse.getD 0 0,
      (mem_zwPrevOccs.mp (zwPredOcc_spec (List.getElem_mem k.2)).1).1.trans
        (mem_zwNonFirstOccs.mp (List.getElem_mem k.2)).1⟩ := rfl

/-- Input-0 wire value at the `k`-th `Z_3` gadget. -/ @[expose]
def z3In0Val (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) : Bool :=
  let lits := zwFlatLits Cs
  let e := (zwNonFirstOccs lits)[k.1]'k.2
  if h2p : e ∈ zwTwoPlusOccs lits then
    f7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e, zwFilterIdx_lt_raw h2p⟩ ⟨1, by omega⟩
  else litVal Cs f1 (z3PrevOccIdx k)

lemma z3In0Val_def (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    z3In0Val Cs f1 f7 k =
      (let lits := zwFlatLits Cs
       let e := (zwNonFirstOccs lits)[k.1]'k.2
       if h2p : e ∈ zwTwoPlusOccs lits then
         f7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e, zwFilterIdx_lt_raw h2p⟩ ⟨1, by omega⟩
       else litVal Cs f1 (z3PrevOccIdx k)) := rfl

/-- Output-1 wire value at the `k`-th `Z_3` gadget. -/ @[expose]
def z3Out1Val (Cs : CNF ℕ)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zMulti : Fin (zwLastMultiOccs (zwFlatLits Cs)).length → Bool)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) : Bool :=
  let lits := zwFlatLits Cs
  let e := (zwNonFirstOccs lits)[k.1]'k.2
  if hlm : e ∈ zwLastMultiOccs lits then
    zMulti ⟨zwFilterIdx (zwLastMultiOccs lits) e, zwFilterIdx_lt_raw hlm⟩
  else
    have he_nf : e ∈ zwNonFirstOccs lits := List.getElem_mem k.2
    have hnext : (zwNextOccs lits e).isEmpty = false := by
      by_contra h
      have hemp : (zwNextOccs lits e).isEmpty = true := by
        cases hc : (zwNextOccs lits e).isEmpty <;> simp_all
      exact hlm (mem_zwLastMultiOccs.mpr
        ⟨(mem_zwNonFirstOccs.mp he_nf).1, (mem_zwNonFirstOccs.mp he_nf).2, hemp⟩)
    let e₁ := (zwNextOccs lits e).getD 0 0
    have he₁_2p : e₁ ∈ zwTwoPlusOccs lits :=
      (zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext).2.2.2.2
        (mem_zwNonFirstOccs.mp he_nf).2
    f7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e₁, zwFilterIdx_lt_raw he₁_2p⟩ ⟨0, by omega⟩

lemma z3Out1Val_def (Cs : CNF ℕ)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zMulti : Fin (zwLastMultiOccs (zwFlatLits Cs)).length → Bool)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    z3Out1Val Cs f7 zMulti k =
      (let lits := zwFlatLits Cs
       let e := (zwNonFirstOccs lits)[k.1]'k.2
       if hlm : e ∈ zwLastMultiOccs lits then
         zMulti ⟨zwFilterIdx (zwLastMultiOccs lits) e, zwFilterIdx_lt_raw hlm⟩
       else
         have he_nf : e ∈ zwNonFirstOccs lits := List.getElem_mem k.2
         have hnext : (zwNextOccs lits e).isEmpty = false := by
           by_contra h
           have hemp : (zwNextOccs lits e).isEmpty = true := by
             cases hc : (zwNextOccs lits e).isEmpty <;> simp_all
           exact hlm (mem_zwLastMultiOccs.mpr
             ⟨(mem_zwNonFirstOccs.mp he_nf).1, (mem_zwNonFirstOccs.mp he_nf).2, hemp⟩)
         let e₁ := (zwNextOccs lits e).getD 0 0
         have he₁_2p : e₁ ∈ zwTwoPlusOccs lits :=
           (zwSuccOcc_spec (mem_zwNonFirstOccs.mp he_nf).1 hnext).2.2.2.2
             (mem_zwNonFirstOccs.mp he_nf).2
         f7 ⟨zwFilterIdx (zwTwoPlusOccs lits) e₁, zwFilterIdx_lt_raw he₁_2p⟩ ⟨0, by omega⟩) :=
  rfl

private def zInSplit_equiv (Cs : CNF ℕ) :
    (Fin (zwFlatLits Cs).length → Bool) ≃
      (Fin (zwOneOccs (zwFlatLits Cs)).length → Bool) ×
      (Fin (zwLastMultiOccs (zwFlatLits Cs)).length → Bool) ×
      (Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Bool) :=
  let n1 := (zwOneOccs (zwFlatLits Cs)).length
  let nm := (zwLastMultiOccs (zwFlatLits Cs)).length
  let nc := (zwNonFirstOccs (zwFlatLits Cs)).length
  have hsum : n1 + nm + nc = (zwFlatLits Cs).length := (zw_nOne_add_nMulti_add_c_eq _).2
  { toFun := fun zIn ↦
      (fun i ↦ zIn ⟨i.1, by dsimp only [n1, nm, nc] at hsum; have := i.2; omega⟩,
       fun m ↦ zIn ⟨n1 + m.1, by dsimp only [n1, nm, nc] at hsum; have := m.2; omega⟩,
       fun k ↦ zIn ⟨n1 + nm + k.1, by dsimp only [n1, nm, nc] at hsum; have := k.2; omega⟩)
    invFun := fun t p ↦
      if h1 : p.1 < n1 then t.1 ⟨p.1, h1⟩
      else if hm : p.1 < n1 + nm then t.2.1 ⟨p.1 - n1, by omega⟩
      else t.2.2 ⟨p.1 - (n1 + nm), by dsimp only [n1, nm, nc] at hsum; have := p.2; omega⟩
    left_inv := fun zIn ↦ funext fun p ↦ by
      dsimp only; split_ifs with h1 hm <;> try rfl
      · exact congrArg zIn (Fin.ext (by dsimp only; omega))
      · exact congrArg zIn (Fin.ext (by dsimp only [n1, nm, nc] at hsum ⊢; omega))
    right_inv := fun ⟨zOne, zMulti, zZ3⟩ ↦ by
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun m ↦ ?_) (funext fun k ↦ ?_))
      · dsimp only [Equiv.symm]; simp only [show i.1 < n1 from i.2, ↓reduceDIte]
      · dsimp only [Equiv.symm]
        simp only [show ¬(n1 + m.1 < n1) by dsimp only [n1]; omega,
          show n1 + m.1 < n1 + nm by dsimp only [n1, nm]; have := m.2; omega, ↓reduceDIte]
        exact congrArg zMulti (Fin.ext (by dsimp only; omega))
      · dsimp only [Equiv.symm]
        simp only [show ¬(n1 + nm + k.1 < n1) by dsimp only [n1, nm]; omega,
          show ¬(n1 + nm + k.1 < n1 + nm) by dsimp only [n1, nm]; omega, ↓reduceDIte]
        exact congrArg zZ3 (Fin.ext (by dsimp only; omega)) }

private lemma zwMidBeta_posOrNeg {Cs : CNF ℕ}
    (f1 f3 f4 f5 f6 f7 zIn) (e : Fin (zwFlatLits Cs).length) :
    zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwPosOrNegEdge Cs e) =
      litVal Cs f1 e := by
  dsimp only [zwMidBeta, litVal]; rw [zwPosOrNegEdge_def]; dsimp only; split_ifs with hpol
  · rfl
  · have he_neg : e.1 ∈ zwNegOccs (zwFlatLits Cs) :=
      mem_zwNegOccs.mpr ⟨e.2, Bool.eq_false_iff.mpr hpol⟩
    have hget : (zwNegOccs (zwFlatLits Cs))[zwFilterIdx (zwNegOccs (zwFlatLits Cs)) e.1]'
        (zwFilterIdx_lt_raw he_neg) = e.1 :=
      (zw_sorted_filter_lt_getElem (zw_pairwise_filter_range _ _) he_neg).2
    dsimp only [zwWireFromMid, zwF2Of]
    exact congrArg (fun x ↦ !(f1 x)) (Fin.ext hget)

private lemma zwMidBeta_z1Port {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zIn) (p : Fin (zwFlatLits Cs).length) :
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwZ1PortEdge Cs hL p) = zIn p :=
  zwZ1PortEdge_wire_eq hL f1 f2 f3 f4 f5 f6 f7 (fun _ _ ↦ false) zIn (fun _ ↦ false) p

private lemma zwMidBeta_z3In0 {Cs : CNF ℕ} (f1 f3 f4 f5 f6 f7 zIn)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwZ3In0Edge Cs k) =
      z3In0Val Cs f1 f7 k := by
  rw [zwZ3In0Edge_def]; dsimp only [z3In0Val]; split_ifs with h2p
  · rfl
  · exact zwMidBeta_posOrNeg f1 f3 f4 f5 f6 f7 zIn (z3PrevOccIdx k)

private lemma zwMidBeta_z3Out1 {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zOne zMulti zZ3)
    (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7
      ((zInSplit_equiv Cs).symm (zOne, zMulti, zZ3)) (zwZ3Out1Edge Cs hL k) =
      z3Out1Val Cs f7 zMulti k := by
  rw [zwZ3Out1Edge_def]; dsimp only [z3Out1Val]; split_ifs with hlm
  · rw [zwMidBeta_z1Port]; dsimp only [zInSplit_equiv]
    have hidx := zwFilterIdx_lt_raw hlm
    have hn1 : ¬((zwOneOccs (zwFlatLits Cs)).length +
        zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
          ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) <
        (zwOneOccs (zwFlatLits Cs)).length) := by omega
    have hnm : (zwOneOccs (zwFlatLits Cs)).length +
        zwFilterIdx (zwLastMultiOccs (zwFlatLits Cs))
          ((zwNonFirstOccs (zwFlatLits Cs))[k.1]'k.2) <
        (zwOneOccs (zwFlatLits Cs)).length +
          (zwLastMultiOccs (zwFlatLits Cs)).length := by omega
    simp only [Equiv.coe_fn_symm_mk, hn1, hnm, ↓reduceDIte]
    exact congrArg zMulti (Fin.ext (by dsimp only; omega))
  · rfl

private lemma zwMidBeta_diagStart_one {Cs : CNF ℕ} (f1 f3 f4 f5 f6 f7 zIn)
    (i : Fin (zwOneOccs (zwFlatLits Cs)).length) :
    let hnum : i.1 < zwNumZ2 (zwFlatLits Cs) := by rw [zwNumZ2_def]; have := i.2; omega
    zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs ⟨i.1, hnum⟩) =
      litVal Cs f1 ⟨(zwOneOccs (zwFlatLits Cs))[i.1]'i.2,
        (mem_zwOneOccs.mp (List.getElem_mem i.2)).1⟩ := by
  intro hnum; rw [zwDiagStartEdge_def]; dsimp only; simp only [i.2, ↓reduceDIte]
  exact zwMidBeta_posOrNeg f1 f3 f4 f5 f6 f7 zIn _

private lemma zwMidBeta_diagEnd_one {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zOne zMulti zZ3)
    (i : Fin (zwOneOccs (zwFlatLits Cs)).length) :
    let hnum : i.1 < zwNumZ2 (zwFlatLits Cs) := by rw [zwNumZ2_def]; have := i.2; omega
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7
      ((zInSplit_equiv Cs).symm (zOne, zMulti, zZ3))
      (zwDiagEndEdge Cs hL ⟨i.1, hnum⟩) = zOne i := by
  intro hnum; rw [zwDiagEndEdge_def]; dsimp only; simp only [i.2, ↓reduceDIte]
  rw [zwMidBeta_z1Port]; dsimp only [zInSplit_equiv]
  simp only [Equiv.coe_fn_symm_mk, show i.1 < (zwOneOccs (zwFlatLits Cs)).length from i.2,
    ↓reduceDIte]

private lemma zwMidBeta_diag_z3_0 {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zIn) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    let n1 := (zwOneOccs (zwFlatLits Cs)).length
    let hnum : n1 + 2 * k.1 < zwNumZ2 (zwFlatLits Cs) := by
      rw [zwNumZ2_def]; have := k.2; omega
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs ⟨n1 + 2 * k.1, hnum⟩) =
      f6 k 0 ∧
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagEndEdge Cs hL ⟨n1 + 2 * k.1, hnum⟩) =
      f6 k 1 := by
  intro n1 hnum
  have h1 : ¬(n1 + 2 * k.1 < n1) := by omega
  have h2 : n1 + 2 * k.1 < n1 + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length := by
    have := k.2; omega
  have hdiv : (n1 + 2 * k.1 - n1) / 2 = k.1 := by omega
  have hmod : (n1 + 2 * k.1 - n1) % 2 = 0 := by omega
  constructor
  · rw [zwDiagStartEdge_def]; dsimp only [n1] at h1 h2 hdiv hmod ⊢
    simp only [h1, h2, hmod, ↓reduceDIte, ↓reduceIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f6 x 0) (Fin.ext (by dsimp only; exact hdiv))
  · rw [zwDiagEndEdge_def]; dsimp only [n1] at h1 h2 hdiv hmod ⊢
    simp only [h1, h2, hmod, ↓reduceDIte, ↓reduceIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f6 x 1) (Fin.ext (by dsimp only; exact hdiv))

private lemma zwMidBeta_diag_z3_1 {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zIn) (k : Fin (zwNonFirstOccs (zwFlatLits Cs)).length) :
    let n1 := (zwOneOccs (zwFlatLits Cs)).length
    let hnum : n1 + 2 * k.1 + 1 < zwNumZ2 (zwFlatLits Cs) := by
      rw [zwNumZ2_def]; have := k.2; omega
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs ⟨n1 + 2 * k.1 + 1, hnum⟩) =
      f6 k 2 ∧
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagEndEdge Cs hL ⟨n1 + 2 * k.1 + 1, hnum⟩) =
      f6 k 3 := by
  intro n1 hnum
  have h1 : ¬(n1 + 2 * k.1 + 1 < n1) := by omega
  have h2 : n1 + 2 * k.1 + 1 < n1 + 2 * (zwNonFirstOccs (zwFlatLits Cs)).length := by
    have := k.2; omega
  have hdiv : (n1 + 2 * k.1 + 1 - n1) / 2 = k.1 := by omega
  have hmod : ¬((n1 + 2 * k.1 + 1 - n1) % 2 = 0) := by omega
  constructor
  · rw [zwDiagStartEdge_def]; dsimp only [n1] at h1 h2 hdiv hmod ⊢
    simp only [h1, h2, hmod, ↓reduceDIte, ↓reduceIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f6 x 2) (Fin.ext (by dsimp only; exact hdiv))
  · rw [zwDiagEndEdge_def]; dsimp only [n1] at h1 h2 hdiv hmod ⊢
    simp only [h1, h2, hmod, ↓reduceDIte, ↓reduceIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f6 x 3) (Fin.ext (by dsimp only; exact hdiv))

private lemma zwMidBeta_diag_tp {Cs : CNF ℕ} (hL : 0 < (zwFlatLits Cs).length)
    (f1 f2 f3 f4 f5 f6 f7 zIn) (g : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length) :
    let n1 := (zwOneOccs (zwFlatLits Cs)).length
    let c := (zwNonFirstOccs (zwFlatLits Cs)).length
    let hnum : n1 + 2 * c + g.1 < zwNumZ2 (zwFlatLits Cs) := by
      rw [zwNumZ2_def]; have := g.2; omega
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs ⟨n1 + 2 * c + g.1, hnum⟩) =
      f7 g 0 ∧
    zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagEndEdge Cs hL ⟨n1 + 2 * c + g.1, hnum⟩) =
      f7 g 1 := by
  intro n1 c hnum
  have h1 : ¬(n1 + 2 * c + g.1 < n1) := by omega
  have h2 : ¬(n1 + 2 * c + g.1 < n1 + 2 * c) := by omega
  constructor
  · rw [zwDiagStartEdge_def]; dsimp only [n1, c] at h1 h2 ⊢
    simp only [h1, h2, ↓reduceDIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f7 x 0) (Fin.ext (by dsimp only; omega))
  · rw [zwDiagEndEdge_def]; dsimp only [n1, c] at h1 h2 ⊢
    simp only [h1, h2, ↓reduceDIte, zwMidBeta, zwWireFromMid]
    exact congrArg (fun x ↦ f7 x 1) (Fin.ext (by dsimp only; omega))

private def zwMidCoreTerm (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f4 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool)
    (f5 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zIn : Fin (zwFlatLits Cs).length → Bool) : ℤ :=
  let lits := zwFlatLits Cs
  let L := lits.length
  let nOne := (zwOneOccs lits).length
  let nMulti := (zwLastMultiOccs lits).length
  have hsum : nOne + nMulti + (zwNonFirstOccs lits).length = (zwFlatLits Cs).length := by
    dsimp only [nOne, nMulti]; exact (zw_nOne_add_nMulti_add_c_eq lits).2
  let β0 := zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn
  clauseProd Cs f1 *
  (∏ k : Fin (zwNonFirstOccs lits).length,
    z3WCoreFactor (β0 (zwZ3In0Edge Cs k)) (β0 (zwZ3Out1Edge Cs hL k))
      (litVal Cs f1 (z3OccIdx k)) (zIn ⟨nOne + nMulti + k.1, by omega⟩) (f3 k) (f6 k)) *
  (∏ d : Fin (zwNumZ2 lits),
    diag12Prod L (β0 (zwDiagStartEdge Cs d)) (β0 (zwDiagEndEdge Cs hL d))
      (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))) *
  (∏ p : Fin L, zwZInt 1 ![zIn p])

private def zwPostDiagTerm (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zIn : Fin (zwFlatLits Cs).length → Bool) : ℤ :=
  let lits := zwFlatLits Cs
  let L := lits.length
  let nOne := (zwOneOccs lits).length
  let nMulti := (zwLastMultiOccs lits).length
  have hsum : nOne + nMulti + (zwNonFirstOccs lits).length = (zwFlatLits Cs).length := by
    dsimp only [nOne, nMulti]; exact (zw_nOne_add_nMulti_add_c_eq lits).2
  let βZ := zwMidBeta Cs f1 (zwF2Of Cs f1) f3
    (fun _ _ _ ↦ false) (fun _ _ ↦ false) f6 f7 zIn
  clauseProd Cs f1 *
  (∏ k : Fin (zwNonFirstOccs lits).length,
    z3WCoreFactor (βZ (zwZ3In0Edge Cs k)) (βZ (zwZ3Out1Edge Cs hL k))
      (litVal Cs f1 (z3OccIdx k)) (zIn ⟨nOne + nMulti + k.1, by omega⟩) (f3 k) (f6 k)) *
  (∏ d : Fin (zwNumZ2 lits),
    zwZInt 2 ![βZ (zwDiagStartEdge Cs d), βZ (zwDiagEndEdge Cs hL d)]) *
  (∏ p : Fin L, zwZInt 1 ![zIn p])

private def zwNegFactor (Cs : CNF ℕ) (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool) : ℤ :=
  ∏ idx : Fin (zwNegOccs (zwFlatLits Cs)).length,
    wInt 2 ![f1 ⟨(zwNegOccs (zwFlatLits Cs))[idx.1]'idx.2,
      (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩, f2 idx]

private def zwMidPreBody (Cs : CNF ℕ) (hL : 0 < (zwFlatLits Cs).length)
    (f1 : Fin (zwFlatLits Cs).length → Bool)
    (f2 : Fin (zwNegOccs (zwFlatLits Cs)).length → Bool)
    (f3 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 8 → Bool)
    (f4 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin ((zwFlatLits Cs).length + 1) → Fin 6 → Bool)
    (f5 : Fin (zwNumZ2 (zwFlatLits Cs)) → Fin (zwFlatLits Cs).length → Bool)
    (f6 : Fin (zwNonFirstOccs (zwFlatLits Cs)).length → Fin 4 → Bool)
    (f7 : Fin (zwTwoPlusOccs (zwFlatLits Cs)).length → Fin 2 → Bool)
    (zIn : Fin (zwFlatLits Cs).length → Bool) : ℤ :=
  let lits := zwFlatLits Cs
  let nOne := (zwOneOccs lits).length
  let nMulti := (zwLastMultiOccs lits).length
  have hsum : nOne + nMulti + (zwNonFirstOccs lits).length = (zwFlatLits Cs).length := by
    dsimp only [nOne, nMulti]; exact (zw_nOne_add_nMulti_add_c_eq lits).2
  let β0 := zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn
  clauseProd Cs f1 *
  (∏ k : Fin (zwNonFirstOccs lits).length,
    z3WCoreFactor (β0 (zwZ3In0Edge Cs k)) (β0 (zwZ3Out1Edge Cs hL k))
      (β0 (zwPosOrNegEdge Cs (z3OccIdx k))) (zIn ⟨nOne + nMulti + k.1, by omega⟩) (f3 k) (f6 k)) *
  (∏ d : Fin (zwNumZ2 lits),
    diag12Prod lits.length (β0 (zwDiagStartEdge Cs d)) (β0 (zwDiagEndEdge Cs hL d))
      (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))) *
  (∏ p : Fin lits.length, zwZInt 1 ![zIn p])

private lemma perfMatch_zwCoreGraph_rew {Cs : CNF ℕ}
    (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    let lits := zwFlatLits Cs
    let L := lits.length
    let c := (zwNonFirstOccs lits).length
    let tp := (zwTwoPlusOccs lits).length
    let hL := zwFlatLits_pos_of_ne_nil hCs hne
    (∑ f1 : Fin L → Bool, ∑ f2 : Fin (zwNegOccs lits).length → Bool,
      ∑ f3 : Fin c → Fin 8 → Bool,
      ∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
      ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
      ∑ f6 : Fin c → Fin 4 → Bool, ∑ f7 : Fin tp → Fin 2 → Bool,
      ∑ f8 : Fin (L - 1) → Fin 4 → Bool, ∑ f9 : Fin (L - 1) → Fin 2 → Bool, ∑ zFinal : Bool,
        (∏ u : Fin (zwVpre Cs),
          zwVFactor Cs (zwPreWireFn Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal) u.1) *
          zwZInt 1 ![zFinal]) =
    (∑ f1 : Fin L → Bool, ∑ f2 : Fin (zwNegOccs lits).length → Bool,
      ∑ f3 : Fin c → Fin 8 → Bool,
      ∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
      ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
      ∑ f6 : Fin c → Fin 4 → Bool, ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
        zwNegFactor Cs f1 f2 * zwMidPreBody Cs hL f1 f2 f3 f4 f5 f6 f7 zIn) := by
  intro lits L c tp hL
  have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
  let nOne := (zwOneOccs lits).length
  let nMulti := (zwLastMultiOccs lits).length
  have hn : ∀ k : Fin c, nOne + nMulti + k.1 < (zwFlatLits Cs).length := fun k ↦ by
    dsimp only [nOne, nMulti, c, lits] at hsum ⊢; omega
  have hp : ∀ p : Fin L, p.1 < (zwFlatLits Cs).length - 1 + 1 := fun p ↦ by
    dsimp only [L, lits] at hL ⊢; omega
  refine Finset.sum_congr rfl fun f1 _ ↦ Finset.sum_congr rfl fun f2 _ ↦ ?_
  refine Finset.sum_congr rfl fun f3 _ ↦ Finset.sum_congr rfl fun f4 _ ↦ ?_
  refine Finset.sum_congr rfl fun f5 _ ↦ Finset.sum_congr rfl fun f6 _ ↦ ?_
  refine Finset.sum_congr rfl fun f7 _ ↦ ?_
  have hsw : ∀ f9 zFinal f8,
      (∏ u : Fin (zwVpre Cs),
        zwVFactor Cs (zwPreWireFn Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal) u.1) =
      (let β := zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
       clauseProd Cs f1 * zwNegFactor Cs f1 f2 *
       (∏ k : Fin c,
         z3WCoreFactor (β (zwZ3In0Edge Cs k)) (β (zwZ3Out1Edge Cs hL k))
           (β (zwPosOrNegEdge Cs (z3OccIdx k)))
           (β (zwZ1PortEdge Cs hL ⟨nOne + nMulti + k.1, hn k⟩))
           (f3 k) (f6 k)) *
       (∏ d : Fin (zwNumZ2 lits),
         diag12Prod L (β (zwDiagStartEdge Cs d)) (β (zwDiagEndEdge Cs hL d))
           (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))) *
       (∏ j : Fin (L - 1),
         z1MergeStep (f9 j 0) (f9 j 1) (β (zwMergeOutEdge Cs j)) (f8 j))) := by
    intro f9 zFinal f8
    have hcongr : zwPreWireFn Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal =
        zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal :=
      funext (zwWireFromMid_eq_preWire Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal)
    rw [hcongr, prod_zwVpre]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun u _ ↦ zwVFactor_clause hCs hne _ u)
      (Finset.prod_congr rfl fun idx _ ↦ zwVFactor_neg hCs hne _ idx))
      (Finset.prod_congr rfl fun k _ ↦ zwVFactor_z3 hCs hne _ k))
      (Finset.prod_congr rfl fun d _ ↦
        zwVFactor_diag hCs hne f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal d))
      (Finset.prod_congr rfl fun j _ ↦
        zwVFactor_merge hCs hne f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal j)
  simp_rw [hsw]
  have hcomm : ∀ F : (Fin (L - 1) → Fin 4 → Bool) → (Fin (L - 1) → Fin 2 → Bool) → Bool → ℤ,
      (∑ f8, ∑ f9, ∑ zFinal, F f8 f9 zFinal) = ∑ f9, ∑ zFinal, ∑ f8, F f8 f9 zFinal :=
    fun F ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]
  let G : (Fin L → Bool) → ℤ := fun zIn ↦
    let β0 := zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn
    zwNegFactor Cs f1 f2 *
    (clauseProd Cs f1 *
     (∏ k : Fin c,
       z3WCoreFactor (β0 (zwZ3In0Edge Cs k)) (β0 (zwZ3Out1Edge Cs hL k))
         (β0 (zwPosOrNegEdge Cs (z3OccIdx k))) (zIn ⟨nOne + nMulti + k.1, hn k⟩)
         (f3 k) (f6 k)) *
     (∏ d : Fin (zwNumZ2 lits),
       diag12Prod L (β0 (zwDiagStartEdge Cs d)) (β0 (zwDiagEndEdge Cs hL d))
         (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))))
  have hG_match : ∀ f9 zFinal f8,
      (let β := zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
       clauseProd Cs f1 * zwNegFactor Cs f1 f2 *
       (∏ k : Fin c,
         z3WCoreFactor (β (zwZ3In0Edge Cs k)) (β (zwZ3Out1Edge Cs hL k))
           (β (zwPosOrNegEdge Cs (z3OccIdx k)))
           (β (zwZ1PortEdge Cs hL ⟨nOne + nMulti + k.1, hn k⟩))
           (f3 k) (f6 k)) *
       (∏ d : Fin (zwNumZ2 lits),
         diag12Prod L (β (zwDiagStartEdge Cs d)) (β (zwDiagEndEdge Cs hL d))
           (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))) *
       (∏ j : Fin (L - 1),
         z1MergeStep (f9 j 0) (f9 j 1) (β (zwMergeOutEdge Cs j)) (f8 j)) *
       zwZInt 1 ![zFinal]) =
      G (fun p ↦ (mergeWireEquiv (L - 1) (f9, zFinal)).1 ⟨p.1, hp p⟩) *
      (∏ j : Fin (L - 1),
        z1MergeStep (f9 j 0) (f9 j 1)
          (if hj : j.1 + 1 < L - 1 then f9 ⟨j.1 + 1, hj⟩ 0 else zFinal) (f8 j)) *
      zwZInt 1 ![zFinal] := by
    intro f9 zFinal f8
    let zIn0 := (mergeWireEquiv (L - 1) (f9, zFinal)).1
    let zIn : Fin L → Bool := fun p ↦ zIn0 ⟨p.1, hp p⟩
    let zOut := (mergeWireEquiv (L - 1) (f9, zFinal)).2
    have hpad : zwPadZIn L zIn = zIn0 := zwPadZIn_restrict L hL zIn0
    have hpair : (f9, zFinal) = (mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut) := by
      rw [hpad]; exact ((mergeWireEquiv (L - 1)).left_inv (f9, zFinal)).symm
    have hf9_eq : f9 = ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).1 :=
      congrArg Prod.fst hpair
    have hzf_eq : zFinal = ((mergeWireEquiv (L - 1)).symm (zwPadZIn L zIn, zOut)).2 :=
      congrArg Prod.snd hpair
    have hz1_fn : ∀ g1 (p : Fin L),
        zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 g1 f9 zFinal (zwZ1PortEdge Cs hL p) =
          zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwZ1PortEdge Cs hL p) := fun g1 p ↦ by
      rw [zwMidBeta_z1Port, hf9_eq, hzf_eq]
      exact zwZ1PortEdge_wire_eq hL f1 f2 f3 f4 f5 f6 f7 g1 zIn zOut p
    have hbody :
        (let β := zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
         let β0 := zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn
         (∏ k : Fin c,
           z3WCoreFactor (β (zwZ3In0Edge Cs k)) (β (zwZ3Out1Edge Cs hL k))
             (β (zwPosOrNegEdge Cs (z3OccIdx k)))
             (β (zwZ1PortEdge Cs hL ⟨nOne + nMulti + k.1, hn k⟩)) (f3 k) (f6 k)) *
         (∏ d : Fin (zwNumZ2 lits),
           diag12Prod L (β (zwDiagStartEdge Cs d)) (β (zwDiagEndEdge Cs hL d))
             (f5 d) (fun s ↦ diag4RotEquiv (f4 d s)))) =
        (let β0 := zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn
         (∏ k : Fin c,
           z3WCoreFactor (β0 (zwZ3In0Edge Cs k)) (β0 (zwZ3Out1Edge Cs hL k))
             (β0 (zwPosOrNegEdge Cs (z3OccIdx k))) (zIn ⟨nOne + nMulti + k.1, hn k⟩)
             (f3 k) (f6 k)) *
         (∏ d : Fin (zwNumZ2 lits),
           diag12Prod L (β0 (zwDiagStartEdge Cs d)) (β0 (zwDiagEndEdge Cs hL d))
             (f5 d) (fun s ↦ diag4RotEquiv (f4 d s)))) := by
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hin0 : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal (zwZ3In0Edge Cs k) =
            zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwZ3In0Edge Cs k) := by
          rw [zwZ3In0Edge_def]; dsimp only [zwMidBeta]; split_ifs <;>
            [rfl; exact by rw [zwPosOrNegEdge_def]; dsimp only; split_ifs <;> rfl]
        have hout1 : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
              (zwZ3Out1Edge Cs hL k) =
            zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwZ3Out1Edge Cs hL k) := by
          rw [zwZ3Out1Edge_def]; dsimp only; split_ifs
          · exact hz1_fn f8 _
          · rfl
        have hpn : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
              (zwPosOrNegEdge Cs (z3OccIdx k)) =
            zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwPosOrNegEdge Cs (z3OccIdx k)) := by
          rw [zwPosOrNegEdge_def]; dsimp only [zwMidBeta]; split_ifs <;> rfl
        have hz3p : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
              (zwZ1PortEdge Cs hL ⟨nOne + nMulti + k.1, hn k⟩) =
            zIn ⟨nOne + nMulti + k.1, hn k⟩ := by
          rw [hf9_eq, hzf_eq]
          exact zwZ1PortEdge_eq_zIn_of_lt hL f1 f2 f3 f4 f5 f6 f7 f8 zIn zOut _
        rw [hin0, hout1, hpn, hz3p]
      · refine Finset.prod_congr rfl fun d _ ↦ ?_
        have hds : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal (zwDiagStartEdge Cs d) =
            zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs d) := by
          rw [zwDiagStartEdge_def]; dsimp only [zwMidBeta, zwWireFromMid]
          split_ifs <;> first | (rw [zwPosOrNegEdge_def]; dsimp only; split_ifs <;> rfl) | rfl
        have hde : zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal
              (zwDiagEndEdge Cs hL d) =
            zwMidBeta Cs f1 f2 f3 f4 f5 f6 f7 zIn (zwDiagEndEdge Cs hL d) := by
          rw [zwDiagEndEdge_def]; dsimp only [zwMidBeta, zwWireFromMid]
          split_ifs <;> first | exact hz1_fn f8 _ | rfl
        rw [hds, hde]
    have hm : (∏ j : Fin (L - 1), z1MergeStep (f9 j 0) (f9 j 1)
        (zwWireFromMid Cs f1 f2 f3 f4 f5 f6 f7 f8 f9 zFinal (zwMergeOutEdge Cs j)) (f8 j)) =
        ∏ j : Fin (L - 1), z1MergeStep (f9 j 0) (f9 j 1)
          (if hj : j.1 + 1 < L - 1 then f9 ⟨j.1 + 1, hj⟩ 0 else zFinal) (f8 j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [zwMergeOutEdge_def]; split_ifs <;> rfl
    dsimp only [G, zIn, zIn0] at hbody ⊢
    rw [hm, mul_assoc (clauseProd Cs f1 * zwNegFactor Cs f1 f2), hbody,
      mul_comm (clauseProd Cs f1) (zwNegFactor Cs f1 f2), mul_assoc (zwNegFactor Cs f1 f2),
      ← mul_assoc (clauseProd Cs f1)]
  simp_rw [hG_match]
  refine (zw_merge_chain_eq hL G).trans (Finset.sum_congr rfl fun zIn _ ↦ ?_)
  dsimp only [G, zwMidPreBody, nOne, nMulti, L, lits]; simp only [mul_assoc]; rfl

theorem perfMatch_zwCoreGraph_mod_after_z3 {Cs : CNF ℕ}
    (hCs : Cs ≠ []) (hne : ∀ cl ∈ Cs, cl ≠ []) :
    let lits := zwFlatLits Cs
    let L := lits.length
    let M : ℤ := (2 : ℤ) ^ (L + 1) + 1
    let sign : ℤ := if zwVpre Cs % 2 == 0 then 1 else -1
    (PerfMatch (zwCoreGraph Cs) : ℤ) ≡
      sign * (2 : ℤ) ^ (zwNonFirstOccs lits).length *
        ∑ f1 : Fin L → Bool, clauseProd Cs f1 *
          ∑ f7 : Fin (zwTwoPlusOccs lits).length → Fin 2 → Bool,
          ∑ zMulti : Fin (zwLastMultiOccs lits).length → Bool,
            (∏ k : Fin (zwNonFirstOccs lits).length,
              zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k),
                z3Out1Val Cs f7 zMulti k]) *
            (∏ g : Fin (zwTwoPlusOccs lits).length, zwZInt 2 ![f7 g 0, f7 g 1]) *
            (∏ m : Fin (zwLastMultiOccs lits).length, zwZInt 1 ![zMulti m]) [ZMOD M] := by
  intro lits L M sign
  have hL := zwFlatLits_pos_of_ne_nil hCs hne
  have hsum := (zw_nOne_add_nMulti_add_c_eq lits).2
  let nOne := (zwOneOccs lits).length
  let nMulti := (zwLastMultiOccs lits).length
  let c := (zwNonFirstOccs lits).length
  let tp := (zwTwoPlusOccs lits).length
  have hn : ∀ k : Fin c, nOne + nMulti + k.1 < (zwFlatLits Cs).length := fun k ↦ by
    dsimp only [nOne, nMulti, c, lits] at hsum ⊢; omega
  rw [perfMatch_zwCoreGraph_eq_sum_vFactor hCs hne, sum_zwVtot_eq_zFinal hCs hne]
  change sign * _ ≡ _ [ZMOD M]
  rw [← Fintype.sum_equiv (zwPreWireEquiv Cs).symm _ _ (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type]
  erw [perfMatch_zwCoreGraph_rew hCs hne]
  -- Eliminate f2
  have hf2_elim : ∀ f1 : Fin L → Bool,
      (∑ f2 : Fin (zwNegOccs lits).length → Bool,
        ∑ f3 : Fin c → Fin 8 → Bool,
        ∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
        ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
        ∑ f6 : Fin c → Fin 4 → Bool, ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
          zwNegFactor Cs f1 f2 * zwMidPreBody Cs hL f1 f2 f3 f4 f5 f6 f7 zIn) =
      (∑ f3 : Fin c → Fin 8 → Bool,
        ∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
        ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
        ∑ f6 : Fin c → Fin 4 → Bool, ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
          zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn) := by
    intro f1
    rw [Finset.sum_eq_single (zwF2Of Cs f1)]
    · have h1 : zwNegFactor Cs f1 (zwF2Of Cs f1) = 1 :=
        Finset.prod_eq_one fun idx _ ↦ by dsimp only [zwF2Of]; cases f1 _ <;> decide
      refine Finset.sum_congr rfl fun f3 _ ↦ Finset.sum_congr rfl fun f4 _ ↦
        Finset.sum_congr rfl fun f5 _ ↦ Finset.sum_congr rfl fun f6 _ ↦
        Finset.sum_congr rfl fun f7 _ ↦ Finset.sum_congr rfl fun zIn _ ↦ ?_
      have hpn : ∀ k : Fin c,
          zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn
            (zwPosOrNegEdge Cs (z3OccIdx k)) = litVal Cs f1 (z3OccIdx k) := fun k ↦
        zwMidBeta_posOrNeg f1 f3 f4 f5 f6 f7 zIn (z3OccIdx k)
      dsimp only [zwMidPreBody, zwMidCoreTerm]; simp_rw [hpn, h1, one_mul]
    · intro f2 _ hne_f2
      have hex : ∃ idx : Fin (zwNegOccs lits).length, f2 idx ≠ zwF2Of Cs f1 idx := by
        by_contra hall; push Not at hall; exact hne_f2 (funext hall)
      obtain ⟨idx, hidx⟩ := hex
      have hzero : wInt 2 ![f1 ⟨(zwNegOccs lits)[idx.1]'idx.2,
          (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩, f2 idx] = 0 := by
        have hne_val : f2 idx ≠ !(f1 ⟨(zwNegOccs lits)[idx.1]'idx.2,
            (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩) := hidx
        cases hb : f1 ⟨(zwNegOccs lits)[idx.1]'idx.2,
            (mem_zwNegOccs.mp (List.getElem_mem idx.2)).1⟩ <;>
          cases hb2 : f2 idx
        · decide
        · exact absurd (by simp [hb, hb2]) hne_val
        · exact absurd (by simp [hb, hb2]) hne_val
        · decide
      have hprod0 : zwNegFactor Cs f1 f2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx) hzero
      simp only [hprod0, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ (zwF2Of Cs f1)) h
  erw [Finset.sum_congr rfl fun f1 _ ↦ hf2_elim f1]
  -- Move (f4, f5) inside (f3, f6, f7, zIn) and reduce diag12Prod mod M
  have hdiag_mod : ∀ f1 f3 f6 f7 zIn,
      (∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
       ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
        zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn) ≡
      zwPostDiagTerm Cs hL f1 f3 f6 f7 zIn [ZMOD M] := by
    intro f1 f3 f6 f7 zIn
    let βZ := zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false) f6 f7 zIn
    have hz3_ind : ∀ f4 f5 (k : Fin c),
        zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwZ3In0Edge Cs k) =
          βZ (zwZ3In0Edge Cs k) ∧
        zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwZ3Out1Edge Cs hL k) =
          βZ (zwZ3Out1Edge Cs hL k) := fun f4 f5 k ↦ by
      dsimp only [βZ]; rw [zwMidBeta_z3In0, zwMidBeta_z3In0]
      refine ⟨rfl, ?_⟩
      rw [zwZ3Out1Edge_def]; dsimp only
      split_ifs <;> first | (rw [zwMidBeta_z1Port, zwMidBeta_z1Port]) | rfl
    have hdiag_ind : ∀ f4 f5 (d : Fin (zwNumZ2 lits)),
        zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwDiagStartEdge Cs d) =
          βZ (zwDiagStartEdge Cs d) ∧
        zwMidBeta Cs f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn (zwDiagEndEdge Cs hL d) =
          βZ (zwDiagEndEdge Cs hL d) := fun f4 f5 d ↦ ⟨
      by dsimp only [βZ]; rw [zwDiagStartEdge_def]; dsimp only; split_ifs <;>
        first | (rw [zwMidBeta_posOrNeg, zwMidBeta_posOrNeg]) | rfl,
      by dsimp only [βZ]; rw [zwDiagEndEdge_def]; dsimp only; split_ifs <;>
        first | (rw [zwMidBeta_z1Port, zwMidBeta_z1Port]) | rfl⟩
    have hsplit :
        (∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
         ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
          zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn) =
        clauseProd Cs f1 *
        (∏ k : Fin c,
          z3WCoreFactor (βZ (zwZ3In0Edge Cs k)) (βZ (zwZ3Out1Edge Cs hL k))
            (litVal Cs f1 (z3OccIdx k)) (zIn ⟨nOne + nMulti + k.1, hn k⟩) (f3 k) (f6 k)) *
        (∏ d : Fin (zwNumZ2 lits),
          ∑ lk : Fin L → Bool, ∑ w : Fin (L + 1) → Fin 6 → Bool,
            diag12Prod L (βZ (zwDiagStartEdge Cs d)) (βZ (zwDiagEndEdge Cs hL d)) lk w) *
        (∏ p : Fin L, zwZInt 1 ![zIn p]) := by
      have hrewrite : ∀ f4 f5,
          zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn =
          clauseProd Cs f1 *
          (∏ k : Fin c, z3WCoreFactor (βZ (zwZ3In0Edge Cs k)) (βZ (zwZ3Out1Edge Cs hL k))
            (litVal Cs f1 (z3OccIdx k)) (zIn ⟨nOne + nMulti + k.1, hn k⟩) (f3 k) (f6 k)) *
          (∏ d : Fin (zwNumZ2 lits), diag12Prod L (βZ (zwDiagStartEdge Cs d))
            (βZ (zwDiagEndEdge Cs hL d)) (f5 d) (fun s ↦ diag4RotEquiv (f4 d s))) *
          (∏ p : Fin L, zwZInt 1 ![zIn p]) := fun f4 f5 ↦ by
        dsimp only [zwMidCoreTerm]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_) rfl
        · exact Finset.prod_congr rfl fun k _ ↦ by
            rw [(hz3_ind f4 f5 k).1, (hz3_ind f4 f5 k).2]
        · exact Finset.prod_congr rfl fun d _ ↦ by
            rw [(hdiag_ind f4 f5 d).1, (hdiag_ind f4 f5 d).2]
      simp_rw [hrewrite, ← Finset.sum_mul, ← Finset.mul_sum]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
      let ePair : ((Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool) ×
          (Fin (zwNumZ2 lits) → Fin L → Bool)) ≃
          (Fin (zwNumZ2 lits) → (Fin L → Bool) × (Fin (L + 1) → Fin 6 → Bool)) :=
        { toFun := fun ⟨f4, f5⟩ d ↦ (f5 d, fun s ↦ diag4RotEquiv (f4 d s))
          invFun := fun p ↦ (fun d s ↦ diag4RotEquiv.symm ((p d).2 s), fun d ↦ (p d).1)
          left_inv := fun ⟨f4, f5⟩ ↦ Prod.ext
            (funext fun d ↦ funext fun s ↦ diag4RotEquiv.symm_apply_apply (f4 d s)) rfl
          right_inv := fun p ↦ funext fun d ↦ Prod.ext rfl
            (funext fun s ↦ diag4RotEquiv.apply_symm_apply ((p d).2 s)) }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv ePair
        (fun x ↦ ∏ d : Fin (zwNumZ2 lits),
          diag12Prod L (βZ (zwDiagStartEdge Cs d)) (βZ (zwDiagEndEdge Cs hL d))
            (x.2 d) (fun s ↦ diag4RotEquiv (x.1 d s)))
        (fun p ↦ ∏ d : Fin (zwNumZ2 lits),
          diag12Prod L (βZ (zwDiagStartEdge Cs d)) (βZ (zwDiagEndEdge Cs hL d))
            (p d).1 (p d).2) (fun _ ↦ rfl)).trans ?_
      rw [← Fintype.prod_sum (fun d (q : (Fin L → Bool) × (Fin (L + 1) → Fin 6 → Bool)) ↦
        diag12Prod L (βZ (zwDiagStartEdge Cs d)) (βZ (zwDiagEndEdge Cs hL d)) q.1 q.2)]
      exact Finset.prod_congr rfl fun d _ ↦ Fintype.sum_prod_type _
    rw [hsplit]
    exact ((Int.ModEq.refl _).mul (modEq_finset_prod Finset.univ _ _ fun d _ ↦
      sum_diag12Prod_modEq L _ _)).mul (Int.ModEq.refl _)
  have hcomm2 : ∀ G : (Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool) →
      (Fin (zwNumZ2 lits) → Fin L → Bool) → (Fin c → Fin 4 → Bool) →
      (Fin tp → Fin 2 → Bool) → (Fin L → Bool) → ℤ,
      (∑ f4, ∑ f5, ∑ f6, ∑ f7, ∑ zIn, G f4 f5 f6 f7 zIn) =
      ∑ f6, ∑ f7, ∑ zIn, ∑ f4, ∑ f5, G f4 f5 f6 f7 zIn := fun G ↦ by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv
      { toFun := fun t ↦ (t.2.2.1, t.2.2.2.1, t.2.2.2.2, t.1, t.2.1)
        invFun := fun t ↦ (t.2.2.2.1, t.2.2.2.2, t.1, t.2.1, t.2.2.1)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
  erw [Finset.sum_congr rfl fun f1 _ ↦ Finset.sum_congr rfl fun f3 _ ↦
    hcomm2 (fun f4 f5 f6 f7 zIn ↦ zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn)]
  conv_rhs => rw [mul_assoc sign, Finset.mul_sum]
  refine (Int.ModEq.refl sign).mul (modEq_finset_sum Finset.univ _ _ fun f1 _ ↦ ?_)
  have hmod_f1 :
      (∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
       ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
       ∑ f4 : Fin (zwNumZ2 lits) → Fin (L + 1) → Fin 6 → Bool,
       ∑ f5 : Fin (zwNumZ2 lits) → Fin L → Bool,
        zwMidCoreTerm Cs hL f1 (zwF2Of Cs f1) f3 f4 f5 f6 f7 zIn) ≡
      (∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
       ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
        zwPostDiagTerm Cs hL f1 f3 f6 f7 zIn) [ZMOD M] :=
    modEq_finset_sum Finset.univ _ _ fun _ _ ↦ modEq_finset_sum Finset.univ _ _ fun _ _ ↦
      modEq_finset_sum Finset.univ _ _ fun _ _ ↦ modEq_finset_sum Finset.univ _ _ fun _ _ ↦
      hdiag_mod f1 _ _ _ _
  suffices hpost :
      (∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
       ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zIn : Fin L → Bool,
        zwPostDiagTerm Cs hL f1 f3 f6 f7 zIn) =
      (2 : ℤ) ^ c * (clauseProd Cs f1 *
        ∑ f7 : Fin tp → Fin 2 → Bool, ∑ zMulti : Fin nMulti → Bool,
          (∏ k : Fin c, zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k),
            z3Out1Val Cs f7 zMulti k]) *
          (∏ g : Fin tp, zwZInt 2 ![f7 g 0, f7 g 1]) *
          (∏ m : Fin nMulti, zwZInt 1 ![zMulti m])) by
    rwa [← hpost]
  have hmove : ∀ T : (Fin c → Fin 8 → Bool) → (Fin c → Fin 4 → Bool) →
      (Fin tp → Fin 2 → Bool) → (Fin L → Bool) → ℤ,
      (∑ f3, ∑ f6, ∑ f7, ∑ zIn, T f3 f6 f7 zIn) =
      ∑ f7, ∑ zIn, ∑ f3, ∑ f6, T f3 f6 f7 zIn := fun T ↦ by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1),
      fun t ↦ (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)
  rw [hmove (fun f3 f6 f7 zIn ↦ zwPostDiagTerm Cs hL f1 f3 f6 f7 zIn)]
  have hsplit_z : ∀ f7 : Fin tp → Fin 2 → Bool,
      (∑ zIn : Fin L → Bool, ∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
        zwPostDiagTerm Cs hL f1 f3 f6 f7 zIn) =
      (2 : ℤ) ^ c * clauseProd Cs f1 *
        ∑ zMulti : Fin nMulti → Bool,
          (∏ k : Fin c, zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k),
            z3Out1Val Cs f7 zMulti k]) *
          (∏ g : Fin tp, zwZInt 2 ![f7 g 0, f7 g 1]) *
          (∏ m : Fin nMulti, zwZInt 1 ![zMulti m]) := by
    intro f7
    rw [← Fintype.sum_equiv (zInSplit_equiv Cs).symm _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    have hperm_z :
        (∑ zOne : Fin nOne → Bool, ∑ zMulti : Fin nMulti → Bool, ∑ zZ3 : Fin c → Bool,
         ∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
          zwPostDiagTerm Cs hL f1 f3 f6 f7 ((zInSplit_equiv Cs).symm (zOne, zMulti, zZ3))) =
        (∑ zMulti : Fin nMulti → Bool, clauseProd Cs f1 *
          (∑ zOne : Fin nOne → Bool, ∏ i : Fin nOne,
            zwZInt 2 ![litVal Cs f1 ⟨(zwOneOccs lits)[i.1]'i.2,
              (mem_zwOneOccs.mp (List.getElem_mem i.2)).1⟩, zOne i] * zwZInt 1 ![zOne i]) *
          (∑ zZ3 : Fin c → Bool, ∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
            ∏ k : Fin c,
              z3WCoreFactor (z3In0Val Cs f1 f7 k) (z3Out1Val Cs f7 zMulti k)
                (litVal Cs f1 (z3OccIdx k)) (zZ3 k) (f3 k) (f6 k) *
              zwZInt 2 ![f6 k 0, f6 k 1] * zwZInt 2 ![f6 k 2, f6 k 3] * zwZInt 1 ![zZ3 k]) *
          (∏ g : Fin tp, zwZInt 2 ![f7 g 0, f7 g 1]) *
          (∏ m : Fin nMulti, zwZInt 1 ![zMulti m])) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun zMulti _ ↦ ?_
      conv_rhs => simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun zZ3 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f3 _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f6 _ ↦ ?_
      refine Finset.sum_congr rfl fun zOne _ ↦ ?_
      dsimp only [zwPostDiagTerm]
      let zIn := (zInSplit_equiv Cs).symm (zOne, zMulti, zZ3)
      have hz_split : (∏ p : Fin L, zwZInt 1 ![zIn p]) =
          (∏ i : Fin nOne, zwZInt 1 ![zOne i]) * (∏ m : Fin nMulti, zwZInt 1 ![zMulti m]) *
          (∏ k : Fin c, zwZInt 1 ![zZ3 k]) := by
        let eL : Fin (nOne + nMulti + c) ≃ Fin L := finCongr hsum
        refine (Fintype.prod_equiv eL (fun q ↦ zwZInt 1 ![zIn (eL q)])
          (fun p ↦ zwZInt 1 ![zIn p]) (fun _ ↦ rfl)).symm.trans ?_
        rw [Fin.prod_univ_add, Fin.prod_univ_add]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · exact Finset.prod_congr rfl fun i _ ↦ by
            have hi := i.2; dsimp only [zIn, zInSplit_equiv, eL, nOne, nMulti, lits] at hi ⊢
            simp only [Equiv.coe_fn_symm_mk, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
            split_ifs; rfl
        · exact Finset.prod_congr rfl fun m _ ↦ by
            have hm := m.2; dsimp only [zIn, zInSplit_equiv, eL, nOne, nMulti, lits] at hm ⊢
            simp only [Equiv.coe_fn_symm_mk, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
              Fin.val_natAdd]
            split_ifs <;> first
              | exact congrArg (fun x ↦ zwZInt 1 ![zMulti x]) (Fin.ext (by dsimp only; omega))
              | omega
        · exact Finset.prod_congr rfl fun k _ ↦ by
            have hk := k.2; dsimp only [zIn, zInSplit_equiv, eL, nOne, nMulti, c, lits] at hk ⊢
            simp only [Equiv.coe_fn_symm_mk, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
            split_ifs <;> first
              | exact congrArg (fun x ↦ zwZInt 1 ![zZ3 x]) (Fin.ext (by dsimp only; omega))
              | omega
      have hd_split :
          (∏ d : Fin (zwNumZ2 lits),
            zwZInt 2 ![zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
                f6 f7 zIn (zwDiagStartEdge Cs d),
              zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
                f6 f7 zIn (zwDiagEndEdge Cs hL d)]) =
          (∏ i : Fin nOne, zwZInt 2 ![litVal Cs f1 ⟨(zwOneOccs lits)[i.1]'i.2,
            (mem_zwOneOccs.mp (List.getElem_mem i.2)).1⟩, zOne i]) *
          (∏ k : Fin c, zwZInt 2 ![f6 k 0, f6 k 1] * zwZInt 2 ![f6 k 2, f6 k 3]) *
          (∏ g : Fin tp, zwZInt 2 ![f7 g 0, f7 g 1]) := by
        let F0 : Fin (zwNumZ2 (zwFlatLits Cs)) → ℤ := fun d ↦
          zwZInt 2 ![zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
              f6 f7 zIn (zwDiagStartEdge Cs d),
            zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
              f6 f7 zIn (zwDiagEndEdge Cs hL d)]
        have hF := zw_z2_diag_split (fun (d : Fin ((zwOneOccs (zwFlatLits Cs)).length +
            2 * (zwNonFirstOccs (zwFlatLits Cs)).length +
            (zwTwoPlusOccs (zwFlatLits Cs)).length)) ↦
          F0 ⟨d.1, by rw [zwNumZ2_def]; exact d.2⟩)
        rw [show (∏ d : Fin (zwNumZ2 lits), F0 d) = _ from hF]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · exact Finset.prod_congr rfl fun i _ ↦ by
            dsimp only [F0, zIn]; rw [zwMidBeta_diagStart_one, zwMidBeta_diagEnd_one]
        · exact Finset.prod_congr rfl fun k _ ↦ by
            dsimp only [F0]
            have h0 := zwMidBeta_diag_z3_0 hL f1 (zwF2Of Cs f1) f3
              (fun _ _ _ ↦ false) (fun _ _ ↦ false) f6 f7 zIn k
            have h1 := zwMidBeta_diag_z3_1 hL f1 (zwF2Of Cs f1) f3
              (fun _ _ _ ↦ false) (fun _ _ ↦ false) f6 f7 zIn k
            rw [h0.1, h0.2, h1.1, h1.2]
        · exact Finset.prod_congr rfl fun g _ ↦ by
            dsimp only [F0]; have hg := zwMidBeta_diag_tp hL f1 (zwF2Of Cs f1) f3
              (fun _ _ _ ↦ false) (fun _ _ ↦ false) f6 f7 zIn g; rw [hg.1, hg.2]
      have hz3_eq :
          (∏ k : Fin c,
            z3WCoreFactor
              (zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
                f6 f7 zIn (zwZ3In0Edge Cs k))
              (zwMidBeta Cs f1 (zwF2Of Cs f1) f3 (fun _ _ _ ↦ false) (fun _ _ ↦ false)
                f6 f7 zIn (zwZ3Out1Edge Cs hL k))
              (litVal Cs f1 (z3OccIdx k)) (zIn ⟨nOne + nMulti + k.1, hn k⟩) (f3 k) (f6 k)) =
          ∏ k : Fin c, z3WCoreFactor (z3In0Val Cs f1 f7 k) (z3Out1Val Cs f7 zMulti k)
            (litVal Cs f1 (z3OccIdx k)) (zZ3 k) (f3 k) (f6 k) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hzz : zIn ⟨nOne + nMulti + k.1, hn k⟩ = zZ3 k := by
          have hk := k.2; dsimp only [zIn, zInSplit_equiv, nOne, nMulti, c, lits] at hk ⊢
          simp only [Equiv.coe_fn_symm_mk]
          split_ifs <;> first | exact congrArg zZ3 (Fin.ext (by dsimp only; omega)) | omega
        rw [zwMidBeta_z3In0, zwMidBeta_z3Out1, hzz]
      rw [hz_split, hd_split, hz3_eq]; simp only [Finset.prod_mul_distrib]; ac_rfl
    rw [hperm_z]
    have hzOne_1 : (∑ zOne : Fin nOne → Bool, ∏ i : Fin nOne,
        zwZInt 2 ![litVal Cs f1 ⟨(zwOneOccs lits)[i.1]'i.2,
          (mem_zwOneOccs.mp (List.getElem_mem i.2)).1⟩, zOne i] * zwZInt 1 ![zOne i]) = 1 := by
      rw [← Fintype.prod_sum (fun (i : Fin nOne) (z : Bool) ↦
        zwZInt 2 ![litVal Cs f1 ⟨(zwOneOccs lits)[i.1]'i.2,
          (mem_zwOneOccs.mp (List.getElem_mem i.2)).1⟩, z] * zwZInt 1 ![z])]
      exact Finset.prod_eq_one fun i _ ↦ zw_z1_dot_eq_one _
    have hzZ3_eq : ∀ zMulti : Fin nMulti → Bool,
        (∑ zZ3 : Fin c → Bool, ∑ f3 : Fin c → Fin 8 → Bool, ∑ f6 : Fin c → Fin 4 → Bool,
          ∏ k : Fin c,
            z3WCoreFactor (z3In0Val Cs f1 f7 k) (z3Out1Val Cs f7 zMulti k)
              (litVal Cs f1 (z3OccIdx k)) (zZ3 k) (f3 k) (f6 k) *
            zwZInt 2 ![f6 k 0, f6 k 1] * zwZInt 2 ![f6 k 2, f6 k 3] * zwZInt 1 ![zZ3 k]) =
        (2 : ℤ) ^ c * ∏ k : Fin c,
          zwZInt 3 ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k), z3Out1Val Cs f7 zMulti k] := by
      intro zMulti
      let eZ : (((Fin c → Bool) × (Fin c → Fin 8 → Bool)) × (Fin c → Fin 4 → Bool)) ≃
          (Fin c → Bool × (Fin 8 → Bool) × (Fin 4 → Bool)) :=
        ⟨fun ⟨⟨a, b⟩, d⟩ k ↦ (a k, b k, d k), fun p ↦ ((fun k ↦ (p k).1, fun k ↦ (p k).2.1),
          fun k ↦ (p k).2.2), fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      let K (k : Fin c) (t : Bool × (Fin 8 → Bool) × (Fin 4 → Bool)) : ℤ :=
        z3WCoreFactor (z3In0Val Cs f1 f7 k) (z3Out1Val Cs f7 zMulti k)
          (litVal Cs f1 (z3OccIdx k)) t.1 t.2.1 t.2.2 *
        zwZInt 2 ![t.2.2 0, t.2.2 1] * zwZInt 2 ![t.2.2 2, t.2.2 3] * zwZInt 1 ![t.1]
      rw [← Fintype.sum_prod_type']; simp_rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eZ (fun x ↦ ∏ k : Fin c, K k (x.1.1 k, x.1.2 k, x.2 k))
        (fun p ↦ ∏ k : Fin c, K k (p k)) (fun _ ↦ rfl)).trans ?_
      rw [← Fintype.prod_sum K]
      have hk : ∀ k : Fin c, (∑ t, K k t) = 2 * zwZInt 3
          ![z3In0Val Cs f1 f7 k, litVal Cs f1 (z3OccIdx k), z3Out1Val Cs f7 zMulti k] := fun k ↦ by
        simp only [Fintype.sum_prod_type, K]; exact zw_z3_core_gadget_eq_int _ _ _
      simp_rw [hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hzOne_1, mul_one, hzZ3_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun zMulti _ ↦ by ring
  simp_rw [hsplit_z, ← Finset.mul_sum]; ring

end Papers.arxiv_2304_02524

end
