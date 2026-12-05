module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Collapse
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2311_06206.Lattice

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Solitary Predicates, Valiant–Vazirani, and Hardness of Detection (Section 5/6)

This module formalizes the two complexity theorems in Section 6 (numbered "Solitary Predicates"
in `main.tex:685-730`) of Vijay K. Garg and Robert P. Streit,
*Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`):

* **Theorem 5 (Valiant–Vazirani, `main.tex:707-710`)**:
  We recall `Cslib.Complexity.NP_eq_RP_of_PromiseUSAT_mem_PromiseP` (`valiantVazirani_of_PromiseP`)
  and prove the full randomized statement (`NP_eq_RP_of_PromiseUSAT_mem_PromiseRP`): if
  `PromiseUSAT ∈ PromiseRP encCNF` (a randomized polynomial-time one-sided-error algorithm decides
  SAT on formulas with at most one satisfying assignment), then `NP enc = RP enc` for every
  encoding of instances.
* **Theorem 6 (Hardness of detecting solitary predicates via Kashyap–Garg, `main.tex:714-730`)**:
  We formalize the order-theoretic bijection `kashyapGargEquiv` between ideals of the `n`-chain
  Boolean lattice `ChainPoset.boolLattice n` and Boolean truth assignments `Fin n → Bool`, prove
  that `cnfLatticePred φ` is solitary and detectable iff `φ ∈ USAT` and solitary and undetectable
  iff `φ ∈ UNSAT`, define the concrete computational promise problem `PromiseSolitaryDetection`,
  prove `PromiseUSAT.PolyTimeReducible encCNF encSolitaryDetectionInstance
  PromiseSolitaryDetection`, and deduce `NP_eq_RP_of_PromiseSolitary_mem_PromiseRP`: if solitary
  predicate detection lies in `PromiseRP`, then `NP = RP`.
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Theorem 5: Valiant–Vazirani for `PromiseP` and `PromiseRP` (`main.tex:707-710`) -/

/-- **Theorem 5 (Valiant–Vazirani, deterministic solver form, `main.tex:707-710`)**:
Direct recall of `Cslib.Complexity.NP_eq_RP_of_PromiseUSAT_mem_PromiseP`. -/
theorem valiantVazirani_of_PromiseP (h : PromiseUSAT ∈ PromiseP encCNF)
    {α : Type} (enc : α ↪ List Bool) : NP enc = RP enc :=
  NP_eq_RP_of_PromiseUSAT_mem_PromiseP h enc

private theorem poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private theorem computableInPolyTime_polyEval (q : Polynomial ℕ) :
    ComputableInPolyTime (fun k : ℕ => q.eval k) encUnary encUnary := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have heq : (fun k : ℕ => (p₁ + p₂).eval k) = fun k => p₁.eval k + p₂.eval k :=
      funext fun k => Polynomial.eval_add
    rw [heq]
    fun_prop
  | monomial n c =>
    have heq : (fun k : ℕ => (Polynomial.monomial n c).eval k) = fun k => c * k ^ n :=
      funext fun k => Polynomial.eval_monomial
    rw [heq]
    fun_prop

private theorem computableInPolyTime_encLength {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a : α => (enc a).length) enc encUnary :=
  ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.of_eq (f := fun a => enc a)
    (encIn := enc) (encOut := encBits) fun _ => rfl)

private theorem list_ofFn_append_take {m n : ℕ} (b : Fin m → Bool) (s : Fin n → Bool) :
    (List.ofFn (Fin.append b s)).take m = List.ofFn b := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    exact Fin.append_left b s ⟨i, hi2⟩

private theorem list_ofFn_append_drop {m n : ℕ} (b : Fin m → Bool) (s : Fin n → Bool) :
    (List.ofFn (Fin.append b s)).drop m = List.ofFn s := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    exact Fin.append_right b s ⟨i, hi2⟩

private def finFunSplitEquiv (m n : ℕ) :
    (Fin (m + n) → Bool) ≃ (Fin m → Bool) × (Fin n → Bool) where
  toFun u := (u ∘ Fin.castAdd n, u ∘ Fin.natAdd m)
  invFun p := Fin.append p.1 p.2
  left_inv u := by
    funext i
    induction i using Fin.addCases with
    | left j => exact Fin.append_left _ _ j
    | right j => exact Fin.append_right _ _ j
  right_inv p := by
    apply Prod.ext
    · funext j; exact Fin.append_left p.1 p.2 j
    · funext j; exact Fin.append_right p.1 p.2 j

private theorem card_filter_take_eq_true {V : CNF ℕ × List Bool → Bool} (ψ : CNF ℕ)
    {ℓ W₂ : ℕ} (hle : ℓ ≤ W₂) :
    (Finset.univ.filter fun s : Fin W₂ → Bool => V (ψ, (List.ofFn s).take ℓ) = true).card =
      acceptCount V ψ ℓ * 2 ^ (W₂ - ℓ) := by
  have hsum : ℓ + (W₂ - ℓ) = W₂ := Nat.add_sub_of_le hle
  let e1 : (Fin W₂ → Bool) ≃ (Fin (ℓ + (W₂ - ℓ)) → Bool) :=
    Equiv.arrowCongr (finCongr hsum.symm) (Equiv.refl Bool)
  let e : (Fin W₂ → Bool) ≃ (Fin ℓ → Bool) × (Fin (W₂ - ℓ) → Bool) :=
    e1.trans (finFunSplitEquiv ℓ (W₂ - ℓ))
  have htake : ∀ s : Fin W₂ → Bool, (List.ofFn s).take ℓ = List.ofFn (e s).1 := by
    intro s
    have hs : List.ofFn s = List.ofFn (e1 s) := by
      apply List.ext_getElem
      · simp [hsum]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, e1, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply, Fin.cast_mk]
    have hinv : e1 s = Fin.append (e s).1 (e s).2 := ((finFunSplitEquiv ℓ (W₂ - ℓ)).left_inv _).symm
    rw [hs, hinv, list_ofFn_append_take]
  have hcard :
      (Finset.univ.filter fun s : Fin W₂ → Bool => V (ψ, (List.ofFn s).take ℓ) = true).card =
      (Finset.univ.filter fun p : (Fin ℓ → Bool) × (Fin (W₂ - ℓ) → Bool) =>
        V (ψ, List.ofFn p.1) = true).card := by
    refine Finset.card_equiv e fun s => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htake s]
  rw [hcard]
  have hprod : (Finset.univ.filter fun p : (Fin ℓ → Bool) × (Fin (W₂ - ℓ) → Bool) =>
      V (ψ, List.ofFn p.1) = true) =
      (Finset.univ.filter fun u : Fin ℓ → Bool => V (ψ, List.ofFn u) = true) ×ˢ
        (Finset.univ : Finset (Fin (W₂ - ℓ) → Bool)) := by
    ext ⟨u, v⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rfl

/-- **Theorem 5 (Valiant–Vazirani, full randomized `PromiseRP` form, `main.tex:707-710`)**:
If there exists a randomized polynomial-time one-sided-error algorithm solving `PromiseUSAT`
(`PromiseUSAT ∈ PromiseRP encCNF`), then `NP enc = RP enc` for every encoding of instances. -/
theorem NP_eq_RP_of_PromiseUSAT_mem_PromiseRP
    (hUSAT : PromiseUSAT ∈ PromiseRP encCNF) {α : Type} (enc : α ↪ List Bool) :
    NP enc = RP enc := by
  classical
  refine Set.Subset.antisymm ?_ RP_subset_NP
  intro L hL
  obtain ⟨p, V, hV, hsol⟩ := hUSAT
  obtain ⟨g, hg, hgL⟩ := CookLevin.SAT_npHard enc L hL
  obtain ⟨c, d, hlen_g⟩ := hg.polyBounded_length.exists_le
  obtain ⟨cR, dR, hlen_R⟩ :=
    ValiantVazirani.computableInPolyTime_reduce.polyBounded_length.exists_le
  let P_N : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  let P_W1 : Polynomial ℕ := (P_N + 2) ^ 2
  let P_Bin : Polynomial ℕ := Polynomial.C 2 * P_N + 2 + P_W1
  let P_Bout : Polynomial ℕ := Polynomial.C cR * (P_Bin + 1) ^ dR
  let P_W2 : Polynomial ℕ := p.comp P_Bout
  let P_W : Polynomial ℕ := P_W1 + P_W2
  let P_rows : Polynomial ℕ := Polynomial.C 22 * (P_N + 3)
  let P_total : Polynomial ℕ := P_rows * P_W
  -- Bound `p.eval (encCNF (reduce (g a, b))).length ≤ P_W2.eval (enc a).length` for `|b| = W₁`.
  have hlen_bound : ∀ (a : α) (b : List Bool), b.length = P_W1.eval (enc a).length →
      p.eval (encCNF (ValiantVazirani.reduce (g a, b))).length ≤ P_W2.eval (enc a).length := by
    intro a b hb
    have hg_le : (encCNF (g a)).length ≤ P_N.eval (enc a).length := by
      simpa [P_N] using hlen_g a
    have hpair_len : (encPair encCNF encBits (g a, b)).length ≤ P_Bin.eval (enc a).length := by
      have h1 : (encPair encCNF encBits (g a, b)).length =
          2 * (encCNF (g a)).length + 1 + b.length := by
        rw [encPair_apply, List.length_append, length_frame]; rfl
      rw [h1, hb]
      simp only [P_Bin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_ofNat]
      omega
    have hred_le : (encCNF (ValiantVazirani.reduce (g a, b))).length ≤
        P_Bout.eval (enc a).length := by
      calc (encCNF (ValiantVazirani.reduce (g a, b))).length
          ≤ cR * ((encPair encCNF encBits (g a, b)).length + 1) ^ dR := hlen_R (g a, b)
        _ ≤ cR * (P_Bin.eval (enc a).length + 1) ^ dR :=
            Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (Nat.add_le_add_right hpair_len 1) dR)
        _ = P_Bout.eval (enc a).length := by simp [P_Bout]
    simpa [P_W2, Polynomial.eval_comp] using poly_eval_mono p hred_le
  -- Define the combined one-sided-error verifier for `L`.
  let V_L : α × List Bool → Bool := fun x =>
    let n := (enc x.1).length
    let rows := BitString.listRows (P_rows.eval n) (P_W.eval n) x.2
    rows.any fun row =>
      let b := row.take (P_W1.eval n)
      let ψ := ValiantVazirani.reduce (g x.1, b)
      let ℓ := p.eval (encCNF ψ).length
      V (ψ, (row.drop (P_W1.eval n)).take ℓ)
  have hV_L_poly : ComputableInPolyTime V_L (encPair enc encBits) encBool := by
    have hlen_x : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (computableInPolyTime_encLength enc).comp (ComputableInPolyTime.fst enc encBits)
    have hrows_cnt : ComputableInPolyTime (fun x : α × List Bool => P_rows.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (computableInPolyTime_polyEval P_rows).comp hlen_x
    have hW_poly : ComputableInPolyTime (fun x : α × List Bool => P_W.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (computableInPolyTime_polyEval P_W).comp hlen_x
    have hrows : ComputableInPolyTime
        (fun x : α × List Bool =>
          BitString.listRows (P_rows.eval (enc x.1).length) (P_W.eval (enc x.1).length) x.2)
        (encPair enc encBits) (encList encBits) := by
      have hsnd : ComputableInPolyTime (fun x : α × List Bool => x.2)
          (encPair enc encBits) encBits := ComputableInPolyTime.snd enc encBits
      fun_prop
    have hW1_pair : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => P_W1.eval (enc q.1.1).length)
        (encPair (encPair enc encBits) encBits) encUnary :=
      (computableInPolyTime_polyEval P_W1).comp
        (hlen_x.comp (ComputableInPolyTime.fst (encPair enc encBits) encBits))
    have hrow_snd : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => q.2)
        (encPair (encPair enc encBits) encBits) encBits :=
      ComputableInPolyTime.snd (encPair enc encBits) encBits
    have hb_poly : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => q.2.take (P_W1.eval (enc q.1.1).length))
        (encPair (encPair enc encBits) encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hrow_snd hW1_pair
    have hg_pair : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => g q.1.1)
        (encPair (encPair enc encBits) encBits) encCNF :=
      hg.comp ((ComputableInPolyTime.fst enc encBits).comp
        (ComputableInPolyTime.fst (encPair enc encBits) encBits))
    have hψ_poly : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool =>
          ValiantVazirani.reduce (g q.1.1, q.2.take (P_W1.eval (enc q.1.1).length)))
        (encPair (encPair enc encBits) encBits) encCNF :=
      ValiantVazirani.computableInPolyTime_reduce.comp (hg_pair.prod hb_poly)
    have hℓ_poly : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool =>
          p.eval (encCNF (ValiantVazirani.reduce
            (g q.1.1, q.2.take (P_W1.eval (enc q.1.1).length)))).length)
        (encPair (encPair enc encBits) encBits) encUnary :=
      (computableInPolyTime_polyEval p).comp ((computableInPolyTime_encLength encCNF).comp hψ_poly)
    have hdrop_poly : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool => q.2.drop (P_W1.eval (enc q.1.1).length))
        (encPair (encPair enc encBits) encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput hrow_snd hW1_pair
    have hseed_poly : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool =>
          (q.2.drop (P_W1.eval (enc q.1.1).length)).take
            (p.eval (encCNF (ValiantVazirani.reduce
              (g q.1.1, q.2.take (P_W1.eval (enc q.1.1).length)))).length))
        (encPair (encPair enc encBits) encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hdrop_poly hℓ_poly
    have htest : ComputableInPolyTime
        (fun q : (α × List Bool) × List Bool =>
          let b := q.2.take (P_W1.eval (enc q.1.1).length)
          let ψ := ValiantVazirani.reduce (g q.1.1, b)
          let ℓ := p.eval (encCNF ψ).length
          V (ψ, (q.2.drop (P_W1.eval (enc q.1.1).length)).take ℓ))
        (encPair (encPair enc encBits) encBits) encBool :=
      hV.comp (hψ_poly.prod hseed_poly)
    exact ComputableInPolyTime.anyWithInput hrows htest
  refine ⟨P_total, V_L, hV_L_poly, fun a => ⟨fun ha => ?_, fun ha r => ?_⟩⟩
  · -- YES-instance: `g a ∈ SAT`.
    set N := P_N.eval (enc a).length with hN
    set W₁ := P_W1.eval (enc a).length with hW1
    set W₂ := P_W2.eval (enc a).length with hW2
    have hW_eq : P_W.eval (enc a).length = W₁ + W₂ := by simp [P_W, hW1, hW2]
    have hrows_eq : P_rows.eval (enc a).length = 11 * (2 * (N + 3)) := by
      simp only [P_rows, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_ofNat, ← hN]
      ring
    have htot_eq : P_total.eval (enc a).length = 11 * (2 * (N + 3)) * (W₁ + W₂) := by
      simp only [P_total, Polynomial.eval_mul, hrows_eq, hW_eq]
    have hvars : (g a).vars.length ≤ N := by
      have h1 : (g a).vars.length ≤ (encCNF (g a)).length := SAT.length_vars_le (g a)
      exact h1.trans (by simpa [P_N, hN] using hlen_g a)
    have hW1_val : W₁ = (N + 2) ^ 2 := by simp [hW1, P_W1, hN]
    have hrb : ValiantVazirani.randomBits (g a) ≤ W₁ := by
      rw [hW1_val]
      exact (ValiantVazirani.randomBits_le (g a)).trans (Nat.pow_le_pow_left (by omega) 2)
    have hVV : 3 * 2 ^ W₁ ≤ 32 * (N + 3) *
        (Finset.univ.filter fun b : Fin W₁ → Bool =>
          ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT).card :=
      (ValiantVazirani.three_mul_two_pow_le_card_reduce_mem_USAT ((hgL a).1 ha) hrb).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (by omega)))
    let goodRow : List Bool → Prop := fun row =>
      let b := row.take W₁
      let ψ := ValiantVazirani.reduce (g a, b)
      V (ψ, (row.drop W₁).take (p.eval (encCNF ψ).length)) = true
    -- Count good rows of length `W₁ + W₂` by splitting into `(b, s)`.
    have hgood_row_card :
        3 * 2 ^ (W₁ + W₂) ≤ 32 * (2 * (N + 3)) *
          (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool => goodRow (List.ofFn u)).card := by
      have hsplit_card :
          (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool => goodRow (List.ofFn u)).card =
          ∑ b : Fin W₁ → Bool,
            (Finset.univ.filter fun s : Fin W₂ → Bool =>
              let ψ := ValiantVazirani.reduce (g a, List.ofFn b)
              V (ψ, (List.ofFn s).take (p.eval (encCNF ψ).length)) = true).card := by
        have h1 :
            (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool => goodRow (List.ofFn u)).card =
            (Finset.univ.filter fun q : (Fin W₁ → Bool) × (Fin W₂ → Bool) =>
              let ψ := ValiantVazirani.reduce (g a, List.ofFn q.1)
              V (ψ, (List.ofFn q.2).take (p.eval (encCNF ψ).length)) = true).card := by
          refine Finset.card_equiv (finFunSplitEquiv W₁ W₂) fun u => ?_
          have hu : u = Fin.append (finFunSplitEquiv W₁ W₂ u).1 (finFunSplitEquiv W₁ W₂ u).2 :=
            ((finFunSplitEquiv W₁ W₂).left_inv u).symm
          conv_lhs => rw [hu]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodRow,
            list_ofFn_append_take, list_ofFn_append_drop]
        rw [h1]
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.card_bij (fun q _ => q.2) (fun q hq => ?_) (fun q₁ hq₁ q₂ hq₂ heq => ?_)
          (fun s hs => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rcases hq with ⟨hVtrue, rfl⟩
          exact hVtrue
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          exact Prod.ext (hq₁.2.trans hq₂.2.symm) heq
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact ⟨(b, s), by simp [hs], rfl⟩
      have hge_sum :
          (Finset.univ.filter fun b : Fin W₁ → Bool =>
            ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT).card * 2 ^ W₂ ≤
          2 * (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool => goodRow (List.ofFn u)).card := by
        rw [hsplit_card, Finset.mul_sum]
        calc (Finset.univ.filter fun b : Fin W₁ → Bool =>
              ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT).card * 2 ^ W₂
            = ∑ _b ∈ (Finset.univ.filter fun b : Fin W₁ → Bool =>
                ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT), 2 ^ W₂ := by
              simp
          _ ≤ ∑ b ∈ (Finset.univ.filter fun b : Fin W₁ → Bool =>
                ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT),
              2 * (Finset.univ.filter fun s : Fin W₂ → Bool =>
                let ψ := ValiantVazirani.reduce (g a, List.ofFn b)
                V (ψ, (List.ofFn s).take (p.eval (encCNF ψ).length)) = true).card := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hb_usat : ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT :=
                (Finset.mem_filter.1 hb).2
              set ψ := ValiantVazirani.reduce (g a, List.ofFn b)
              have hℓ_le : p.eval (encCNF ψ).length ≤ W₂ :=
                hlen_bound a (List.ofFn b) (by simp [hW1])
              rw [card_filter_take_eq_true ψ hℓ_le]
              have hacc := (hsol ψ).1 hb_usat
              calc 2 ^ W₂ = 2 ^ (p.eval (encCNF ψ).length + (W₂ - p.eval (encCNF ψ).length)) := by
                    rw [Nat.add_sub_of_le hℓ_le]
                _ = 2 ^ p.eval (encCNF ψ).length * 2 ^ (W₂ - p.eval (encCNF ψ).length) := pow_add ..
                _ ≤ (2 * acceptCount V ψ (p.eval (encCNF ψ).length)) *
                      2 ^ (W₂ - p.eval (encCNF ψ).length) := Nat.mul_le_mul_right _ hacc
                _ = 2 * (acceptCount V ψ (p.eval (encCNF ψ).length) *
                      2 ^ (W₂ - p.eval (encCNF ψ).length)) := by ring
          _ ≤ ∑ b : Fin W₁ → Bool,
              2 * (Finset.univ.filter fun s : Fin W₂ → Bool =>
                let ψ := ValiantVazirani.reduce (g a, List.ofFn b)
                V (ψ, (List.ofFn s).take (p.eval (encCNF ψ).length)) = true).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      calc 3 * 2 ^ (W₁ + W₂) = (3 * 2 ^ W₁) * 2 ^ W₂ := by rw [pow_add]; ring
        _ ≤ (32 * (N + 3) * (Finset.univ.filter fun b : Fin W₁ → Bool =>
              ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT).card) * 2 ^ W₂ :=
            Nat.mul_le_mul_right _ hVV
        _ = 32 * (N + 3) * ((Finset.univ.filter fun b : Fin W₁ → Bool =>
              ValiantVazirani.reduce (g a, List.ofFn b) ∈ USAT).card * 2 ^ W₂) := by ring
        _ ≤ 32 * (N + 3) * (2 * (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool =>
              goodRow (List.ofFn u)).card) := Nat.mul_le_mul_left _ hge_sum
        _ = 32 * (2 * (N + 3)) * (Finset.univ.filter fun u : Fin (W₁ + W₂) → Bool =>
              goodRow (List.ofFn u)).card := by ring
    have hamp := ValiantVazirani.two_pow_le_two_mul_card_exists_row (M := 2 * (N + 3))
      (W := W₁ + W₂) (by omega) goodRow hgood_row_card
    rw [htot_eq]
    refine hamp.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨row, hrow_mem, hrow_good⟩ := hr
    dsimp only [V_L]
    rw [hrows_eq, hW_eq, List.any_eq_true]
    exact ⟨row, hrow_mem, hrow_good⟩
  · -- NO-instance: `a ∉ L`, so `g a ∉ SAT`, every reduced formula is in `UNSAT`, and `V` rejects.
    dsimp only [V_L]
    rw [List.any_eq_false]
    intro row hrow
    have hrow_len : row.length = P_W.eval (enc a).length :=
      BitString.length_of_mem_listRows hrow
    have hW_eq : P_W.eval (enc a).length = P_W1.eval (enc a).length + P_W2.eval (enc a).length := by
      simp [P_W]
    have hb_len : (row.take (P_W1.eval (enc a).length)).length = P_W1.eval (enc a).length := by
      rw [List.length_take, hrow_len, hW_eq]; omega
    set ψ := ValiantVazirani.reduce (g a, row.take (P_W1.eval (enc a).length))
    have hψ_unsat : ψ ∈ UNSAT :=
      ValiantVazirani.reduce_mem_UNSAT (fun hsat => ha ((hgL a).2 hsat)) _
    have hℓ_le : p.eval (encCNF ψ).length ≤ P_W2.eval (enc a).length :=
      hlen_bound a _ hb_len
    have hseed_len :
        ((row.drop (P_W1.eval (enc a).length)).take (p.eval (encCNF ψ).length)).length =
        p.eval (encCNF ψ).length := by
      rw [List.length_take, List.length_drop, hrow_len, hW_eq]; omega
    have hfalse := hsol.exists_certificate.2 ψ hψ_unsat _ hseed_len
    simp [hfalse]

/-! ## Theorem 6: Hardness of Detecting Solitary Predicates (`main.tex:714-730`) -/

/-- **Kashyap–Garg bijection (`main.tex:721-727`)**: ideals of the `n`-process unit-event chain
poset `ChainPoset.boolLattice n` correspond bijectively to Boolean truth assignments
`Fin n → Bool`, where process `i`'s event sets variable `x_i` from `false` (`0`) to `true` (`1`).
-/
noncomputable def kashyapGargEquiv (n : ℕ) : (ChainPoset.boolLattice n).Ideal ≃ (Fin n → Bool) where
  toFun G i := by
    classical
    exact decide ((ChainPoset.boolLattice n).coord G i = 1)
  invFun σ := (ChainPoset.boolLatticeEquivFinset n).symm (Finset.univ.filter fun i => σ i = true)
  left_inv G := by
    classical
    apply (ChainPoset.boolLatticeEquivFinset n).injective
    rw [OrderIso.apply_symm_apply]
    ext i
    simp [ChainPoset.mem_boolLatticeEquivFinset_iff]
  right_inv σ := by
    classical
    funext i
    have hmem : i ∈ ChainPoset.boolLatticeEquivFinset n
        ((ChainPoset.boolLatticeEquivFinset n).symm (Finset.univ.filter fun j => σ j = true)) ↔
        σ i = true := by
      rw [OrderIso.apply_symm_apply]
      simp
    rw [ChainPoset.mem_boolLatticeEquivFinset_iff] at hmem
    cases hσ : σ i <;> simp [hmem, hσ]

/-- Truth assignment on `ℕ` induced by an ideal of `boolLattice vars.length` with variable list
`vars`. -/
noncomputable def assignOfIdeal (vars : List ℕ)
    (G : (ChainPoset.boolLattice vars.length).Ideal) : ℕ → Bool :=
  fun v =>
    match vars.idxOf? v with
    | some k => if h : k < vars.length then kashyapGargEquiv vars.length G ⟨k, h⟩ else false
    | none => false

/-- Boolean-lattice predicate `B_φ` associated with a CNF formula `φ` on its `φ.distinctVars.length`
independent unit-event processes (`main.tex:721-727`). -/
@[expose] noncomputable def cnfLatticePred (φ : CNF ℕ) :
    (ChainPoset.boolLattice φ.distinctVars.length).Ideal → Prop :=
  fun G => φ.eval (assignOfIdeal φ.distinctVars G) = true

private theorem assignOfIdeal_of_eq_on_vars (φ : CNF ℕ) (σ : ℕ → Bool) :
    ∃ G : (ChainPoset.boolLattice φ.distinctVars.length).Ideal,
      ∀ v ∈ φ.vars, assignOfIdeal φ.distinctVars G v = σ v := by
  let G := (kashyapGargEquiv φ.distinctVars.length).symm fun i => σ (φ.distinctVars[i])
  refine ⟨G, fun v hv => ?_⟩
  have hv' : v ∈ φ.distinctVars := CNF.mem_distinctVars.2 hv
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv'
  have hnodup : φ.distinctVars.Nodup := CNF.nodup_distinctVars φ
  have hidx : φ.distinctVars.idxOf? v = some k := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hk, hkv, fun j hj heq => ?_⟩
    have := (List.nodup_iff_injective_getElem.1 hnodup)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) (heq.trans hkv.symm)
    have hval : j = k := congrArg Fin.val this
    omega
  unfold assignOfIdeal
  rw [hidx]
  simp only [hk, ↓reduceDIte, G, Equiv.apply_symm_apply]
  exact congrArg σ hkv

/-- `cnfLatticePred φ` is detectable iff `φ ∈ SAT`. -/
theorem cnfLatticePred_detectable_iff (φ : CNF ℕ) :
    Detectable (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ) ↔ φ ∈ SAT := by
  constructor
  · rintro ⟨G, hG⟩
    exact ⟨assignOfIdeal φ.distinctVars G, hG⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨G, hG⟩ := assignOfIdeal_of_eq_on_vars φ σ
    exact ⟨G, (CNF.eval_congr hG).trans hσ⟩

/-- `cnfLatticePred φ` is both solitary and detectable iff `φ ∈ USAT` (`main.tex:724-727`). -/
theorem cnfLatticePred_solitary_and_detectable_iff (φ : CNF ℕ) :
    (IsSolitary (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ) ∧
      Detectable (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ)) ↔ φ ∈ USAT := by
  constructor
  · rintro ⟨hsol, G, hG⟩
    refine ⟨assignOfIdeal φ.distinctVars G, hG, fun τ hτ v hv => ?_⟩
    obtain ⟨H, hH⟩ := assignOfIdeal_of_eq_on_vars φ τ
    have hBH : cnfLatticePred φ H := (CNF.eval_congr hH).trans hτ
    have heq : H = G := hsol H G hBH hG
    rw [← hH v hv, heq]
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨fun G₁ G₂ h₁ h₂ => ?_, (cnfLatticePred_detectable_iff φ).2 ⟨σ, hσ⟩⟩
    apply (kashyapGargEquiv φ.distinctVars.length).injective
    funext i
    have hv : φ.distinctVars[i] ∈ φ.vars :=
      CNF.mem_distinctVars.1 (List.getElem_mem i.isLt)
    have hnodup : φ.distinctVars.Nodup := CNF.nodup_distinctVars φ
    have hidx : φ.distinctVars.idxOf? φ.distinctVars[i] = some i.val := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨i.isLt, rfl, fun j hj => ?_⟩
      intro heq
      have := (List.nodup_iff_injective_getElem.1 hnodup)
        (a₁ := ⟨j, by omega⟩) (a₂ := i) heq
      have hval : j = i.val := congrArg Fin.val this
      omega
    have h1v : assignOfIdeal φ.distinctVars G₁ φ.distinctVars[i] = σ φ.distinctVars[i] :=
      huniq _ h₁ _ hv
    have h2v : assignOfIdeal φ.distinctVars G₂ φ.distinctVars[i] = σ φ.distinctVars[i] :=
      huniq _ h₂ _ hv
    have heq1 : assignOfIdeal φ.distinctVars G₁ φ.distinctVars[i] =
        kashyapGargEquiv φ.distinctVars.length G₁ i := by
      unfold assignOfIdeal
      rw [hidx]
      simp [i.isLt]
    have heq2 : assignOfIdeal φ.distinctVars G₂ φ.distinctVars[i] =
        kashyapGargEquiv φ.distinctVars.length G₂ i := by
      unfold assignOfIdeal
      rw [hidx]
      simp [i.isLt]
    rw [← heq1, ← heq2, h1v, h2v]

/-- If `φ ∈ UNSAT`, then `cnfLatticePred φ` is vacuously solitary and undetectable
(`main.tex:695-696, 724-725`). -/
theorem cnfLatticePred_unsat_iff (φ : CNF ℕ) :
    (IsSolitary (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ) ∧
      ¬ Detectable (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ)) ↔
    φ ∈ UNSAT := by
  constructor
  · rintro ⟨-, hndet⟩ hsat
    exact hndet ((cnfLatticePred_detectable_iff φ).2 hsat)
  · intro hunsat
    have hndet : ¬ Detectable (ChainPoset.boolLattice φ.distinctVars.length) (cnfLatticePred φ) :=
      fun hdet => hunsat ((cnfLatticePred_detectable_iff φ).1 hdet)
    exact ⟨fun G _ hG => absurd ⟨G, hG⟩ hndet, hndet⟩

/-- Concrete computational instance of lattice predicate detection `(P, B)` given by a list of
chain lengths `chainLens`, variable IDs `varIds`, and a CNF formula `formula` evaluated on the
coordinate positivity vector of an ideal. -/
@[ext]
structure SolitaryDetectionInstance where
  /-- Length of each independent chain in the product-of-chains poset `P`. -/
  chainLens : List ℕ
  /-- Variable ID associated with each chain. -/
  varIds : List ℕ
  /-- Boolean CNF predicate `B` on the lattice ideals. -/
  formula : CNF ℕ

/-- Polynomial-time binary/unary encoding of `SolitaryDetectionInstance`. -/
enc_structure encSolitaryDetectionInstance : SolitaryDetectionInstance where
  chainLens : (encList encUnary), varIds : (encList encNat), formula : encCNF

namespace SolitaryDetectionInstance

/-- The chain-decomposed poset generated by `inst`. -/
@[expose] def poset (inst : SolitaryDetectionInstance) : ChainPoset inst.chainLens.length :=
  ChainPoset.productChains fun i => inst.chainLens[i]

/-- The lattice predicate `B` defined by `inst` on `inst.poset.Ideal`. -/
@[expose] noncomputable def pred (inst : SolitaryDetectionInstance) : inst.poset.Ideal → Prop :=
  fun G =>
    inst.formula.eval (fun v =>
      match inst.varIds.idxOf? v with
      | some k =>
          if h : k < inst.chainLens.length then
            by classical exact decide (0 < inst.poset.coord G ⟨k, h⟩)
          else false
      | none => false) = true

end SolitaryDetectionInstance

/-- **Promise problem of Solitary Predicate Detection (`main.tex:714-730`)**:
YES-instances are `(P, B)` where `B` is solitary and detectable (`|B⁻¹(true)| = 1`);
NO-instances are `(P, B)` where `B` is solitary and undetectable (`|B⁻¹(true)| = 0`). -/
@[expose] def PromiseSolitaryDetection : PromiseProblem SolitaryDetectionInstance where
  yes := {inst | IsSolitary inst.poset inst.pred ∧ Detectable inst.poset inst.pred}
  no := {inst | IsSolitary inst.poset inst.pred ∧ ¬ Detectable inst.poset inst.pred}
  disjoint := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2

/-- Polynomial-time Kashyap–Garg reduction from `PromiseUSAT` to `PromiseSolitaryDetection`
(`main.tex:721-729`): construct `n = φ.distinctVars.length` processes with `1` event each. -/
@[expose] def usatToSolitary (φ : CNF ℕ) : SolitaryDetectionInstance where
  chainLens := List.replicate φ.distinctVars.length 1
  varIds := φ.distinctVars
  formula := φ

private theorem usatToSolitary_pred_iff (φ : CNF ℕ) :
    ∃ e : (usatToSolitary φ).poset.Ideal ≃o (ChainPoset.boolLattice φ.distinctVars.length).Ideal,
      ∀ G, (usatToSolitary φ).pred G ↔ cnfLatticePred φ (e G) := by
  classical
  have hlen : (usatToSolitary φ).chainLens.length = φ.distinctVars.length := List.length_replicate
  have hentry : ∀ i : Fin (usatToSolitary φ).chainLens.length,
      (usatToSolitary φ).chainLens[i] = 1 := fun i => List.getElem_replicate i.isLt
  let e1 := ChainPoset.productChainsOrderIso (fun i : Fin (usatToSolitary φ).chainLens.length =>
    (usatToSolitary φ).chainLens[i])
  let e2 := ChainPoset.productChainsOrderIso (fun _ : Fin φ.distinctVars.length => 1)
  let eVec : (∀ i : Fin (usatToSolitary φ).chainLens.length,
      Fin ((usatToSolitary φ).chainLens[i] + 1)) ≃o
      (Fin φ.distinctVars.length → Fin 2) :=
    { toFun := fun v j =>
        let idx : Fin (usatToSolitary φ).chainLens.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
        ⟨(v idx).val, by have := (v idx).isLt; have := hentry idx; omega⟩
      invFun := fun w i =>
        let j : Fin φ.distinctVars.length := ⟨i.val, hlen ▸ i.isLt⟩
        ⟨(w j).val, by have := (w j).isLt; have := hentry i; omega⟩
      left_inv := fun v => funext fun i => Fin.ext rfl
      right_inv := fun w => funext fun j => Fin.ext rfl
      map_rel_iff' := by
        intro v₁ v₂
        exact ⟨fun h i => h ⟨i.val, hlen ▸ i.isLt⟩, fun h j => h ⟨j.val, hlen.symm ▸ j.isLt⟩⟩ }
  let e : (usatToSolitary φ).poset.Ideal ≃o (ChainPoset.boolLattice φ.distinctVars.length).Ideal :=
    (e1.trans eVec).trans e2.symm
  refine ⟨e, fun G => ?_⟩
  have hcoord : ∀ (k : ℕ) (hk : k < φ.distinctVars.length),
      (ChainPoset.boolLattice φ.distinctVars.length).coord (e G) ⟨k, hk⟩ =
      (usatToSolitary φ).poset.coord G ⟨k, hlen.symm ▸ hk⟩ := by
    intro k hk
    have h1 : (e2 (e G) ⟨k, hk⟩).val =
        (ChainPoset.boolLattice φ.distinctVars.length).coord (e G) ⟨k, hk⟩ :=
      ChainPoset.productChainsOrderIso_apply_val _ (e G) ⟨k, hk⟩
    have h2 : (e2 (e G) ⟨k, hk⟩).val = (eVec (e1 G) ⟨k, hk⟩).val := by
      rw [show e G = e2.symm (eVec (e1 G)) from rfl, OrderIso.apply_symm_apply]
    have h3 : (eVec (e1 G) ⟨k, hk⟩).val = (usatToSolitary φ).poset.coord G ⟨k, hlen.symm ▸ hk⟩ :=
      ChainPoset.productChainsOrderIso_apply_val _ G ⟨k, hlen.symm ▸ hk⟩
    exact h1.symm.trans (h2.trans h3)
  have hle1 : ∀ (k : ℕ) (hk : k < (usatToSolitary φ).chainLens.length),
      (usatToSolitary φ).poset.coord G ⟨k, hk⟩ ≤ 1 := by
    intro k hk
    have h := (usatToSolitary φ).poset.coord_le_chainLen G ⟨k, hk⟩
    simpa [SolitaryDetectionInstance.poset, ChainPoset.productChains_chainLen, hentry] using h
  have hassign : ∀ v : ℕ,
      (match (usatToSolitary φ).varIds.idxOf? v with
        | some k =>
            if h : k < (usatToSolitary φ).chainLens.length then
              decide (0 < (usatToSolitary φ).poset.coord G ⟨k, h⟩)
            else false
        | none => false) =
      assignOfIdeal φ.distinctVars (e G) v := by
    intro v
    dsimp only [assignOfIdeal, kashyapGargEquiv, Equiv.coe_fn_mk]
    rw [show (usatToSolitary φ).varIds = φ.distinctVars from rfl]
    cases hidx : φ.distinctVars.idxOf? v with
    | none => rfl
    | some k =>
      by_cases hk : k < φ.distinctVars.length
      · have hk' : k < (usatToSolitary φ).chainLens.length := hlen.symm ▸ hk
        simp only [hk, hk', ↓reduceDIte]
        have hc := hcoord k hk
        have hle := hle1 k hk'
        apply Bool.eq_iff_iff.2
        rw [decide_eq_true_eq, decide_eq_true_eq, hc]
        omega
      · have hk' : ¬ (k < (usatToSolitary φ).chainLens.length) := hlen.symm ▸ hk
        simp [hk, hk']
  unfold SolitaryDetectionInstance.pred cnfLatticePred
  change (φ.eval fun v =>
      match (usatToSolitary φ).varIds.idxOf? v with
      | some k =>
          if h : k < (usatToSolitary φ).chainLens.length then
            decide (0 < (usatToSolitary φ).poset.coord G ⟨k, h⟩)
          else false
      | none => false) = true ↔ φ.eval (assignOfIdeal φ.distinctVars (e G)) = true
  rw [funext hassign]

/-- `PromiseUSAT` reduces in deterministic polynomial time to `PromiseSolitaryDetection`
(`main.tex:721-729`). -/
theorem polyTimeReducible_PromiseUSAT_PromiseSolitary :
    PromiseUSAT.PolyTimeReducible encCNF encSolitaryDetectionInstance PromiseSolitaryDetection := by
  refine ⟨usatToSolitary, ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · have hdist : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
      CNF.computableInPolyTime_distinctVars encNat
    have hnum : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hdist
    have hrep : ComputableInPolyTime
        (fun φ : CNF ℕ => List.replicate φ.distinctVars.length 1) encCNF (encList encUnary) :=
      ComputableInPolyTime.replicate hnum (ComputableInPolyTime.const 1)
    unfold usatToSolitary
    exact encSolitaryDetectionInstance_mk_polyTime hrep hdist ComputableInPolyTime.id'
  · obtain ⟨e, he⟩ := usatToSolitary_pred_iff φ
    obtain ⟨hsol, G, hG⟩ := (cnfLatticePred_solitary_and_detectable_iff φ).2 hφ
    refine ⟨fun G₁ G₂ h₁ h₂ => e.injective (hsol _ _ ((he G₁).1 h₁) ((he G₂).1 h₂)),
      ⟨e.symm G, (he (e.symm G)).2 (by simpa using hG)⟩⟩
  · obtain ⟨e, he⟩ := usatToSolitary_pred_iff φ
    obtain ⟨hsol, hndet⟩ := (cnfLatticePred_unsat_iff φ).2 hφ
    refine ⟨fun G₁ G₂ h₁ h₂ => e.injective (hsol _ _ ((he G₁).1 h₁) ((he G₂).1 h₂)),
      fun ⟨G, hG⟩ => hndet ⟨e G, (he G).1 hG⟩⟩

/-- **Theorem 6 (Hardness of Detecting Solitary Predicates, `main.tex:714-730`)**:
If there exists a randomized polynomial-time one-sided-error algorithm solving
`PromiseSolitaryDetection`, then `NP = RP` for every encoding of instances. -/
theorem NP_eq_RP_of_PromiseSolitary_mem_PromiseRP
    (h : PromiseSolitaryDetection ∈ PromiseRP encSolitaryDetectionInstance)
    {α : Type} (enc : α ↪ List Bool) : NP enc = RP enc :=
  NP_eq_RP_of_PromiseUSAT_mem_PromiseRP
    (polyTimeReducible_PromiseUSAT_PromiseSolitary.mem_PromiseRP h) enc

/-- Deterministic corollary of Theorem 6: if `PromiseSolitaryDetection ∈ PromiseP`, then
`NP = RP`. -/
theorem NP_eq_RP_of_PromiseSolitary_mem_PromiseP
    (h : PromiseSolitaryDetection ∈ PromiseP encSolitaryDetectionInstance)
    {α : Type} (enc : α ↪ List Bool) : NP enc = RP enc :=
  valiantVazirani_of_PromiseP
    (polyTimeReducible_PromiseUSAT_PromiseSolitary.mem_PromiseP h) enc

end Papers.arxiv_2311_06206
