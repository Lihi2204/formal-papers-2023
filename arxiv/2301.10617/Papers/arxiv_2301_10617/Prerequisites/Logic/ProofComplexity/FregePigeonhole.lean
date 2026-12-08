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

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregeDeMorgan
public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.PigeonholeDesign
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Depth $F(\mathrm{MOD}_p)$ Inter-Derivability of $\neg\mathrm{PHP}_n$ and
  $\neg\mathcal{PHP}_n$

This module formalizes the polynomial-size depth-$7$ inter-derivability between the propositional
pigeonhole contradiction `negPHPFormula p n` ($\neg\mathrm{PHP}_n$) and the polynomial pigeonhole
system `negPHPPolyFormulaSet p n` ($\Phi_p(\neg\mathcal{PHP}_n)$ built from
`ProofComplexity.negPHP p n`) in the bounded-depth Frege system $F_7(\mathrm{MOD}_p)$ over any
prime $p$, together with the proof-theoretic impossibility of deriving $\neg\mathrm{PHP}_n$ from
`negPHPPolyFormulaSet p n` at alternating depth $\le 5$ under the canonical biconditional
$\mathrm{MOD}_p$-axioms.

## Main declarations

- `ProofComplexity.negPHPPolyFormulaSet`, `ProofComplexity.negPHPPolyFormulaSet_def`: finite
  set of depth-$\le 2$ $F(\mathrm{MOD}_p)$ formulas encoding `ProofComplexity.negPHP p n`.
- `ProofComplexity.exists_proof_negPHPFormula_of_poly`: $O(p^2 n^6)$-size $F_7(\mathrm{MOD}_p)$
  derivation of `negPHPFormula p n` from `negPHPPolyFormulaSet p n`.
- `ProofComplexity.exists_proof_poly_of_negPHPFormula`: $O(p^2 n^8)$-size $F_7(\mathrm{MOD}_p)$
  derivation of every formula in `negPHPPolyFormulaSet p n` from `{negPHPFormula p n}`.
- `ProofComplexity.not_exists_proof_negPHPFormula_of_poly_depth_le_five`: impossibility of
  deriving `negPHPFormula p n` from `negPHPPolyFormulaSet p n` in any $F_\ell(\mathrm{MOD}_p)$
  system with $\ell \le 5$.
-/

@[expose] public section

namespace ProofComplexity

section PigeonholeFrege

section PHPPolyStructure

/-- Finite set of depth-`≤ 2` $F(\mathrm{MOD}_p)$ formulas encoding the polynomial system
`negPHP p n` ($\neg\mathcal{PHP}_n$). -/
noncomputable def negPHPPolyFormulaSet (p n : ℕ) :
    Finset (ModPFormula p (Fin (n + 1) × Fin n)) :=
  let _ := Classical.decEq (ModPFormula p (Fin (n + 1) × Fin n))
  (negPHP p n).image (polyToModPFormula p)

/-- Definitional expansion of `negPHPPolyFormulaSet`. -/
lemma negPHPPolyFormulaSet_def (p n : ℕ) :
    negPHPPolyFormulaSet p n =
      let _ := Classical.decEq (ModPFormula p (Fin (n + 1) × Fin n))
      (negPHP p n).image (polyToModPFormula p) := rfl

private lemma singleton_var_support {α : Type*} (u : α) :
    (Finsupp.single u 1 : α →₀ ℕ).support = {u} := by ext x; simp

private lemma pair_var_support {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v) :
    (Finsupp.single u 1 + Finsupp.single v 1 : α →₀ ℕ).support = {u, v} := by
  ext x; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : u = x; · exact Or.inl h1.symm
    · by_cases h2 : v = x; · exact Or.inr h2.symm
      · simp [h1, h2] at hx
  · rintro (rfl | rfl) <;> simp [huv, huv.symm]

private lemma canonicalFinsetList_singleton {α : Type*} (x : α) :
    canonicalFinsetList ({x} : Finset α) = [x] := by
  have hnd := canonicalFinsetList_nodup ({x} : Finset α)
  have hmem : ∀ y, y ∈ canonicalFinsetList ({x} : Finset α) ↔ y = x := fun y ↦ by simp
  match h : canonicalFinsetList ({x} : Finset α) with
  | [] => exact False.elim (by simpa [h] using (hmem x).mpr rfl)
  | [a] => obtain rfl : a = x := (hmem a).mp (by rw [h]; simp); rfl
  | a :: b :: t =>
    exfalso; have ha : a = x := (hmem a).mp (by rw [h]; simp)
    have hb : b = x := (hmem b).mp (by rw [h]; simp)
    rw [h, List.nodup_cons] at hnd; exact hnd.1 (by simp [ha, hb])

private lemma canonicalFinsetList_pair {α : Type*} [DecidableEq α] {u v : α} (huv : u ≠ v) :
    canonicalFinsetList ({u, v} : Finset α) = [u, v] ∨
      canonicalFinsetList ({u, v} : Finset α) = [v, u] := by
  have hlen : (canonicalFinsetList ({u, v} : Finset α)).length = 2 := by
    rw [length_canonicalFinsetList, Finset.card_pair huv]
  have hnd := canonicalFinsetList_nodup ({u, v} : Finset α)
  have hmem : ∀ y, y ∈ canonicalFinsetList ({u, v} : Finset α) ↔ y = u ∨ y = v := fun y ↦ by simp
  match h : canonicalFinsetList ({u, v} : Finset α) with
  | [a, b] =>
    rw [h, List.nodup_cons] at hnd
    have hab : a ≠ b := fun hEq ↦ hnd.1 (by simp [hEq])
    have ha := (hmem a).mp (by rw [h]; simp); have hb := (hmem b).mp (by rw [h]; simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hab rfl)
  | [] | [_] | _ :: _ :: _ :: _ => simp [h] at hlen

private lemma polyToModPFormula_pair {p n : ℕ} [Fact p.Prime]
    {u v : Fin (n + 1) × Fin n} (huv : u ≠ v) :
    polyToModPFormula p (MvPolynomial.X u * MvPolynomial.X v) =
      ModPFormula.mod 0 [(ModPFormula.var u).and (ModPFormula.var v)] ∨
    polyToModPFormula p (MvPolynomial.X u * MvPolynomial.X v) =
      ModPFormula.mod 0 [(ModPFormula.var v).and (ModPFormula.var u)] := by
  let m : (Fin (n + 1) × Fin n) →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have hf : (MvPolynomial.X u * MvPolynomial.X v :
      MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) = MvPolynomial.monomial m 1 := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, m]
  have hsupp : (MvPolynomial.monomial m (1 : ZMod p)).support = {m} := by
    rw [MvPolynomial.support_monomial]; simp
  rw [polyToModPFormula_def, hf, hsupp, canonicalFinsetList_singleton, List.flatMap_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, ZMod.val_one, List.replicate_one,
    monomialToAnd_def, pair_var_support huv]
  rcases canonicalFinsetList_pair huv with h | h <;> [left; right] <;> (rw [h]; simp)

private lemma polyToModPFormula_bool {p n : ℕ} [Fact p.Prime]
    (v : Fin (n + 1) × Fin n) :
    polyToModPFormula p (MvPolynomial.X v ^ 2 - MvPolynomial.X v :
      MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) =
      ModPFormula.mod 0 (List.replicate p (.var v)) := by
  let f : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) := MvPolynomial.X v ^ 2 - MvPolynomial.X v
  let m₁ : (Fin (n + 1) × Fin n) →₀ ℕ := Finsupp.single v 1
  let m₂ : (Fin (n + 1) × Fin n) →₀ ℕ := Finsupp.single v 2
  have hmne : m₂ ≠ m₁ := fun h ↦ by have := congrArg (· v) h; simp [m₁, m₂] at this
  have hfeq : f = MvPolynomial.monomial m₂ 1 + MvPolynomial.monomial m₁ (-1) := by
    dsimp [f, m₁, m₂]
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, sub_eq_add_neg,
      ← map_neg (MvPolynomial.monomial (Finsupp.single v 1))]
    have hadd : Finsupp.single v 1 + Finsupp.single v 1 = Finsupp.single v 2 := by
      rw [← Finsupp.single_add]
    rw [hadd]
  have hc2 : f.coeff m₂ = 1 := by
    rw [hfeq, AddMonoidAlgebra.coeff_add]; simp [MvPolynomial.coeff_monomial, hmne.symm]
  have hc1 : f.coeff m₁ = -1 := by
    rw [hfeq, AddMonoidAlgebra.coeff_add]; simp [MvPolynomial.coeff_monomial, hmne]
  have hsupp : f.support = {m₂, m₁} := by
    classical
    ext m
    rw [MvPolynomial.mem_support_iff, hfeq, AddMonoidAlgebra.coeff_add]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h2 : m₂ = m
    · subst h2; simp [hmne.symm]
    · by_cases h1 : m₁ = m
      · subst h1; simp [h2]
      · simp only [map_neg, AddMonoidAlgebra.coeff_neg, Finsupp.coe_add, Finsupp.coe_neg,
          Pi.add_apply, MvPolynomial.coeff_monomial, Pi.neg_apply, ne_eq]
        rw [ite_eq_right (fun h ↦ h2 h), ite_eq_right (fun h ↦ h1 h)]
        simp [Ne.symm h2, Ne.symm h1]
  have hm₂_and : monomialToAnd p m₂ = .var v := by
    have hs : m₂.support = {v} := by ext w; simp [m₂]
    rw [monomialToAnd_def, hs, canonicalFinsetList_singleton]; simp
  have hm₁_and : monomialToAnd p m₁ = .var v := by
    rw [monomialToAnd_def, singleton_var_support v, canonicalFinsetList_singleton]; simp
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).pos
  have hvneg : (-1 : ZMod p).val = p - 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := p.Prime)).ne_zero
    exact ZMod.val_neg_one q
  rw [polyToModPFormula_def]
  change ModPFormula.mod 0 ((canonicalFinsetList f.support).flatMap _) = _
  rw [hsupp]
  classical
  rcases canonicalFinsetList_pair hmne with h | h <;> rw [h] <;>
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm₂_and, hm₁_and,
      ← List.replicate_add]
    rw [hc2, hc1, ZMod.val_one, hvneg]
    congr 2; omega

private lemma pigeonPoly_structure {p n : ℕ} [Fact p.Prime] (i : Fin (n + 1)) :
    let f : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) := 1 - ∑ j : Fin n, MvPolynomial.X (i, j)
    let Γ := (canonicalFinsetList f.support).flatMap fun m ↦
      List.replicate (f.coeff m).val (monomialToAnd p m)
    (∀ ψ ∈ Γ, ψ.depth = 0 ∧ ψ.size = 1) ∧
    (∀ ψ ∈ Γ, ψ = .const true ∨
      (isConstTrueFormula ψ = false ∧ ∃ j : Fin n, ψ = .var (i, j))) ∧
    (Γ.countP isConstTrueFormula = 1) ∧
    (∀ j : Fin n, Γ.countP (fun ψ ↦ by
      classical exact decide (ψ = .const true ∨ ψ = .var (i, j))) = p) ∧
    Γ.length ≤ p * (n + 1) := by
  classical
  intro f Γ
  have hm_ne : ∀ j : Fin n, (0 : (Fin (n + 1) × Fin n) →₀ ℕ) ≠ Finsupp.single (i, j) 1 :=
    fun j h ↦ by have := congrArg (· (i, j)) h; simp at this
  have hsingle_inj : ∀ j₁ j₂ : Fin n,
      Finsupp.single (i, j₁) (1 : ℕ) = Finsupp.single (i, j₂) 1 → j₁ = j₂ := fun j₁ j₂ h ↦ by
    have := congrArg (· (i, j₁)) h
    simp only [Finsupp.single_apply, ite_true] at this
    by_contra hne
    have hne' : (i, j₂) ≠ (i, j₁) := fun h' ↦ hne (Prod.ext_iff.mp h').2.symm
    simp [hne'] at this
  have hfeq : f = MvPolynomial.monomial 0 1 +
      ∑ j : Fin n, MvPolynomial.monomial (Finsupp.single (i, j) 1) (-1) := by
    dsimp [f]; rw [sub_eq_add_neg, ← MvPolynomial.C_1, MvPolynomial.C_apply]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.X, ← map_neg (MvPolynomial.monomial (Finsupp.single (i, j) 1))]
  have hcoeff_m : ∀ m : (Fin (n + 1) × Fin n) →₀ ℕ,
      f.coeff m = (if m = 0 then 1 else 0) +
        ∑ j : Fin n, if m = Finsupp.single (i, j) 1 then (-1 : ZMod p) else 0 := fun m ↦ by
    rw [hfeq, AddMonoidAlgebra.coeff_add]
    change (MvPolynomial.monomial 0 (1 : ZMod p)).coeff m +
      (∑ j : Fin n, MvPolynomial.monomial (Finsupp.single (i, j) 1) (-1 : ZMod p)).coeff m = _
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_sum]
    congr 1
    · by_cases h0 : m = 0 <;> simp [h0, eq_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      by_cases hj : m = Finsupp.single (i, j) 1 <;> simp [hj, eq_comm]
  have hcoeff0 : f.coeff 0 = 1 := by rw [hcoeff_m]; simp [hm_ne]
  have hcoeffj : ∀ j : Fin n, f.coeff (Finsupp.single (i, j) 1) = -1 := fun j ↦ by
    rw [hcoeff_m, ite_eq_right (fun h ↦ (hm_ne j).symm h), zero_add, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [ite_eq_right]; exact fun h ↦ hkj (hsingle_inj j k h).symm
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hsupp : ∀ m, m ∈ f.support ↔ m = 0 ∨ ∃ j : Fin n, m = Finsupp.single (i, j) 1 := by
    intro m; rw [MvPolynomial.mem_support_iff]
    constructor
    · intro hne
      by_cases h0 : m = 0; · exact Or.inl h0
      · by_cases hex : ∃ j : Fin n, m = Finsupp.single (i, j) 1; · exact Or.inr hex
        · exfalso; apply hne; rw [hcoeff_m, ite_eq_right h0, zero_add, Finset.sum_eq_zero]
          intro j _; rw [ite_eq_right]; exact fun hm ↦ hex ⟨j, hm⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · rw [hcoeff0]; exact one_ne_zero
      · rw [hcoeffj j]; exact neg_ne_zero.mpr one_ne_zero
  have hm0_and : monomialToAnd p (0 : (Fin (n + 1) × Fin n) →₀ ℕ) = .const true := by
    rw [monomialToAnd_def, Finsupp.support_zero]
    have hnil : canonicalFinsetList (∅ : Finset (Fin (n + 1) × Fin n)) = [] := by
      rw [← List.length_eq_zero_iff, length_canonicalFinsetList, Finset.card_empty]
    rw [hnil]; rfl
  have hmj_and : ∀ j : Fin n, monomialToAnd p (Finsupp.single (i, j) 1) = .var (i, j) := fun j ↦ by
    rw [monomialToAnd_def, singleton_var_support, canonicalFinsetList_singleton]; rfl
  have hpart1 : ∀ ψ ∈ Γ, ψ.depth = 0 ∧ ψ.size = 1 := fun ψ hψ ↦ by
    rcases List.mem_flatMap.mp hψ with ⟨m, hm, hrep⟩
    rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
    rcases (hsupp m).mp (mem_canonicalFinsetList.mp hm) with rfl | ⟨j, rfl⟩
    · simp [hm0_and]
    · simp [hmj_and]
  have hpart2 : ∀ ψ ∈ Γ, ψ = .const true ∨
      (isConstTrueFormula ψ = false ∧ ∃ j : Fin n, ψ = .var (i, j)) := fun ψ hψ ↦ by
    rcases List.mem_flatMap.mp hψ with ⟨m, hm, hrep⟩
    rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
    rcases (hsupp m).mp (mem_canonicalFinsetList.mp hm) with rfl | ⟨j, rfl⟩
    · exact Or.inl hm0_and
    · refine Or.inr ⟨?_, j, hmj_and j⟩; rw [hmj_and j]; rfl
  have hcount_flat : ∀ (L : List ((Fin (n + 1) × Fin n) →₀ ℕ))
      (P : ModPFormula p (Fin (n + 1) × Fin n) → Bool),
      (L.flatMap fun m ↦ List.replicate (f.coeff m).val (monomialToAnd p m)).countP P =
        (L.map fun m ↦ if P (monomialToAnd p m) then (f.coeff m).val else 0).sum := fun L P ↦ by
    induction L with
    | nil => simp
    | cons m L ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons,
        List.countP_replicate]
  have hto : (canonicalFinsetList f.support).toFinset = f.support := by
    ext m; simp [mem_canonicalFinsetList]
  have hv1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have hvneg : (-1 : ZMod p).val = p - 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out (p := p.Prime)).ne_zero
    exact ZMod.val_neg_one q
  have hp1 : 1 ≤ p := (Fact.out (p := p.Prime)).pos
  have h_true_true :
      isConstTrueFormula (.const true : ModPFormula p (Fin (n + 1) × Fin n)) = true := rfl
  have h_true_var : ∀ j : Fin n,
      isConstTrueFormula (.var (i, j) : ModPFormula p (Fin (n + 1) × Fin n)) = false :=
    fun _ ↦ rfl
  have hpart3 : Γ.countP isConstTrueFormula = 1 := by
    dsimp [Γ]; rw [hcount_flat, ← List.sum_toFinset _ (canonicalFinsetList_nodup f.support), hto,
      Finset.sum_eq_single 0]
    · simp [hm0_and, h_true_true, hcoeff0, hv1]
    · intro m hm hm0; rcases (hsupp m).mp hm with rfl | ⟨j, rfl⟩
      · exact False.elim (hm0 rfl)
      · simp [hmj_and j, h_true_var j]
    · intro h0; exact False.elim (h0 ((hsupp 0).mpr (Or.inl rfl)))
  have hpart4 : ∀ j : Fin n,
      Γ.countP (fun ψ ↦ decide (ψ = .const true ∨ ψ = .var (i, j))) = p := fun j ↦ by
    let P : ModPFormula p (Fin (n + 1) × Fin n) → Bool :=
      fun ψ ↦ decide (ψ = .const true ∨ ψ = .var (i, j))
    dsimp [Γ]; change (List.flatMap _ _).countP P = p
    rw [hcount_flat, ← List.sum_toFinset _ (canonicalFinsetList_nodup f.support), hto]
    let m₀ : (Fin (n + 1) × Fin n) →₀ ℕ := 0
    let mj : (Fin (n + 1) × Fin n) →₀ ℕ := Finsupp.single (i, j) 1
    have hmj_er : mj ∈ f.support.erase m₀ :=
      Finset.mem_erase.mpr ⟨(hm_ne j).symm, (hsupp mj).mpr (Or.inr ⟨j, rfl⟩)⟩
    rw [← Finset.add_sum_erase _ _ ((hsupp m₀).mpr (Or.inl rfl)),
      ← Finset.add_sum_erase _ _ hmj_er]
    have hrest : ∑ m ∈ (f.support.erase m₀).erase mj,
        (if P (monomialToAnd p m) then (f.coeff m).val else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      rcases (hsupp m).mp hm.2.2 with rfl | ⟨k, rfl⟩
      · exact False.elim (hm.2.1 rfl)
      · have hkj : k ≠ j := fun h ↦ hm.1 (by subst h; rfl)
        have hP : P (monomialToAnd p (Finsupp.single (i, k) 1)) = false := by
          rw [hmj_and k]; simp [P, hkj]
        simp [hP]
    rw [hrest, add_zero, ite_eq_left (by simp [P, m₀, hm0_and]),
      ite_eq_left (by simp [P, mj, hmj_and]), hcoeff0, hcoeffj j, hv1, hvneg]
    omega
  have hpart5 : Γ.length ≤ p * (n + 1) := by
    have hcard : (canonicalFinsetList f.support).length ≤ n + 1 := by
      rw [length_canonicalFinsetList]
      have hsub : f.support ⊆
          insert 0 (Finset.univ.image fun j : Fin n ↦ Finsupp.single (i, j) 1) := fun m hm ↦ by
        rcases (hsupp m).mp hm with rfl | ⟨j, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans Finset.card_image_le (by simp)) 1))
    rw [← List.countP_true]
    dsimp [Γ]; rw [hcount_flat, ← List.sum_toFinset _ (canonicalFinsetList_nodup f.support), hto]
    have hsum_le : ∑ m ∈ f.support, (if true = true then (f.coeff m).val else 0) ≤
        f.support.card * p := by
      calc ∑ m ∈ f.support, (if true = true then (f.coeff m).val else 0)
          ≤ ∑ _m ∈ f.support, p := Finset.sum_le_sum fun m _ ↦ by
            simp only [ite_true]; exact (ZMod.val_lt _).le
        _ = f.support.card * p := by simp
    rw [← length_canonicalFinsetList f.support] at hsum_le
    rw [Nat.mul_comm]; exact le_trans hsum_le (Nat.mul_le_mul_right p hcard)
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

end PHPPolyStructure

section EquivalenceTheorem

private lemma size_bigOr_vars {p n : ℕ} (i : Fin (n + 1)) :
    (ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (i, j))).size ≤
      2 * n + 2 := by
  have hs : ∀ (l : List (Fin n)),
      (ModPFormula.bigOr (l.map fun j ↦ ModPFormula.var (p := p) (i, j))).size ≤
        2 * l.length + 1 := fun l ↦ by
    induction l with
    | nil => simp
    | cons j l ih =>
      cases l with
      | nil => simp
      | cons k l' => simp only [List.map_cons, ModPFormula.bigOr_cons_cons, ModPFormula.size_or,
          ModPFormula.size_var, List.length_cons] at ih ⊢; omega
  have hr := hs (List.finRange n); rw [List.length_finRange] at hr; omega

private lemma size_bigAnd_le_sum {p : ℕ} {σ : Type*} (l : List (ModPFormula p σ)) {B : ℕ}
    (hB : ∀ φ ∈ l, φ.size ≤ B) : (ModPFormula.bigAnd l).size ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    cases l with
    | nil => simp; have := hB φ (by simp); omega
    | cons ψ l' =>
      have := hB φ (by simp)
      have ih' := ih fun χ hχ ↦ hB χ (List.mem_cons_of_mem _ hχ)
      simp only [ModPFormula.bigAnd_cons_cons, ModPFormula.size_and, List.length_cons] at ih' ⊢
      nlinarith

private lemma length_flatMap_le_of_forall {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

private lemma length_phpColPairs_le {p n : ℕ} :
    (phpColPairs (p := p) (n := n)).length ≤ (n + 1) ^ 2 * n := by
  simp only [phpColPairs_def]
  calc _ ≤ (n + 1) * ((n + 1) * n) := by
          refine le_trans (length_flatMap_le_of_forall _ _ ((n + 1) * n) fun _ _ ↦ ?_)
            (by simp [List.length_finRange])
          refine le_trans (length_flatMap_le_of_forall _ _ n fun _ _ ↦ ?_)
            (by simp [List.length_finRange])
          split_ifs <;> simp [List.length_finRange]
    _ = (n + 1) ^ 2 * n := by ring

private lemma length_phpRowPairs_le {p n : ℕ} :
    (phpRowPairs (p := p) (n := n)).length ≤ (n + 1) * n ^ 2 := by
  simp only [phpRowPairs_def]
  calc _ ≤ (n + 1) * (n * n) := by
          refine le_trans (length_flatMap_le_of_forall _ _ (n * n) fun _ _ ↦ ?_)
            (by simp [List.length_finRange])
          refine le_trans (length_flatMap_le_of_forall _ _ n fun _ _ ↦ ?_)
            (by simp [List.length_finRange])
          refine le_trans (length_flatMap_le_of_forall _ _ 1 fun _ _ ↦ ?_)
            (by simp [List.length_finRange])
          split_ifs <;> simp
    _ = (n + 1) * n ^ 2 := by ring

private lemma size_negPHPFormula_le {p n : ℕ} :
    (negPHPFormula p n).size ≤ 12 * (n + 2) ^ 3 := by
  have h1 : (ModPFormula.bigAnd ((List.finRange (n + 1)).map fun i ↦
      ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (i, j)))).size ≤
      (n + 1) * (2 * n + 3) + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 2 * n + 2) _ fun ψ hψ ↦ ?_)
      (by simp [List.length_finRange])
    rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩; exact size_bigOr_vars (p := p) i
  have h2 : (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) ^ 2 * n * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun ψ hψ ↦ ?_) ?_
    · rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      simp only [phpColPairs_def, List.mem_flatMap] at hχ
      rcases hχ with ⟨i₁, _, i₂, _, hχ⟩; split_ifs at hχ; · simp at hχ
      rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩; simp
    · simp only [List.length_map]; have := length_phpColPairs_le (p := p) (n := n); nlinarith
  have h3 : (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) * n ^ 2 * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun ψ hψ ↦ ?_) ?_
    · rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      simp only [phpRowPairs_def, List.mem_flatMap] at hχ
      rcases hχ with ⟨i, _, j₁, _, j₂, _, hχ⟩; split_ifs at hχ
      · simp at hχ
      · simp only [List.mem_singleton] at hχ; subst hχ; simp
    · simp only [List.length_map]; have := length_phpRowPairs_le (p := p) (n := n); nlinarith
  have hsum : (negPHPFormula p n).size =
      (ModPFormula.bigAnd ((List.finRange (n + 1)).map fun i ↦
        ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (i, j)))).size +
      ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size +
        (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size + 1) + 1 :=
    rfl
  have ha : (n + 1) * (2 * n + 3) + 1 ≤ 2 * (n + 2) ^ 3 := by
    nlinarith [pow_two (n + 2), pow_three (n + 2)]
  have hb : (n + 1) ^ 2 * n * 5 + 1 ≤ 5 * (n + 2) ^ 3 := by
    nlinarith [pow_two (n + 2), pow_three (n + 2)]
  have hc : (n + 1) * n ^ 2 * 5 + 1 ≤ 5 * (n + 2) ^ 3 := by
    nlinarith [pow_two (n + 2), pow_three (n + 2)]
  omega

/-- First half of the pigeonhole Frege equivalence: `negPHPFormula p n` is derivable from
`negPHPPolyFormulaSet p n` in `demorganFrege` at alternating depth `≤ 7` with syntactic proof size
polynomial in `n` (specifically `≤ 100 * (p + 2)^2 * (n + 2)^6`). -/
theorem exists_proof_negPHPFormula_of_poly (p n : ℕ) [Fact p.Prime] :
    ∃ π : ModPFregeProof demorganFrege p (negPHPPolyFormulaSet p n) 7,
      π.Proves (negPHPFormula p n) ∧ π.size ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
  classical
  let H := negPHPPolyFormulaSet p n
  have hneg_pair : ∀ (u v : Fin (n + 1) × Fin n)
      (hpoly : (MvPolynomial.X u * MvPolynomial.X v :
        MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) ∈ negPHP p n) (huv : u ≠ v),
      DerivAt p H 7 (((ModPFormula.var u).and (ModPFormula.var v)).neg) 90 := by
    intro u v hpoly huv
    let f : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) := MvPolynomial.X u * MvPolynomial.X v
    have hmem : polyToModPFormula p f ∈ H := by
      rw [show H = negPHPPolyFormulaSet p n from rfl, negPHPPolyFormulaSet_def]
      exact Finset.mem_image_of_mem _ hpoly
    have hhyp : DerivAt p H 7 (polyToModPFormula p f) (polyToModPFormula p f).size :=
      .hyp hmem (le_trans (depth_polyToModPFormula_le p f) (by decide))
    rcases polyToModPFormula_pair (p := p) huv with heq | heq
    · rw [heq] at hhyp
      refine .mono (deriv_neg_of_mod0_singleton (by simp) hhyp) ?_; simp
    · rw [heq] at hhyp
      have hneg := deriv_neg_of_mod0_singleton (by simp) hhyp
      have hcomm : DerivAt p H 7 (((ModPFormula.var u).and (ModPFormula.var v)).neg) _ :=
        deriv_rule1 20 (by decide) (mkRho4 (.var v) (.var u) (.var u) (.var u)) hneg rfl
          (rfl : ((ModPFormula.var u).and (ModPFormula.var v)).neg = _) (by simp)
      refine .mono hcomm ?_; simp
  let rowOr : Fin (n + 1) → ModPFormula p (Fin (n + 1) × Fin n) := fun i ↦
    ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (i, j))
  have hrowOr_depth : ∀ i, (rowOr i).depth ≤ 2 := fun i ↦
    le_trans (ModPFormula.depth_bigOr_le (d := 0) fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; simp) (by decide)
  have hrow_deriv : ∀ i : Fin (n + 1),
      DerivAt p H 7 (rowOr i) (20 * (p + 2) ^ 2 * (n + 2) ^ 3) := fun i ↦ by
    let f : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p) := 1 - ∑ j : Fin n, MvPolynomial.X (i, j)
    let Γ := (canonicalFinsetList f.support).flatMap fun m ↦
      List.replicate (f.coeff m).val (monomialToAnd p m)
    have hfmem : f ∈ negPHP p n := by
      change phpPigeonPoly i ∈ negPHP p n
      rw [negPHP_def]; exact phpPigeonPoly_mem_negPHPRing i
    have hmem_f : ModPFormula.mod 0 Γ ∈ H := by
      rw [show H = negPHPPolyFormulaSet p n from rfl, negPHPPolyFormulaSet_def]
      exact Finset.mem_image_of_mem _ hfmem
    have hmod_hyp : DerivAt p H 7 (ModPFormula.mod 0 Γ) (ModPFormula.mod 0 Γ).size :=
      .hyp hmem_f (le_trans (depth_polyToModPFormula_le p f) (by decide))
    rcases pigeonPoly_structure (p := p) i with ⟨hΓ, hstep_raw, hcntT, _, hlen⟩
    have himp : ∀ ψ ∈ Γ, ψ = .const true ∨
        (isConstTrueFormula ψ = false ∧ DerivAt p H 7 (ψ.neg.or (rowOr i)) (8 * (n + 2) ^ 2)) := by
      intro ψ hψ; rcases hstep_raw ψ hψ with rfl | ⟨hnt, j, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨hnt, ?_⟩
        have hd_mem := deriv_mem_imp_bigOr (H := H) (ℓ := 7)
          ((List.finRange n).map fun j ↦ ModPFormula.var (i, j))
          (fun χ hχ ↦ by rcases List.mem_map.mp hχ with ⟨k, _, rfl⟩; simp)
          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        refine .mono hd_mem ?_
        simp only [List.length_map, List.length_finRange, ModPFormula.size_var]
        have := size_bigOr_vars (p := p) i; nlinarith
    have hne_cnt : (0 : ZMod p) ≠ ((Γ.countP isConstTrueFormula : ℕ) : ZMod p) := by
      rw [hcntT]; simp
    have hback := deriv_mod_backward_list
      (Nat.add_le_add_right (hrowOr_depth i) 1 |>.trans (by decide)) (by decide) Γ hΓ himp 0 hne_cnt
    have hmp : DerivAt p H 7 (rowOr i) _ :=
      .rule2 2 (by decide) (mkRho4 (ModPFormula.mod 0 Γ) (rowOr i) (rowOr i) (rowOr i))
        hmod_hyp hback rfl (rfl : rowOr i = _) (le_trans (hrowOr_depth i) (by decide))
    refine .mono hmp ?_
    have hmod_sz : (ModPFormula.mod 0 Γ).size = Γ.length + 1 := by
      rw [ModPFormula.size_mod, sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]
    have hros := size_bigOr_vars (p := p) i
    rw [hmod_sz]
    calc Γ.length + 1 + ((Γ.length + 2) * (8 * (n + 2) ^ 2 + 12 * Γ.length +
          4 * (rowOr i).size + 45)) + (rowOr i).size
        ≤ p * (n + 1) + 1 + ((p * (n + 1) + 2) * (8 * (n + 2) ^ 2 + 12 * (p * (n + 1)) +
          4 * (2 * n + 2) + 45)) + (2 * n + 2) := by gcongr
      _ ≤ 20 * (p + 2) ^ 2 * (n + 2) ^ 3 := by
          have hp : p * (n + 1) + 2 ≤ (p + 2) * (n + 2) := by nlinarith
          have h1 : p * (n + 1) ≤ (p + 2) * (n + 2) := by nlinarith
          have h2 : 8 * (n + 2) ^ 2 + 12 * (p * (n + 1)) + 4 * (2 * n + 2) + 45 ≤
              18 * (p + 2) * (n + 2) ^ 2 := by
            have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
            have hn2 : 2 ≤ n + 2 := by omega
            have hpn2 : p * (n + 1) ≤ (p + 2) * (n + 2) ^ 2 := by nlinarith [pow_two (n + 2)]
            nlinarith [pow_two (n + 2), pow_two (p + 2)]
          calc p * (n + 1) + 1 + ((p * (n + 1) + 2) * (8 * (n + 2) ^ 2 + 12 * (p * (n + 1)) +
                4 * (2 * n + 2) + 45)) + (2 * n + 2)
              ≤ (p + 2) * (n + 2) + 1 + ((p + 2) * (n + 2)) * (18 * (p + 2) * (n + 2) ^ 2) +
                2 * (n + 2) := by gcongr; omega
            _ ≤ 20 * (p + 2) ^ 2 * (n + 2) ^ 3 := by
                nlinarith [pow_two (n + 2), pow_three (n + 2), pow_two (p + 2)]
  have hd_hasHole := deriv_bigAnd_intro (ℓ := 7) ((List.finRange (n + 1)).map rowOr)
    (fun φ hφ ↦ by
      rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
      exact Nat.add_le_add_right (hrowOr_depth i) 1 |>.trans (by decide))
    (fun φ hφ ↦ by rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩; exact hrow_deriv i)
  have hcol_mem : ∀ φ ∈ phpColPairs.map (ModPFormula.neg (p := p)),
      φ.depth ≤ 3 ∧ φ.size ≤ 4 ∧ DerivAt p H 7 φ 90 := fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp only [phpColPairs_def, List.mem_flatMap] at hψ
    rcases hψ with ⟨i₁, _, i₂, _, hψ⟩; split_ifs at hψ with hEq
    · simp at hψ
    · rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      have hpoly : (MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j) :
          MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) ∈ negPHP p n := by
        rw [negPHP_def, ← phpColPoly_def]; exact phpColPoly_mem_negPHPRing hEq j
      exact ⟨by simp, by simp, hneg_pair (i₁, j) (i₂, j) hpoly (fun h ↦ hEq (Prod.ext_iff.mp h).1)⟩
  have hrow_mem : ∀ φ ∈ phpRowPairs.map (ModPFormula.neg (p := p)),
      φ.depth ≤ 3 ∧ φ.size ≤ 4 ∧ DerivAt p H 7 φ 90 := fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp only [phpRowPairs_def, List.mem_flatMap] at hψ
    rcases hψ with ⟨i, _, j₁, _, j₂, _, hψ⟩; split_ifs at hψ with hEq
    · simp at hψ
    · simp only [List.mem_singleton] at hψ; subst hψ
      have hpoly : (MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂) :
          MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) ∈ negPHP p n := by
        rw [negPHP_def, ← phpRowPoly_def]; exact phpRowPoly_mem_negPHPRing i hEq
      exact ⟨by simp, by simp, hneg_pair (i, j₁) (i, j₂) hpoly (fun h ↦ hEq (Prod.ext_iff.mp h).2)⟩
  have hd_col := deriv_bigAnd_intro (phpColPairs.map (ModPFormula.neg (p := p)))
    (fun φ h ↦ Nat.add_le_add_right (hcol_mem φ h).1 1 |>.trans (by decide))
    (fun φ h ↦ (hcol_mem φ h).2.2)
  have hd_row := deriv_bigAnd_intro (phpRowPairs.map (ModPFormula.neg (p := p)))
    (fun φ h ↦ Nat.add_le_add_right (hrow_mem φ h).1 1 |>.trans (by decide))
    (fun φ h ↦ (hrow_mem φ h).2.2)
  have hd_and2 := deriv_and_intro hd_col hd_row (by
    simp only [ModPFormula.depth_and]
    exact Nat.succ_le_succ (max_le
      (ModPFormula.andSubdepth_bigAnd_le fun φ h ↦ le_trans (ModPFormula.andSubdepth_le_depth _)
        (le_trans (hcol_mem φ h).1 (by decide)))
      (ModPFormula.andSubdepth_bigAnd_le fun φ h ↦ le_trans (ModPFormula.andSubdepth_le_depth _)
        (le_trans (hrow_mem φ h).1 (by decide)))))
  have hd_full := deriv_and_intro hd_hasHole hd_and2
    (le_trans (depth_negPHPFormula_le p n) (by decide))
  have hs_has : (ModPFormula.bigAnd ((List.finRange (n + 1)).map rowOr)).size ≤
      (n + 1) * (2 * n + 3) + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 2 * n + 2) _ fun φ hφ ↦ ?_)
      (by simp [List.length_finRange])
    rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩; exact size_bigOr_vars (p := p) i
  have hs_col : (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) ^ 2 * n * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun φ h ↦ (hcol_mem φ h).2.1) ?_
    simp only [List.length_map]; have := length_phpColPairs_le (p := p) (n := n); nlinarith
  have hs_row : (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) * n ^ 2 * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun φ h ↦ (hrow_mem φ h).2.1) ?_
    simp only [List.length_map]; have := length_phpRowPairs_le (p := p) (n := n); nlinarith
  have hp2 : 1 ≤ (p + 2) ^ 2 := by nlinarith [show 0 ≤ p from Nat.zero_le _]
  have hcl := length_phpColPairs_le (p := p) (n := n)
  have hrl := length_phpRowPairs_le (p := p) (n := n)
  have hb1 : (n + 1 + 1) * (20 * (p + 2) ^ 2 * (n + 2) ^ 3 +
      ((n + 1) * (2 * n + 3) + 1) + 1) ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 4 := by
    have hsm : (n + 1) * (2 * n + 3) + 2 ≤ 5 * (p + 2) ^ 2 * (n + 2) ^ 3 := by
      calc (n + 1) * (2 * n + 3) + 2 ≤ 5 * 1 * (n + 2) ^ 3 := by
            nlinarith [pow_two (n + 2), pow_three (n + 2)]
        _ ≤ 5 * (p + 2) ^ 2 * (n + 2) ^ 3 := by gcongr
    calc (n + 1 + 1) * (20 * (p + 2) ^ 2 * (n + 2) ^ 3 + ((n + 1) * (2 * n + 3) + 1) + 1)
        ≤ (n + 2) * (20 * (p + 2) ^ 2 * (n + 2) ^ 3 + 5 * (p + 2) ^ 2 * (n + 2) ^ 3) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 25 * (p + 2) ^ 2 * (n + 2) ^ 4 := by ring
  have hb2 : (phpColPairs (p := p) (n := n).length + 1) *
      (90 + ((n + 1) ^ 2 * n * 5 + 1) + 1) ≤ 12 * (n + 2) ^ 6 := by
    have h1 : phpColPairs (p := p) (n := n).length + 1 ≤ (n + 2) ^ 3 := by
      nlinarith [pow_two (n + 2), pow_three (n + 2)]
    have h2 : 90 + ((n + 1) ^ 2 * n * 5 + 1) + 1 ≤ 12 * (n + 2) ^ 3 := by
      nlinarith [pow_two (n + 2), pow_three (n + 2)]
    calc _ ≤ (n + 2) ^ 3 * (12 * (n + 2) ^ 3) := Nat.mul_le_mul h1 h2
      _ = 12 * (n + 2) ^ 6 := by ring
  have hb3 : (phpRowPairs (p := p) (n := n).length + 1) *
      (90 + ((n + 1) * n ^ 2 * 5 + 1) + 1) ≤ 12 * (n + 2) ^ 6 := by
    have h1 : phpRowPairs (p := p) (n := n).length + 1 ≤ (n + 2) ^ 3 := by
      nlinarith [pow_two (n + 2), pow_three (n + 2)]
    have h2 : 90 + ((n + 1) * n ^ 2 * 5 + 1) + 1 ≤ 12 * (n + 2) ^ 3 := by
      nlinarith [pow_two (n + 2), pow_three (n + 2)]
    calc _ ≤ (n + 2) ^ 3 * (12 * (n + 2) ^ 3) := Nat.mul_le_mul h1 h2
      _ = 12 * (n + 2) ^ 6 := by ring
  have hfin : DerivAt p H 7 (negPHPFormula p n) (100 * (p + 2) ^ 2 * (n + 2) ^ 6) := by
    refine .mono hd_full ?_
    have h_has_term : (((List.finRange (n + 1)).map rowOr).length + 1) *
        (20 * (p + 2) ^ 2 * (n + 2) ^ 3 +
          (ModPFormula.bigAnd ((List.finRange (n + 1)).map rowOr)).size + 1) ≤
        25 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
      simp only [List.length_map, List.length_finRange]
      have hpow4 : (n + 2) ^ 4 ≤ (n + 2) ^ 6 := by
        calc (n + 2) ^ 4 = (n + 2) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (n + 2) ^ 4 * (n + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (n + 2) ^ 6 := by ring
      calc (n + 1 + 1) * (20 * (p + 2) ^ 2 * (n + 2) ^ 3 +
            (ModPFormula.bigAnd ((List.finRange (n + 1)).map rowOr)).size + 1)
          ≤ (n + 1 + 1) * (20 * (p + 2) ^ 2 * (n + 2) ^ 3 +
              ((n + 1) * (2 * n + 3) + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 4 := hb1
        _ ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 6 := Nat.mul_le_mul_left _ hpow4
    have h_col_term : (((phpColPairs (p := p) (n := n)).map ModPFormula.neg).length + 1) *
        (90 + (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size + 1) ≤
        12 * (n + 2) ^ 6 := by
      simp only [List.length_map]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb2
    have h_row_term : (((phpRowPairs (p := p) (n := n)).map ModPFormula.neg).length + 1) *
        (90 + (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size + 1) ≤
        12 * (n + 2) ^ 6 := by
      simp only [List.length_map]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb3
    have h_and_sz : ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
        (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size ≤
        10 * (n + 2) ^ 6 := by
      rw [ModPFormula.size_and]
      have : (n + 1) ^ 2 * n * 5 + 1 + ((n + 1) * n ^ 2 * 5 + 1) + 1 ≤ 10 * (n + 2) ^ 6 := by
        nlinarith [pow_two (n + 2), pow_three (n + 2), pow_succ (n + 2) 5]
      omega
    have h_neg_sz : (negPHPFormula p n).size ≤ 5 * (n + 2) ^ 6 := by
      have h5 : 12 ≤ 5 * (n + 2) ^ 3 :=
        le_trans (by decide : 12 ≤ 5 * 2 ^ 3)
          (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 3))
      calc (negPHPFormula p n).size ≤ 12 * (n + 2) ^ 3 := size_negPHPFormula_le
        _ ≤ (5 * (n + 2) ^ 3) * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h5
        _ = 5 * (n + 2) ^ 6 := by ring
    have h_39 : 39 * (n + 2) ^ 6 ≤ 39 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
      calc 39 * (n + 2) ^ 6 = 39 * 1 * (n + 2) ^ 6 := by ring
        _ ≤ 39 * (p + 2) ^ 2 * (n + 2) ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 39 hp2)
    calc _ ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 6 +
          (12 * (n + 2) ^ 6 + 12 * (n + 2) ^ 6 + 10 * (n + 2) ^ 6) + 5 * (n + 2) ^ 6 :=
          Nat.add_le_add (Nat.add_le_add h_has_term
            (Nat.add_le_add (Nat.add_le_add h_col_term h_row_term) h_and_sz)) h_neg_sz
      _ = 25 * (p + 2) ^ 2 * (n + 2) ^ 6 + 39 * (n + 2) ^ 6 := by ring
      _ ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 6 + 39 * (p + 2) ^ 2 * (n + 2) ^ 6 :=
          Nat.add_le_add_left h_39 _
      _ ≤ 25 * (p + 2) ^ 2 * (n + 2) ^ 6 + 39 * (p + 2) ^ 2 * (n + 2) ^ 6 +
            36 * (p + 2) ^ 2 * (n + 2) ^ 6 := Nat.le_add_right _ _
      _ = 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by ring
  exact hfin.toProof

private lemma size_hasHole_le (p n : ℕ) :
    (ModPFormula.bigAnd ((List.finRange (n + 1)).map fun k ↦
      ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (k, j)))).size ≤
      2 * (n + 2) ^ 3 := by
  refine le_trans (size_bigAnd_le_sum (B := 2 * n + 2) _ fun ψ hψ ↦ ?_) ?_
  · rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩; exact size_bigOr_vars (p := p) k
  · simp only [List.length_map, List.length_finRange]
    calc (n + 1) * (2 * n + 2 + 1) + 1
        ≤ (n + 2) * (2 * (n + 2)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
      _ = 2 * (n + 2) ^ 2 + 1 := by ring
      _ ≤ 2 * (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]

/-- Second half of the pigeonhole Frege equivalence: every formula in `negPHPPolyFormulaSet p n`
is derivable from `{negPHPFormula p n}` in `demorganFrege` at alternating depth `≤ 7` with
syntactic proof size polynomial in `n` (specifically `≤ 100 * (p + 2)^2 * (n + 2)^8`). -/
theorem exists_proof_poly_of_negPHPFormula (p n : ℕ) [Fact p.Prime]
    {φ : ModPFormula p (Fin (n + 1) × Fin n)} (hφ : φ ∈ negPHPPolyFormulaSet p n) :
    ∃ π : ModPFregeProof demorganFrege p {negPHPFormula p n} 7,
      π.Proves φ ∧ π.size ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8 := by
  classical
  let H : Finset (ModPFormula p (Fin (n + 1) × Fin n)) := {negPHPFormula p n}
  have hneg_php : DerivAt p H 7 (negPHPFormula p n) (negPHPFormula p n).size :=
    .hyp (Finset.mem_singleton_self _) (le_trans (depth_negPHPFormula_le p n) (by decide))
  have hs_neg : (negPHPFormula p n).size ≤ 12 * (n + 2) ^ 3 := size_negPHPFormula_le
  have hd_hasHole : (ModPFormula.bigAnd ((List.finRange (n + 1)).map fun i ↦
      ModPFormula.bigOr ((List.finRange n).map fun j ↦
        ModPFormula.var (p := p) (i, j)))).depth ≤ 2 :=
    ModPFormula.depth_bigAnd_le (d := 1) fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      exact ModPFormula.depth_bigOr_le
        (l := (List.finRange n).map fun j ↦ ModPFormula.var (p := p) (i, j)) (d := 0) fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩; simp only [ModPFormula.depth_var, le_refl]
  have hd_and2 : ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
      (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).depth ≤ 3 := by
    simp only [ModPFormula.depth_and]
    exact Nat.succ_le_succ (max_le
      (ModPFormula.andSubdepth_bigAnd_le fun ψ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; simp [depth_phpColPairs_eq hχ])
      (ModPFormula.andSubdepth_bigAnd_le fun ψ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; simp [depth_phpRowPairs_eq hχ]))
  have hhasHole := deriv_and_left hneg_php (le_trans hd_hasHole (by decide))
  have hand2 := deriv_and_right hneg_php (le_trans hd_and2 (by decide))
  have hcolFree := deriv_and_left hand2
    (le_trans (ModPFormula.depth_bigAnd_le (d := 2) (l := (phpColPairs (p := p) (n := n)).map
      ModPFormula.neg) fun ψ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; simp [depth_phpColPairs_eq hχ]) (by decide))
  have hrowFree := deriv_and_right hand2
    (le_trans (ModPFormula.depth_bigAnd_le (d := 2) (l := (phpRowPairs (p := p) (n := n)).map
      ModPFormula.neg) fun ψ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; simp [depth_phpRowPairs_eq hχ]) (by decide))
  have hp4 : 4 ≤ (p + 2) ^ 2 :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
  have hp1 : 1 ≤ (p + 2) ^ 2 := le_trans (by decide : 1 ≤ 4) hp4
  have hn8 : 8 ≤ (n + 2) ^ 3 :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
  have hpow36 : (n + 2) ^ 3 ≤ (n + 2) ^ 6 := by
    calc (n + 2) ^ 3 = (n + 2) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (n + 2) ^ 3 * (n + 2) ^ 3 := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 2) ^ 6 := by ring
  have hs_col : (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) ^ 2 * n * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun ψ h ↦ ?_) ?_
    · rcases List.mem_map.mp h with ⟨χ, hχ, rfl⟩
      simp only [phpColPairs_def, List.mem_flatMap] at hχ
      rcases hχ with ⟨i₁, _, i₂, _, hχ⟩; split_ifs at hχ with hEq
      · simp at hχ
      · rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩; simp
    · simp only [List.length_map]; have := length_phpColPairs_le (p := p) (n := n); nlinarith
  have hs_row : (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
      (n + 1) * n ^ 2 * 5 + 1 := by
    refine le_trans (size_bigAnd_le_sum (B := 4) _ fun ψ h ↦ ?_) ?_
    · rcases List.mem_map.mp h with ⟨χ, hχ, rfl⟩
      simp only [phpRowPairs_def, List.mem_flatMap] at hχ
      rcases hχ with ⟨i, _, j₁, _, j₂, _, hχ⟩; split_ifs at hχ with hEq
      · simp at hχ
      · simp only [List.mem_singleton] at hχ; subst hχ; simp
    · simp only [List.length_map]; have := length_phpRowPairs_le (p := p) (n := n); nlinarith
  have hs_and2 : ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
      (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size ≤
      (n + 1) ^ 2 * n * 5 + 1 + ((n + 1) * n ^ 2 * 5 + 1) + 1 := by
    rw [ModPFormula.size_and]; omega
  rw [negPHPPolyFormulaSet_def] at hφ
  rcases Finset.mem_image.mp hφ with ⟨f, hf, rfl⟩
  rw [negPHP_def, mem_negPHPRing_iff] at hf
  rcases hf with ⟨i₁, i₂, j, ht, rfl⟩ | ⟨i, j₁, j₂, ht, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · rw [phpColPoly_def]
    have hmem : ((ModPFormula.var (p := p) (i₁, j)).and (ModPFormula.var (i₂, j))).neg ∈
        (phpColPairs (p := p) (n := n)).map ModPFormula.neg := by
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      simp only [phpColPairs_def, List.mem_flatMap]
      exact ⟨i₁, List.mem_finRange _, i₂, List.mem_finRange _, by simp [ht, List.mem_finRange]⟩
    have hneg_uv := deriv_bigAnd_elim (fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      simp [depth_phpColPairs_eq hχ]) hcolFree hmem
    have huv : (i₁, j) ≠ (i₂, j) := fun h ↦ ht (Prod.ext_iff.mp h).1
    have hcl := length_phpColPairs_le (p := p) (n := n)
    have hrl := length_phpRowPairs_le (p := p) (n := n)
    have hpair_sz : (negPHPFormula p n).size +
        ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size +
        (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size +
        (phpColPairs (p := p) (n := n)).length *
          (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size +
        65 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
      have h1 : (n + 1) ^ 2 * n ≤ (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]
      have h2 : (n + 1) * n ^ 2 ≤ (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]
      have h3 : (n + 2) ^ 3 * ((n + 2) ^ 3 * 5 + 1) ≤ 6 * (n + 2) ^ 6 := by
        calc (n + 2) ^ 3 * ((n + 2) ^ 3 * 5 + 1)
            ≤ (n + 2) ^ 3 * (6 * (n + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
          _ = 6 * (n + 2) ^ 6 := by ring
      have h4 : 40 * (n + 2) ^ 6 ≤ 40 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
        calc 40 * (n + 2) ^ 6 = 40 * 1 * (n + 2) ^ 6 := by ring
          _ ≤ 40 * (p + 2) ^ 2 * (n + 2) ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hp1)
      have h5 : 40 * (p + 2) ^ 2 * (n + 2) ^ 6 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
        calc 40 * (p + 2) ^ 2 * (n + 2) ^ 6 = 40 * ((p + 2) ^ 2 * (n + 2) ^ 6) := by ring
          _ ≤ 100 * ((p + 2) ^ 2 * (n + 2) ^ 6) := Nat.mul_le_mul_right _ (by decide)
          _ = 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by ring
      have hsz_col_ub :
          (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
            (n + 2) ^ 3 * 5 + 1 := by
        have : (n + 1) ^ 2 * n * 5 + 1 ≤ (n + 2) ^ 3 * 5 + 1 := by nlinarith
        omega
      have hcol_le : (phpColPairs (p := p) (n := n)).length *
          (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
          6 * (n + 2) ^ 6 :=
        (Nat.mul_le_mul (hcl.trans h1) hsz_col_ub).trans h3
      have hpow6_64 : 64 ≤ (n + 2) ^ 6 :=
        le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left (by omega) 6)
      omega
    have h68 : 100 * (p + 2) ^ 2 * (n + 2) ^ 6 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    rcases polyToModPFormula_pair (p := p) huv with heq | heq
    · rw [heq]
      have hmod := deriv_mod0_singleton_of_neg (by simp) hneg_uv
      refine (DerivAt.mono hmod ?_).toProof
      simp only [ModPFormula.size_and, ModPFormula.size_var, List.length_map] at hpair_sz ⊢
      omega
    · rw [heq]
      have hcomm :
          DerivAt p H 7 (((ModPFormula.var (i₂, j)).and (ModPFormula.var (i₁, j))).neg) _ :=
        deriv_rule1 20 (by decide)
          (mkRho4 (.var (i₁, j)) (.var (i₂, j)) (.var (i₁, j)) (.var (i₁, j)))
          hneg_uv rfl (rfl : ((ModPFormula.var (i₂, j)).and (ModPFormula.var (i₁, j))).neg = _)
          (by simp)
      have hmod := deriv_mod0_singleton_of_neg (by simp) hcomm
      refine (DerivAt.mono hmod ?_).toProof
      simp only [ModPFormula.size_neg, ModPFormula.size_and, ModPFormula.size_var,
        List.length_map] at hpair_sz ⊢
      omega
  · rw [phpRowPoly_def]
    have hmem : ((ModPFormula.var (p := p) (i, j₁)).and (ModPFormula.var (i, j₂))).neg ∈
        (phpRowPairs (p := p) (n := n)).map ModPFormula.neg := by
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      simp only [phpRowPairs_def, List.mem_flatMap]
      exact ⟨i, List.mem_finRange _, j₁, List.mem_finRange _, j₂, List.mem_finRange _, by simp [ht]⟩
    have hneg_uv := deriv_bigAnd_elim (fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩
      simp [depth_phpRowPairs_eq hχ]) hrowFree hmem
    have huv : (i, j₁) ≠ (i, j₂) := fun h ↦ ht (Prod.ext_iff.mp h).2
    have hcl := length_phpColPairs_le (p := p) (n := n)
    have hrl := length_phpRowPairs_le (p := p) (n := n)
    have hpair_sz : (negPHPFormula p n).size +
        ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size +
        (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size +
        (phpRowPairs (p := p) (n := n)).length *
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size +
        65 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
      have h1 : (n + 1) ^ 2 * n ≤ (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]
      have h2 : (n + 1) * n ^ 2 ≤ (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]
      have h3 : (n + 2) ^ 3 * ((n + 2) ^ 3 * 5 + 1) ≤ 6 * (n + 2) ^ 6 := by
        calc (n + 2) ^ 3 * ((n + 2) ^ 3 * 5 + 1)
            ≤ (n + 2) ^ 3 * (6 * (n + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
          _ = 6 * (n + 2) ^ 6 := by ring
      have h4 : 40 * (n + 2) ^ 6 ≤ 40 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
        calc 40 * (n + 2) ^ 6 = 40 * 1 * (n + 2) ^ 6 := by ring
          _ ≤ 40 * (p + 2) ^ 2 * (n + 2) ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hp1)
      have h5 : 40 * (p + 2) ^ 2 * (n + 2) ^ 6 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by
        calc 40 * (p + 2) ^ 2 * (n + 2) ^ 6 = 40 * ((p + 2) ^ 2 * (n + 2) ^ 6) := by ring
          _ ≤ 100 * ((p + 2) ^ 2 * (n + 2) ^ 6) := Nat.mul_le_mul_right _ (by decide)
          _ = 100 * (p + 2) ^ 2 * (n + 2) ^ 6 := by ring
      have hsz_row_ub :
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
            (n + 2) ^ 3 * 5 + 1 := by
        have : (n + 1) * n ^ 2 * 5 + 1 ≤ (n + 2) ^ 3 * 5 + 1 := by nlinarith
        omega
      have hrow_le : (phpRowPairs (p := p) (n := n)).length *
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
          6 * (n + 2) ^ 6 :=
        (Nat.mul_le_mul (hrl.trans h2) hsz_row_ub).trans h3
      have hpow6_64 : 64 ≤ (n + 2) ^ 6 :=
        le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left (by omega) 6)
      omega
    have h68 : 100 * (p + 2) ^ 2 * (n + 2) ^ 6 ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    rcases polyToModPFormula_pair (p := p) huv with heq | heq
    · rw [heq]
      have hmod := deriv_mod0_singleton_of_neg (by simp) hneg_uv
      refine (DerivAt.mono hmod ?_).toProof
      simp only [ModPFormula.size_and, ModPFormula.size_var, List.length_map] at hpair_sz ⊢
      omega
    · rw [heq]
      have hcomm :
          DerivAt p H 7 (((ModPFormula.var (i, j₂)).and (ModPFormula.var (i, j₁))).neg) _ :=
        deriv_rule1 20 (by decide)
          (mkRho4 (.var (i, j₁)) (.var (i, j₂)) (.var (i, j₁)) (.var (i, j₁)))
          hneg_uv rfl (rfl : ((ModPFormula.var (i, j₂)).and (ModPFormula.var (i, j₁))).neg = _)
          (by simp)
      have hmod := deriv_mod0_singleton_of_neg (by simp) hcomm
      refine (DerivAt.mono hmod ?_).toProof
      simp only [ModPFormula.size_neg, ModPFormula.size_and, ModPFormula.size_var,
        List.length_map] at hpair_sz ⊢
      omega
  · rw [phpPigeonPoly_def, polyToModPFormula_def]
    let Γ := (canonicalFinsetList (1 - ∑ j : Fin n,
      (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).support).flatMap
        fun m ↦ List.replicate
          ((1 - ∑ j : Fin n, (MvPolynomial.X (i, j) :
            MvPolynomial (Fin (n + 1) × Fin n) (ZMod p))).coeff m).val (monomialToAnd p m)
    rcases pigeonPoly_structure (p := p) i with ⟨hΓ, hstep_raw, _, hcnt_j, hlen⟩
    have hrow_i := deriv_bigAnd_elim (fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩
      exact le_trans (ModPFormula.depth_bigOr_le (d := 0) fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩; simp) (by decide))
      hhasHole (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hrow_prod_le : (phpRowPairs (p := p) (n := n)).length *
        (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
        6 * (n + 2) ^ 6 := by
      have hrl := length_phpRowPairs_le (p := p) (n := n)
      have h2 : (n + 1) * n ^ 2 ≤ (n + 2) ^ 3 := by nlinarith [pow_two (n + 2), pow_three (n + 2)]
      have hsz_row_ub :
          (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
            (n + 2) ^ 3 * 5 + 1 := by
        have : (n + 1) * n ^ 2 * 5 + 1 ≤ (n + 2) ^ 3 * 5 + 1 := by nlinarith
        omega
      calc (phpRowPairs (p := p) (n := n)).length *
            (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size
          ≤ (n + 2) ^ 3 * ((n + 2) ^ 3 * 5 + 1) := Nat.mul_le_mul (hrl.trans h2) hsz_row_ub
        _ ≤ (n + 2) ^ 3 * (6 * (n + 2) ^ 3) := Nat.mul_le_mul_left _ (by omega)
        _ = 6 * (n + 2) ^ 6 := by ring
    have hcase_j : ∀ ψ ∈ (List.finRange n).map (fun j ↦ ModPFormula.var (p := p) (i, j)),
        DerivAt p H 7 (ψ.neg.or (ModPFormula.mod 0 Γ)) (30 * (p + 2) ^ 2 * (n + 2) ^ 7) := by
      intro ψ hψ; rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      let tag : ModPFormula p (Fin (n + 1) × Fin n) → Bool :=
        fun χ ↦ decide (χ = .const true ∨ χ = .var (i, j))
      have htag : ∀ χ ∈ Γ, if tag χ then DerivAt p H 7 ((ModPFormula.var (i, j)).neg.or χ)
          (40 * (n + 2) ^ 6) else
          DerivAt p H 7 ((ModPFormula.var (i, j)).neg.or χ.neg) (40 * (n + 2) ^ 6) := by
        intro χ hχ
        rcases hstep_raw χ hχ with rfl | ⟨_, k, rfl⟩
        · have ht : tag (.const true) = true := by simp [tag]
          simp only [ht, ↓reduceIte]
          refine .mono (deriv_or_right (.neg (.var (i, j))) deriv_const_true (by simp)) ?_
          simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_var,
            ModPFormula.size_const]
          calc 1 + (1 + 1 + 1 + 1) = 5 := rfl
            _ ≤ 40 * (n + 2) ^ 3 := by omega
            _ ≤ 40 * (n + 2) ^ 6 := Nat.mul_le_mul_left 40 hpow36
        · by_cases hjk : k = j
          · subst hjk; have ht : tag (.var (i, k)) = true := by simp [tag]
            simp only [ht, ↓reduceIte]
            refine .mono (deriv_em (.var (i, k)) (by simp)) ?_
            simp only [ModPFormula.size_var]
            calc 2 * 1 + 2 = 4 := rfl
              _ ≤ 40 * (n + 2) ^ 3 := by omega
              _ ≤ 40 * (n + 2) ^ 6 := Nat.mul_le_mul_left 40 hpow36
          · have hf : tag (.var (i, k)) = false := by simp [tag, hjk]
            simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have hmem : ((ModPFormula.var (p := p) (i, j)).and (ModPFormula.var (i, k))).neg ∈
                (phpRowPairs (p := p) (n := n)).map ModPFormula.neg := by
              refine List.mem_map.mpr ⟨_, ?_, rfl⟩
              simp only [phpRowPairs_def, List.mem_flatMap]
              exact ⟨i, List.mem_finRange _, j, List.mem_finRange _, k, List.mem_finRange _,
                by simp [Ne.symm hjk]⟩
            have hneg_jk := deriv_bigAnd_elim (fun ψ hψ ↦ by
              rcases List.mem_map.mp hψ with ⟨ξ, hξ, rfl⟩; simp [depth_phpRowPairs_eq hξ])
              hrowFree hmem
            have hdm := deriv_rule1 17 (by decide)
              (mkRho4 (.var (i, j)) (.var (i, k)) (.var (i, j)) (.var (i, j))) hneg_jk rfl
              (rfl : (ModPFormula.var (i, j)).neg.or (ModPFormula.var (i, k)).neg = _) (by simp)
            refine .mono hdm ?_
            have h1 : (n + 1) ^ 2 * n ≤ (n + 2) ^ 3 := by
              calc (n + 1) ^ 2 * n = (n + 1) * ((n + 1) * n) := by ring
                _ ≤ (n + 2) * ((n + 2) * (n + 2)) :=
                    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
                _ = (n + 2) ^ 3 := by ring
            have h2 : (n + 1) * n ^ 2 ≤ (n + 2) ^ 3 := by
              calc (n + 1) * n ^ 2 = (n + 1) * (n * n) := by ring
                _ ≤ (n + 2) * ((n + 2) * (n + 2)) :=
                    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
                _ = (n + 2) ^ 3 := by ring
            simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_var,
              List.length_map] at hrow_prod_le ⊢
            have hs_col' :
                (ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
                  5 * (n + 2) ^ 3 + 1 := by omega
            have hs_row' :
                (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size ≤
                  5 * (n + 2) ^ 3 + 1 := by omega
            have hs_and2' :
                ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
                  (ModPFormula.bigAnd ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size ≤
                  10 * (n + 2) ^ 3 + 3 := by omega
            calc (negPHPFormula p n).size +
                  ((ModPFormula.bigAnd ((phpColPairs (p := p) (n := n)).map ModPFormula.neg)).and
                    (ModPFormula.bigAnd
                      ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg))).size +
                  (ModPFormula.bigAnd
                    ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size +
                  (phpRowPairs (p := p) (n := n)).length *
                    (ModPFormula.bigAnd
                      ((phpRowPairs (p := p) (n := n)).map ModPFormula.neg)).size +
                  (1 + 1 + (1 + 1) + 1)
                ≤ 12 * (n + 2) ^ 3 + (10 * (n + 2) ^ 3 + 3) +
                    (5 * (n + 2) ^ 3 + 1) + 6 * (n + 2) ^ 6 + 25 := by
                  omega
              _ ≤ 12 * (n + 2) ^ 6 + (10 * (n + 2) ^ 6 + 3) +
                    (5 * (n + 2) ^ 6 + 1) + 6 * (n + 2) ^ 6 + 25 := by
                  have : 12 * (n + 2) ^ 3 ≤ 12 * (n + 2) ^ 6 := Nat.mul_le_mul_left 12 hpow36
                  have : 10 * (n + 2) ^ 3 ≤ 10 * (n + 2) ^ 6 := Nat.mul_le_mul_left 10 hpow36
                  have : 5 * (n + 2) ^ 3 ≤ 5 * (n + 2) ^ 6 := Nat.mul_le_mul_left 5 hpow36
                  omega
              _ ≤ 40 * (n + 2) ^ 6 := by omega
      have hfwd := deriv_mod_forward_ctx (A := (ModPFormula.var (i, j)).neg)
        (by simp) (by decide) tag Γ hΓ htag
      have hmod0 : ((Γ.countP tag : ℕ) : ZMod p) = 0 := by
        rw [show Γ.countP tag = p from hcnt_j j, ZMod.natCast_self]
      rw [hmod0] at hfwd
      refine .mono hfwd ?_
      simp only [ModPFormula.size_neg, ModPFormula.size_var]
      have hp2_le : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hpn : Γ.length ≤ (p + 2) * (n + 2) :=
        le_trans hlen (Nat.mul_le_mul (by omega) (by omega))
      have h1 : Γ.length + 2 ≤ 2 * (p + 2) * (n + 2) := by
        have hbase : 2 ≤ (p + 2) * (n + 2) :=
          le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
        calc Γ.length + 2 ≤ (p + 2) * (n + 2) + (p + 2) * (n + 2) := Nat.add_le_add hpn hbase
          _ = 2 * (p + 2) * (n + 2) := by ring
      have h12_pow5 : 12 ≤ (n + 2) ^ 5 :=
        le_trans (by decide : 12 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
      have h_lin_six : 12 * ((p + 2) * (n + 2)) ≤ 1 * (p + 2) * (n + 2) ^ 6 := by
        calc 12 * ((p + 2) * (n + 2)) ≤ (n + 2) ^ 5 * ((p + 2) * (n + 2)) :=
              Nat.mul_le_mul_right _ h12_pow5
          _ = 1 * (p + 2) * (n + 2) ^ 6 := by ring
      have h2 : 40 * (n + 2) ^ 6 + 12 * Γ.length + 2 * (1 + 1) + 45 ≤
          15 * (p + 2) * (n + 2) ^ 6 := by
        have ha : 40 * (n + 2) ^ 6 ≤ 10 * (p + 2) * (n + 2) ^ 6 := by
          calc 40 * (n + 2) ^ 6 = (10 * 4) * (n + 2) ^ 6 := by ring
            _ ≤ (10 * (p + 2)) * (n + 2) ^ 6 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (by omega))
            _ = 10 * (p + 2) * (n + 2) ^ 6 := by ring
        have hb : 12 * Γ.length ≤ 1 * (p + 2) * (n + 2) ^ 6 :=
          le_trans (Nat.mul_le_mul_left 12 hpn) h_lin_six
        have hc : 2 * (1 + 1) + 45 ≤ 1 * (p + 2) * (n + 2) ^ 6 := by
          have hpow6 : 64 ≤ (n + 2) ^ 6 :=
            le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_left (by omega) 6)
          calc 2 * (1 + 1) + 45 = 49 := rfl
            _ ≤ 4 * 64 := by decide
            _ ≤ (1 * (p + 2)) * (n + 2) ^ 6 :=
              Nat.mul_le_mul (show 4 ≤ 1 * (p + 2) by omega) hpow6
            _ = 1 * (p + 2) * (n + 2) ^ 6 := by ring
        calc 40 * (n + 2) ^ 6 + 12 * Γ.length + 2 * (1 + 1) + 45
            = (40 * (n + 2) ^ 6 + 12 * Γ.length) + (2 * (1 + 1) + 45) := by ring
          _ ≤ (10 * (p + 2) * (n + 2) ^ 6 + 1 * (p + 2) * (n + 2) ^ 6) +
              1 * (p + 2) * (n + 2) ^ 6 := Nat.add_le_add (Nat.add_le_add ha hb) hc
          _ = 12 * ((p + 2) * (n + 2) ^ 6) := by ring
          _ ≤ 15 * ((p + 2) * (n + 2) ^ 6) := Nat.mul_le_mul_right _ (by decide)
          _ = 15 * (p + 2) * (n + 2) ^ 6 := by ring
      calc (Γ.length + 2) * (40 * (n + 2) ^ 6 + 12 * Γ.length + 2 * (1 + 1) + 45)
          ≤ (2 * (p + 2) * (n + 2)) * (15 * (p + 2) * (n + 2) ^ 6) := Nat.mul_le_mul h1 h2
        _ = 30 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
    have hd_mod : (ModPFormula.mod 0 Γ).depth + 1 ≤ 7 := by
      rw [ModPFormula.depth_mod]
      have hΓ2 : ModPFormula.depthList Γ ≤ 2 :=
        ModPFormula.depthList_le_iff.mpr fun χ hχ ↦ by rw [(hΓ χ hχ).1]; decide
      omega
    have hfin := deriv_bigOr_cases (fun ψ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; simp) hd_mod hrow_i hcase_j
    refine (DerivAt.mono hfin ?_).toProof
    have hmod_sz : (ModPFormula.mod 0 Γ).size = Γ.length + 1 := by
      rw [ModPFormula.size_mod, sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]
    set sHasHole : ℕ := (ModPFormula.bigAnd ((List.finRange (n + 1)).map fun k ↦
      ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (k, j)))).size
    set sRowI : ℕ :=
      (ModPFormula.bigOr ((List.finRange n).map fun j ↦ ModPFormula.var (p := p) (i, j))).size
    have hb1_raw : sHasHole ≤ 2 * (n + 2) ^ 3 := size_hasHole_le p n
    have hor_le : sRowI ≤ 2 * (n + 2) :=
      le_trans (size_bigOr_vars (p := p) i) (by omega)
    clear_value sHasHole sRowI
    rw [hmod_sz]; simp only [List.length_map, List.length_finRange]
    have hpn : Γ.length ≤ (p + 2) * (n + 2) :=
      le_trans hlen (Nat.mul_le_mul (by omega) (by omega))
    have hS0 : (negPHPFormula p n).size + sHasHole + (n + 1) * sHasHole ≤
        20 * (p + 2) ^ 2 * (n + 2) ^ 8 := by
      have h1 : (negPHPFormula p n).size + sHasHole + (n + 1) * sHasHole ≤
          20 * (n + 2) ^ 6 := by
        have hstep1 : sHasHole ≤ 2 * (n + 2) ^ 6 :=
          le_trans hb1_raw (Nat.mul_le_mul_left 2 hpow36)
        have hstep2 : (n + 1) * sHasHole ≤ 2 * (n + 2) ^ 6 := by
          calc (n + 1) * sHasHole ≤ (n + 2) * (2 * (n + 2) ^ 3) :=
                Nat.mul_le_mul (by omega) hb1_raw
            _ = 2 * (n + 2) ^ 4 := by ring
            _ = 2 * ((n + 2) ^ 4 * 1) := by ring
            _ ≤ 2 * ((n + 2) ^ 4 * (n + 2) ^ 2) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (n + 2) (by omega)))
            _ = 2 * (n + 2) ^ 6 := by ring
        calc (negPHPFormula p n).size + sHasHole + (n + 1) * sHasHole
            ≤ 12 * (n + 2) ^ 3 + 2 * (n + 2) ^ 6 + 2 * (n + 2) ^ 6 :=
              Nat.add_le_add (Nat.add_le_add hs_neg hstep1) hstep2
          _ ≤ 12 * (n + 2) ^ 6 + 2 * (n + 2) ^ 6 + 2 * (n + 2) ^ 6 :=
              Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 hpow36) le_rfl) le_rfl
          _ ≤ 20 * (n + 2) ^ 6 := by
              calc 12 * (n + 2) ^ 6 + 2 * (n + 2) ^ 6 + 2 * (n + 2) ^ 6
                  = 16 * (n + 2) ^ 6 := by ring
                _ ≤ 20 * (n + 2) ^ 6 := Nat.mul_le_mul_right _ (by decide)
      have hpow68 : (n + 2) ^ 6 ≤ (n + 2) ^ 8 := by
        calc (n + 2) ^ 6 = (n + 2) ^ 6 * 1 := (mul_one _).symm
          _ ≤ (n + 2) ^ 6 * (n + 2) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (n + 2) (by omega))
          _ = (n + 2) ^ 8 := by ring
      calc _ ≤ 20 * (n + 2) ^ 6 := h1
        _ = 20 * 1 * (n + 2) ^ 6 := by ring
        _ ≤ 20 * (p + 2) ^ 2 * (n + 2) ^ 8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 hp1) hpow68
    have hinner : 30 * (p + 2) ^ 2 * (n + 2) ^ 7 + sRowI + 2 * (Γ.length + 1) + 4 ≤
        35 * (p + 2) ^ 2 * (n + 2) ^ 7 := by
      have h7_le : (p + 2) * (n + 2) ≤ (p + 2) ^ 2 * (n + 2) ^ 7 := by
        have h1 : p + 2 ≤ (p + 2) ^ 2 := by
          calc p + 2 = (p + 2) * 1 := (mul_one _).symm
            _ ≤ (p + 2) * (p + 2) := Nat.mul_le_mul_left _ (by omega)
            _ = (p + 2) ^ 2 := by ring
        have h2 : n + 2 ≤ (n + 2) ^ 7 := by
          calc n + 2 = (n + 2) * 1 := (mul_one _).symm
            _ ≤ (n + 2) * (n + 2) ^ 6 :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow 6 (n + 2) (by omega))
            _ = (n + 2) ^ 7 := by ring
        exact Nat.mul_le_mul h1 h2
      have hpow27 : 2 ≤ (n + 2) ^ 7 :=
        le_trans (by decide : 2 ≤ 2 ^ 7) (Nat.pow_le_pow_left (by omega) 7)
      have hbase : 2 * (n + 2) + 2 * (Γ.length + 1) + 4 ≤ 5 * (p + 2) ^ 2 * (n + 2) ^ 7 := by
        have hΓ2 : 2 * (Γ.length + 1) ≤ 3 * (p + 2) ^ 2 * (n + 2) ^ 7 := by
          have h1 : 2 ≤ (p + 2) ^ 2 * (n + 2) ^ 7 :=
            le_trans (by decide : 2 ≤ 4 * 2) (Nat.mul_le_mul hp4 hpow27)
          calc 2 * (Γ.length + 1) = 2 * Γ.length + 2 := by ring
            _ ≤ 2 * ((p + 2) * (n + 2)) + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpn) 2
            _ ≤ 2 * ((p + 2) ^ 2 * (n + 2) ^ 7) + 1 * ((p + 2) ^ 2 * (n + 2) ^ 7) :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 h7_le) (by omega)
            _ = 3 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
        have h2n : 2 * (n + 2) ≤ 1 * (p + 2) ^ 2 * (n + 2) ^ 7 := by
          have : 2 ≤ (p + 2) ^ 2 * (n + 2) ^ 6 :=
            le_trans (by decide : 2 ≤ 4 * 8) (Nat.mul_le_mul hp4 (le_trans hn8 hpow36))
          calc 2 * (n + 2) ≤ ((p + 2) ^ 2 * (n + 2) ^ 6) * (n + 2) :=
                Nat.mul_le_mul_right _ this
            _ = 1 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
        have h4c : 4 ≤ 1 * (p + 2) ^ 2 * (n + 2) ^ 7 := by
          calc 4 ≤ 4 * 2 := by decide
            _ ≤ (p + 2) ^ 2 * (n + 2) ^ 7 := Nat.mul_le_mul hp4 hpow27
            _ = 1 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
        calc 2 * (n + 2) + 2 * (Γ.length + 1) + 4
            ≤ 1 * (p + 2) ^ 2 * (n + 2) ^ 7 + 3 * (p + 2) ^ 2 * (n + 2) ^ 7 +
              1 * (p + 2) ^ 2 * (n + 2) ^ 7 := Nat.add_le_add (Nat.add_le_add h2n hΓ2) h4c
          _ = 5 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
      calc 30 * (p + 2) ^ 2 * (n + 2) ^ 7 + sRowI + 2 * (Γ.length + 1) + 4
          = 30 * (p + 2) ^ 2 * (n + 2) ^ 7 + (sRowI + 2 * (Γ.length + 1) + 4) := by ring
        _ ≤ 30 * (p + 2) ^ 2 * (n + 2) ^ 7 + 5 * (p + 2) ^ 2 * (n + 2) ^ 7 :=
            Nat.add_le_add_left (by omega) _
        _ = 35 * (p + 2) ^ 2 * (n + 2) ^ 7 := by ring
    have houter : (n + 2) * (30 * (p + 2) ^ 2 * (n + 2) ^ 7 + sRowI + 2 * (Γ.length + 1) + 4) ≤
        35 * (p + 2) ^ 2 * (n + 2) ^ 8 := by
      calc (n + 2) * (30 * (p + 2) ^ 2 * (n + 2) ^ 7 + sRowI + 2 * (Γ.length + 1) + 4)
          ≤ (n + 2) * (35 * (p + 2) ^ 2 * (n + 2) ^ 7) := Nat.mul_le_mul_left _ hinner
        _ = 35 * (p + 2) ^ 2 * (n + 2) ^ 8 := by ring
    calc (negPHPFormula p n).size + sHasHole + (n + 1) * sHasHole +
          (n + 2) * (30 * (p + 2) ^ 2 * (n + 2) ^ 7 + sRowI + 2 * (Γ.length + 1) + 4)
        ≤ 20 * (p + 2) ^ 2 * (n + 2) ^ 8 + 35 * (p + 2) ^ 2 * (n + 2) ^ 8 :=
          Nat.add_le_add hS0 houter
      _ ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8 := by
          calc 20 * (p + 2) ^ 2 * (n + 2) ^ 8 + 35 * (p + 2) ^ 2 * (n + 2) ^ 8
              = 55 * ((p + 2) ^ 2 * (n + 2) ^ 8) := by ring
            _ ≤ 100 * ((p + 2) ^ 2 * (n + 2) ^ 8) := Nat.mul_le_mul_right _ (by decide)
            _ = 100 * (p + 2) ^ 2 * (n + 2) ^ 8 := by ring
  · rw [phpBoolPoly_def, polyToModPFormula_bool (p := p) (i, j)]
    refine (DerivAt.mono (deriv_mod0_replicate_p (by decide : 6 ≤ 7) (i, j)) ?_).toProof
    have hn1 : 1 ≤ (n + 2) ^ 8 := Nat.one_le_pow 8 (n + 2) (by omega)
    calc 25 * (p + 2) ^ 2 ≤ 100 * (p + 2) ^ 2 := by omega
      _ = 100 * (p + 2) ^ 2 * 1 := (mul_one _).symm
      _ ≤ 100 * (p + 2) ^ 2 * (n + 2) ^ 8 := Nat.mul_le_mul_left _ hn1

end EquivalenceTheorem

section DepthFiveImpossibility

private def evalModTrue {p : ℕ} {σ : Type*} (a : σ → Bool) : ModPFormula p σ → Bool
  | .const b => b
  | .var x => a x
  | .neg φ => !(evalModTrue a φ)
  | .or φ ψ => evalModTrue a φ || evalModTrue a ψ
  | .and φ ψ => evalModTrue a φ && evalModTrue a ψ
  | .mod i [] => decide ((0 : ZMod p) = i)
  | .mod _ (_ :: _) => true

private lemma evalModTrue_inst {p : ℕ} {σ : Type*} (s : DeMorganSchema)
    (ρ : ℕ → ModPFormula p σ) (a : σ → Bool) :
    evalModTrue a (s.inst ρ) = s.eval (fun n ↦ evalModTrue a (ρ n)) := by
  induction s with
  | const _ | var _ => rfl
  | neg _ ih => simp only [DeMorganSchema.inst_neg, DeMorganSchema.eval_neg, evalModTrue, ih]
  | or _ _ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_or, DeMorganSchema.eval_or, evalModTrue, ih₁, ih₂]
  | and _ _ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_and, DeMorganSchema.eval_and, evalModTrue, ih₁, ih₂]

private lemma evalModTrue_modAx {p : ℕ} {σ : Type*} {φ : ModPFormula p σ}
    (h : IsModPAxiom p φ) (hd : φ.depth ≤ 5) (a : σ → Bool) :
    evalModTrue a φ = true := by
  rcases h with rfl | ⟨i, hi, rfl⟩ | ⟨i, Γ, ψ, rfl⟩
  · simp [evalModTrue]
  · simp [evalModTrue, hi.symm]
  · have := six_le_depth_mod_iff_axiom i Γ ψ
    omega

private lemma evalModTrue_polyToModPFormula_of_ne {p : ℕ} {σ : Type*}
    {f : MvPolynomial σ (ZMod p)} (hf : f ≠ 0) (a : σ → Bool) :
    evalModTrue a (polyToModPFormula p f) = true := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf
  have hc : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hv : (f.coeff m).val ≠ 0 := fun hz ↦ hc ((ZMod.val_eq_zero _).mp hz)
  have hmem : monomialToAnd p m ∈ (canonicalFinsetList f.support).flatMap fun m' ↦
      List.replicate (f.coeff m').val (monomialToAnd p m') :=
    List.mem_flatMap.mpr ⟨m, mem_canonicalFinsetList.mpr hm, List.mem_replicate.mpr ⟨hv, rfl⟩⟩
  rw [polyToModPFormula_def]
  cases hargs : (canonicalFinsetList f.support).flatMap fun m' ↦
      List.replicate (f.coeff m').val (monomialToAnd p m') with
  | nil => rw [hargs] at hmem; simp at hmem
  | cons _ _ => rfl

private lemma evalModTrue_negPHPPoly {p n : ℕ} [Fact p.Prime]
    {φ : ModPFormula p (Fin (n + 1) × Fin n)} (hφ : φ ∈ negPHPPolyFormulaSet p n)
    (a : Fin (n + 1) × Fin n → Bool) : evalModTrue a φ = true := by
  classical
  rw [negPHPPolyFormulaSet_def] at hφ
  rcases Finset.mem_image.mp hφ with ⟨f, hf, rfl⟩
  rw [negPHP_def, mem_negPHPRing_iff] at hf
  rcases hf with ⟨i₁, i₂, j, _, rfl⟩ | ⟨i, j₁, j₂, _, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · refine evalModTrue_polyToModPFormula_of_ne (fun h0 ↦ ?_) a
    have he := congrArg (MvPolynomial.eval fun _ ↦ (1 : ZMod p)) h0
    simp [phpColPoly_def] at he
  · refine evalModTrue_polyToModPFormula_of_ne (fun h0 ↦ ?_) a
    have he := congrArg (MvPolynomial.eval fun _ ↦ (1 : ZMod p)) h0
    simp [phpRowPoly_def] at he
  · refine evalModTrue_polyToModPFormula_of_ne (fun h0 ↦ ?_) a
    have he := congrArg (MvPolynomial.eval fun _ ↦ (0 : ZMod p)) h0
    simp [phpPigeonPoly_def] at he
  · rw [phpBoolPoly_def, polyToModPFormula_bool]
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    cases hp_eq : p with
    | zero => exact False.elim (hp hp_eq)
    | succ q => simp [List.replicate_succ, evalModTrue]

private def NoMod {p : ℕ} {σ : Type*} : ModPFormula p σ → Prop
  | .const _ => True
  | .var _ => True
  | .neg φ => NoMod φ
  | .or φ ψ => NoMod φ ∧ NoMod ψ
  | .and φ ψ => NoMod φ ∧ NoMod ψ
  | .mod _ _ => False

private lemma evalModTrue_of_noMod {p : ℕ} {σ : Type*} :
    ∀ {φ : ModPFormula p σ}, NoMod φ → ∀ a : σ → Bool, evalModTrue a φ = φ.eval a
  | .const _, _, _ => rfl
  | .var _, _, _ => rfl
  | .neg φ, h, a => by
    dsimp only [evalModTrue, ModPFormula.eval]
    rw [evalModTrue_of_noMod (φ := φ) h a]
  | .or φ ψ, h, a => by
    dsimp only [evalModTrue, ModPFormula.eval]
    rw [evalModTrue_of_noMod h.1 a, evalModTrue_of_noMod h.2 a]
  | .and φ ψ, h, a => by
    dsimp only [evalModTrue, ModPFormula.eval]
    rw [evalModTrue_of_noMod h.1 a, evalModTrue_of_noMod h.2 a]
  | .mod _ _, h, _ => False.elim h

private lemma noMod_bigOr {p : ℕ} {σ : Type*} {l : List (ModPFormula p σ)}
    (hl : ∀ φ ∈ l, NoMod φ) : NoMod (ModPFormula.bigOr l) := by
  induction l with
  | nil => trivial
  | cons φ l ih =>
    cases l with
    | nil => exact hl φ List.mem_cons_self
    | cons ψ l' =>
      exact ⟨hl φ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ)⟩

private lemma noMod_bigAnd {p : ℕ} {σ : Type*} {l : List (ModPFormula p σ)}
    (hl : ∀ φ ∈ l, NoMod φ) : NoMod (ModPFormula.bigAnd l) := by
  induction l with
  | nil => trivial
  | cons φ l ih =>
    cases l with
    | nil => exact hl φ List.mem_cons_self
    | cons ψ l' =>
      exact ⟨hl φ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ)⟩

private lemma noMod_negPHPFormula (p n : ℕ) : NoMod (negPHPFormula p n) := by
  refine ⟨noMod_bigAnd fun φ hφ ↦ ?_, noMod_bigAnd fun φ hφ ↦ ?_, noMod_bigAnd fun φ hφ ↦ ?_⟩
  · rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
    exact noMod_bigOr fun ψ hψ ↦ by rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; trivial
  · rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp only [phpColPairs_def, List.mem_flatMap] at hψ
    rcases hψ with ⟨i₁, _, i₂, _, hψ⟩; split_ifs at hψ; · simp at hψ
    rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩; exact ⟨trivial, trivial⟩
  · rcases List.mem_map.mp hφ with ⟨ψ, hψ, rfl⟩
    simp only [phpRowPairs_def, List.mem_flatMap] at hψ
    rcases hψ with ⟨i, _, j₁, _, j₂, _, hψ⟩; split_ifs at hψ
    · simp at hψ
    · simp only [List.mem_singleton] at hψ; subst hψ; exact ⟨trivial, trivial⟩

/-- Under any Frege calculus `F` and prime `p`, no `F_ℓ(MOD_p)`-derivation of alternating depth
`ℓ ≤ 5` from `negPHPPolyFormulaSet p n` can prove `negPHPFormula p n`. -/
theorem not_exists_proof_negPHPFormula_of_poly_depth_le_five
    (F : FregeCalculus) (p n ℓ : ℕ) [Fact p.Prime] (hℓ : ℓ ≤ 5) :
    ¬ ∃ π : ModPFregeProof F p (negPHPPolyFormulaSet p n) ℓ, π.Proves (negPHPFormula p n) := by
  rintro ⟨π, hprove⟩
  let a : Fin (n + 1) × Fin n → Bool := fun _ ↦ false
  have hsound : ∀ (k : ℕ) (hk : k < π.lines.length), evalModTrue a (π.lines[k]) = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases π.valid k hk with hmem | hax | ⟨r, _, ρ, hconcl, hprem⟩
      · exact evalModTrue_negPHPPoly hmem a
      · exact evalModTrue_modAx hax (le_trans (π.depth_le _ (List.getElem_mem hk)) hℓ) a
      · rw [hconcl, evalModTrue_inst]
        apply r.sound
        intro s hs
        rcases hprem s hs with ⟨j, hjk, hj⟩
        have hjval := ih j hjk (lt_trans hjk hk)
        rw [hj, evalModTrue_inst] at hjval
        exact hjval
  rcases List.mem_iff_getElem.mp hprove with ⟨k, hk, hget⟩
  have htrue : evalModTrue a (negPHPFormula p n) = true := hget ▸ hsound k hk
  rw [evalModTrue_of_noMod (noMod_negPHPFormula p n) a,
    eval_negPHPFormula, eval_phpFormula] at htrue
  simp at htrue

end DepthFiveImpossibility

end PigeonholeFrege

end ProofComplexity
