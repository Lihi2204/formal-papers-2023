module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Wu Lvzhou Li, "Asymptotically optimal
   synthesis of reversible circuits", arXiv:2302.06074v3, https://arxiv.org/abs/2302.06074, DOI:
   https://doi.org/10.1016/j.ic.2024.105235. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06074.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Synthesis Lower Bound (`arXiv:2302.06074v3`, Lemma 6, Remarks 1–2)

This module formalizes Definition 5 (`main.tex:247-249`), Lemma 6 (`main.tex:253-275`, originally
Shende–Prasad–Markov–Hayes 2003), and Remarks 1–2 (`main.tex:94-99, 277-279`) of Xian Wu and
Lvzhou Li, *Asymptotically Optimal Synthesis of Reversible Circuits* (`arXiv:2302.06074v3`).

## Main definitions

* `Papers.arxiv_2302_06074.OneGateCircuit`: Definition 5 (`main.tex:247-249`), an `n`-wire
  circuit consisting of a single elementary gate from a library `L`.
* `Papers.arxiv_2302_06074.ComputesPermWithAncillas`: realization of an `n`-bit reversible
  function using `a` ancillary wires initialized to `|0⟩`.

## Main results

* `Papers.arxiv_2302_06074.factorial_le_one_add_card_pow`: exact counting bound
  `(2 ^ n)! ≤ (b + 1) ^ d`.
* `Papers.arxiv_2302_06074.worst_case_lower_bound`: Lemma 6,
  any gate library with polynomially many one-gate circuits on `n` wires requires
  `Ω(2^n n / log n)` gates in the worst case (even up to global phase).
* `Papers.arxiv_2302_06074.mainGateLibrary_oneGate_poly`: Remark 1,
  `mainGateLibrary n` generates at most `10 n^3` one-gate circuits on `n` wires and therefore
  satisfies Lemma 6.
* `Papers.arxiv_2302_06074.poly_one_two_qubit_oneGate_poly`,
  `Papers.arxiv_2302_06074.worst_case_lower_bound_with_poly_ancillas`: Remark 2
  (`main.tex:277-279`), any library with `poly(n)` one- and two-qubit gates satisfies Lemma 6,
  and the `Ω(2^n n / log n)` lower bound persists with `poly(n)` ancillary qubits.
-/

public section

namespace Papers.arxiv_2302_06074

open Cslib.Quantum

/-! ### Definition 5: one-gate circuits -/

/-- Definition 5 (`main.tex:247-249`): an `n`-wire one-gate circuit over an elementary gate
library `L` is a single placed gate from `L`. -/
@[expose, nolint defsWithUnderscore]
def OneGateCircuit (n : ℕ) (L : Set (Σ k, Gate k)) : Type :=
  { g : PlacedGate n // ⟨g.arity, g.gate⟩ ∈ L }

/-- Equivalence between `OneGateCircuit n L` and length-1 circuits over `L`. -/
@[nolint defsWithUnderscore]
noncomputable def oneGateCircuitEquiv (n : ℕ) (L : Set (Σ k, Gate k)) :
    OneGateCircuit n L ≃ { C : Circuit n // C.length = 1 ∧ C.IsOver L } where
  toFun g := ⟨[g.1], rfl, fun h hh ↦ by
    rw [List.mem_singleton.mp hh]
    exact g.2⟩
  invFun C :=
    match hC : C.1 with
    | [g] => ⟨g, C.2.2 g (by rw [hC]; exact List.mem_singleton_self g)⟩
    | [] => absurd (by simp [hC] : C.1.length = 0) (by omega : C.1.length ≠ 0)
    | _ :: _ :: _ => absurd (by simp [hC] : 2 ≤ C.1.length) (by omega : ¬2 ≤ C.1.length)
  left_inv g := by
    apply Subtype.ext
    rfl
  right_inv C := by
    apply Subtype.ext
    rcases C with ⟨l, hlen, hover⟩
    cases l with
    | nil => simp at hlen
    | cons g rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen

/-! ### Exact counting bound and factorial lower bound -/

private def circuitsLeStep {n d : ℕ} {L : Set (Σ k, Gate k)}
    (C : { C : Circuit n // C.length ≤ d + 1 ∧ C.IsOver L }) :
    Option (OneGateCircuit n L × { C : Circuit n // C.length ≤ d ∧ C.IsOver L }) :=
  match hC : C.1 with
  | [] => none
  | g :: rest =>
    some (⟨g, C.2.2 g (by rw [hC]; exact List.mem_cons_self ..)⟩,
      ⟨rest, by
        have hlen := C.2.1
        rw [hC, List.length_cons] at hlen
        omega,
       fun h hh ↦ C.2.2 h (by rw [hC]; exact List.mem_cons_of_mem g hh)⟩)

private lemma circuitsLeStep_injective {n d : ℕ} {L : Set (Σ k, Gate k)} :
    Function.Injective (circuitsLeStep (n := n) (d := d) (L := L)) := by
  rintro ⟨C₁, h1⟩ ⟨C₂, h2⟩ heq
  apply Subtype.ext
  change C₁ = C₂
  cases C₁ with
  | nil =>
    cases C₂ with
    | nil => rfl
    | cons _ _ => simp [circuitsLeStep] at heq
  | cons g₁ r₁ =>
    cases C₂ with
    | nil => simp [circuitsLeStep] at heq
    | cons g₂ r₂ =>
      simp only [circuitsLeStep, Option.some.injEq] at heq
      have hg : g₁ = g₂ := congrArg (fun p ↦ p.1.1) heq
      have hr : r₁ = r₂ := congrArg (fun p ↦ p.2.1) heq
      rw [hg, hr]

private lemma finite_circuits_le {n : ℕ} {L : Set (Σ k, Gate k)}
    [Finite (OneGateCircuit n L)] (d : ℕ) :
    Finite { C : Circuit n // C.length ≤ d ∧ C.IsOver L } := by
  induction d with
  | zero =>
    have : Subsingleton { C : Circuit n // C.length ≤ 0 ∧ C.IsOver L } := by
      constructor
      rintro ⟨C₁, h1, _⟩ ⟨C₂, h2, _⟩
      apply Subtype.ext
      change C₁ = C₂
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1),
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)]
    infer_instance
  | succ d ih =>
    exact Finite.of_injective circuitsLeStep circuitsLeStep_injective

private lemma card_circuits_le_bound {n : ℕ} {L : Set (Σ k, Gate k)}
    [Finite (OneGateCircuit n L)] (d : ℕ) :
    Nat.card { C : Circuit n // C.length ≤ d ∧ C.IsOver L } ≤
      (Nat.card (OneGateCircuit n L) + 1) ^ d := by
  classical
  induction d with
  | zero =>
    have hsub : Subsingleton { C : Circuit n // C.length ≤ 0 ∧ C.IsOver L } := by
      constructor
      rintro ⟨C₁, h1, _⟩ ⟨C₂, h2, _⟩
      apply Subtype.ext
      change C₁ = C₂
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1),
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)]
    have _ : Fintype { C : Circuit n // C.length ≤ 0 ∧ C.IsOver L } :=
      Fintype.ofFinite _
    rw [pow_zero, Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  | succ d ih =>
    let S_d := { C : Circuit n // C.length ≤ d ∧ C.IsOver L }
    let S_s := { C : Circuit n // C.length ≤ d + 1 ∧ C.IsOver L }
    have _ : Finite S_d := finite_circuits_le d
    have _ : Fintype (OneGateCircuit n L) := Fintype.ofFinite _
    have _ : Fintype S_d := Fintype.ofFinite _
    have hcard_le : Nat.card S_s ≤ Nat.card (Option (OneGateCircuit n L × S_d)) :=
      Nat.card_le_card_of_injective circuitsLeStep circuitsLeStep_injective
    have hcard_opt : Nat.card (Option (OneGateCircuit n L × S_d)) =
        Nat.card (OneGateCircuit n L) * Nat.card S_d + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hnonempty : 1 ≤ Nat.card S_d := by
      have _ : Nonempty S_d :=
        ⟨⟨[], Nat.zero_le d, fun _ hg ↦ absurd hg (List.not_mem_nil)⟩⟩
      exact Nat.card_pos
    calc Nat.card S_s
        ≤ Nat.card (OneGateCircuit n L) * Nat.card S_d + 1 := by
          rw [← hcard_opt]; exact hcard_le
      _ ≤ Nat.card (OneGateCircuit n L) * Nat.card S_d + Nat.card S_d := by omega
      _ = (Nat.card (OneGateCircuit n L) + 1) * Nat.card S_d := by ring
      _ ≤ (Nat.card (OneGateCircuit n L) + 1) * (Nat.card (OneGateCircuit n L) + 1) ^ d :=
          Nat.mul_le_mul_left _ ih
      _ = (Nat.card (OneGateCircuit n L) + 1) ^ (d + 1) := by rw [pow_succ']

/-- **Exact counting bound (`main.tex:267`)**: if every `n`-bit reversible function can be
computed (even up to global phase) by an `n`-wire circuit of length at most `d` over `L`, where
`b = Nat.card (OneGateCircuit n L)`, then `(2 ^ n)! ≤ (b + 1) ^ d`. -/
theorem factorial_le_one_add_card_pow {n d : ℕ} {L : Set (Σ k, Gate k)}
    (hfin : Finite (OneGateCircuit n L))
    (hsynth : ∀ f : Equiv.Perm (Fin n → Bool),
      ∃ C : Circuit n, C.IsOver L ∧ C.length ≤ d ∧ ComputesPermUpToPhase C f) :
    (2 ^ n).factorial ≤ (Nat.card (OneGateCircuit n L) + 1) ^ d := by
  classical
  have _ : Finite (OneGateCircuit n L) := hfin
  let S := { C : Circuit n // C.length ≤ d ∧ C.IsOver L }
  have _ : Finite S := finite_circuits_le d
  let pick : Equiv.Perm (Fin n → Bool) → S := fun f ↦
    let h := hsynth f
    ⟨h.choose, h.choose_spec.2.1, h.choose_spec.1⟩
  have hpick_inj : Function.Injective pick := by
    intro f₁ f₂ heq
    have hCeq : (hsynth f₁).choose = (hsynth f₂).choose := congrArg Subtype.val heq
    have h1 := (hsynth f₁).choose_spec.2.2
    have h2 := (hsynth f₂).choose_spec.2.2
    rw [hCeq] at h1
    exact h1.unique h2
  have hperm_card : Nat.card (Equiv.Perm (Fin n → Bool)) = (2 ^ n).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  calc (2 ^ n).factorial
      = Nat.card (Equiv.Perm (Fin n → Bool)) := hperm_card.symm
    _ ≤ Nat.card S := Nat.card_le_card_of_injective pick hpick_inj
    _ ≤ (Nat.card (OneGateCircuit n L) + 1) ^ d := card_circuits_le_bound d

private lemma two_pow_le_factorial_two_pow {n : ℕ} (hn : 2 ≤ n) :
    2 ^ ((n - 1) * 2 ^ (n - 1)) ≤ (2 ^ n).factorial := by
  let M := 2 ^ (n - 1)
  have hN : 2 ^ n = 2 * M := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsub : Finset.Icc (M + 1) (2 ^ n) ⊆ Finset.Icc 1 (2 ^ n) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hprod_le : ∏ _i ∈ Finset.Icc (M + 1) (2 ^ n), M ≤
      ∏ i ∈ Finset.Icc (M + 1) (2 ^ n), i := by
    apply Finset.prod_le_prod
    intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  have hprod_sub : ∏ i ∈ Finset.Icc (M + 1) (2 ^ n), i ≤
      ∏ i ∈ Finset.Icc 1 (2 ^ n), i := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    intro i hi _
    rw [Finset.mem_Icc] at hi
    exact hi.1
  have hcard : (Finset.Icc (M + 1) (2 ^ n)).card = M := by
    rw [Nat.card_Icc]
    omega
  have hfact : ∏ i ∈ Finset.Icc 1 (2 ^ n), i = (2 ^ n).factorial := by
    have hEq : Finset.Icc 1 (2 ^ n) = Finset.Ico 1 (2 ^ n + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hEq, Finset.prod_Ico_id_eq_factorial]
  exact calc 2 ^ ((n - 1) * 2 ^ (n - 1))
      = M ^ M := by rw [pow_mul]
    _ = ∏ _i ∈ Finset.Icc (M + 1) (2 ^ n), M := by rw [Finset.prod_const, hcard]
    _ ≤ ∏ i ∈ Finset.Icc (M + 1) (2 ^ n), i := hprod_le
    _ ≤ ∏ i ∈ Finset.Icc 1 (2 ^ n), i := hprod_sub
    _ = (2 ^ n).factorial := hfact

private lemma log_two_pow_factorial_ge {n : ℕ} (hn : 2 ≤ n) :
    (Real.log 2 / 4) * ((2 : ℝ) ^ n * (n : ℝ)) ≤ Real.log ((2 ^ n).factorial : ℝ) := by
  have hnat := two_pow_le_factorial_two_pow hn
  have hreal : ((2 : ℝ) ^ ((n - 1) * 2 ^ (n - 1))) ≤ ((2 ^ n).factorial : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n - 1) * 2 ^ (n - 1)) := by positivity
  have hlog : Real.log ((2 : ℝ) ^ ((n - 1) * 2 ^ (n - 1))) ≤ Real.log ((2 ^ n).factorial : ℝ) :=
    Real.log_le_log hpos hreal
  rw [Real.log_pow] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
    have hnat_n : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast hnat_n
  have hcast : (((n - 1) * 2 ^ (n - 1) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 1) := by
    push_cast; rfl
  rw [hcast] at hlog
  exact calc (Real.log 2 / 4) * ((2 : ℝ) ^ n * (n : ℝ))
      = (Real.log 2 / 4) * (2 * (2 : ℝ) ^ (n - 1) * (n : ℝ)) := by rw [h2n]
    _ ≤ (Real.log 2 / 4) * (2 * (2 : ℝ) ^ (n - 1) * (2 * ((n - 1 : ℕ) : ℝ))) := by gcongr
    _ = ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 1) * Real.log 2 := by ring
    _ ≤ Real.log ((2 ^ n).factorial : ℝ) := hlog

private lemma lower_bound_from_counting {n d b P k : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ P) (hk : 1 ≤ k)
    (hb : b ≤ P * n ^ k) (hcount : (2 ^ n).factorial ≤ (b + 1) ^ d) :
    (Real.log 2 / (4 * (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)))) *
      ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) ≤ (d : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlog2_le_logn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hP_pos : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have h2P_ge : (2 : ℝ) ≤ 2 * (P : ℝ) := by linarith
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) := Real.log_pos (by linarith)
  have hcoeff_pos : 0 < Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < ((2 ^ n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 ^ n)
  have hcountR : ((2 ^ n).factorial : ℝ) ≤ ((b + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hcount
  have hlog_le : Real.log ((2 ^ n).factorial : ℝ) ≤ (d : ℝ) * Real.log ((b + 1 : ℕ) : ℝ) := by
    calc Real.log ((2 ^ n).factorial : ℝ)
        ≤ Real.log (((b + 1 : ℕ) : ℝ) ^ d) := Real.log_le_log hfact_pos hcountR
      _ = (d : ℝ) * Real.log ((b + 1 : ℕ) : ℝ) := Real.log_pow _ d
  have hb1_le : ((b + 1 : ℕ) : ℝ) ≤ (2 * (P : ℝ)) * (n : ℝ) ^ k := by
    have h1 : 1 ≤ P * n ^ k := by
      have : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
      nlinarith
    have hnat : b + 1 ≤ 2 * (P * n ^ k) := by omega
    have hnat' : b + 1 ≤ 2 * P * n ^ k := by
      calc b + 1 ≤ 2 * (P * n ^ k) := hnat
        _ = 2 * P * n ^ k := by ring
    have hR : ((b + 1 : ℕ) : ℝ) ≤ ((2 * P * n ^ k : ℕ) : ℝ) := by exact_mod_cast hnat'
    simpa [Nat.cast_mul, Nat.cast_pow] using hR
  have hlog_b1 : Real.log ((b + 1 : ℕ) : ℝ) ≤
      (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ) := by
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    calc Real.log ((b + 1 : ℕ) : ℝ)
        ≤ Real.log ((2 * (P : ℝ)) * (n : ℝ) ^ k) := Real.log_le_log hb1_pos hb1_le
      _ = Real.log (2 * (P : ℝ)) + Real.log ((n : ℝ) ^ k) :=
          Real.log_mul (by positivity) (by positivity)
      _ = Real.log (2 * (P : ℝ)) + (k : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]
      _ = (Real.log (2 * (P : ℝ)) / Real.log 2) * Real.log 2 + (k : ℝ) * Real.log (n : ℝ) := by
          rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
      _ ≤ (Real.log (2 * (P : ℝ)) / Real.log 2) * Real.log (n : ℝ) +
            (k : ℝ) * Real.log (n : ℝ) := by
          gcongr
      _ = (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ) := by ring
  have hmain : (Real.log 2 / 4) * ((2 : ℝ) ^ n * (n : ℝ)) ≤
      (d : ℝ) * ((Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ)) := by
    calc (Real.log 2 / 4) * ((2 : ℝ) ^ n * (n : ℝ))
        ≤ Real.log ((2 ^ n).factorial : ℝ) := log_two_pow_factorial_ge hn
      _ ≤ (d : ℝ) * Real.log ((b + 1 : ℕ) : ℝ) := hlog_le
      _ ≤ (d : ℝ) * ((Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ)) := by
          gcongr
  have hden_pos : 0 < (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ) :=
    mul_pos hcoeff_pos hlogn_pos
  have hdiv := (div_le_iff₀ hden_pos).mpr hmain
  have heq : (Real.log 2 / (4 * (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)))) *
        ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) =
      (Real.log 2 / 4) * ((2 : ℝ) ^ n * (n : ℝ)) /
        ((Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ)) * Real.log (n : ℝ)) := by
    field_simp
  rw [heq]
  exact hdiv

/-- **Lemma 6 (`main.tex:253-275`)**: given an elementary gate
library family `L`, if the number of one-gate circuits on `n` wires generated by `L n` is bounded
by a polynomial `P * n ^ k`, then in the worst case synthesizing an arbitrary `n`-bit reversible
function (even up to global phase) requires `Ω(2 ^ n * n / log n)` gates from `L n`. -/
theorem worst_case_lower_bound (L : ℕ → Set (Σ k, Gate k))
    (hfin : ∀ n, 2 ≤ n → Finite (OneGateCircuit n (L n)))
    (hpoly : ∃ P k : ℕ, 1 ≤ P ∧ 1 ≤ k ∧
      ∀ n, 2 ≤ n → Nat.card (OneGateCircuit n (L n)) ≤ P * n ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ,
      (∀ f : Equiv.Perm (Fin n → Bool),
        ∃ C : Circuit n, C.IsOver (L n) ∧ C.length ≤ d ∧ ComputesPermUpToPhase C f) →
      c * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) ≤ (d : ℝ) := by
  rcases hpoly with ⟨P, k, hP, hk, hb⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) := Real.log_pos (by linarith)
  refine ⟨Real.log 2 / (4 * (Real.log (2 * (P : ℝ)) / Real.log 2 + (k : ℝ))),
    by positivity, fun n hn d hsynth ↦ ?_⟩
  have hcount := factorial_le_one_add_card_pow (hfin n hn) hsynth
  exact lower_bound_from_counting hn hP hk (hb n hn) hcount

/-! ### Remarks 1 and 2: `mainGateLibrary`, `poly(n)` one- and two-qubit gates, and ancillas -/

private lemma card_oneGate_of_arity_le_two {n : ℕ} {L : Set (Σ k, Gate k)}
    (S₁ : Finset (Gate 1)) (S₂ : Finset (Gate 2))
    (hcover : ∀ g ∈ L, (∃ U ∈ S₁, g = ⟨1, U⟩) ∨ (∃ U ∈ S₂, g = ⟨2, U⟩)) :
    Finite (OneGateCircuit n L) ∧
      Nat.card (OneGateCircuit n L) ≤ S₁.card * n + S₂.card * n ^ 2 := by
  classical
  let Target := (S₁ × Fin n) ⊕ (S₂ × (Fin n × Fin n))
  let f : OneGateCircuit n L → Target := fun g ↦
    match g.1, g.2 with
    | ⟨1, gate, wires⟩, hm =>
      have hU : gate ∈ S₁ := by
        rcases hcover ⟨1, gate⟩ hm with ⟨V, hV, heq⟩ | ⟨_, _, heq⟩
        · have : gate = V := by simpa using heq
          rwa [this]
        · have : (1 : ℕ) = 2 := congrArg Sigma.fst heq
          omega
      Sum.inl (⟨gate, hU⟩, wires 0)
    | ⟨2, gate, wires⟩, hm =>
      have hU : gate ∈ S₂ := by
        rcases hcover ⟨2, gate⟩ hm with ⟨_, _, heq⟩ | ⟨V, hV, heq⟩
        · have : (2 : ℕ) = 1 := congrArg Sigma.fst heq
          omega
        · have : gate = V := by simpa using heq
          rwa [this]
      Sum.inr (⟨gate, hU⟩, (wires 0, wires 1))
    | ⟨0, gate, _⟩, hm =>
      False.elim (by
        rcases hcover ⟨0, gate⟩ hm with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · have : (0 : ℕ) = 1 := congrArg Sigma.fst heq; omega
        · have : (0 : ℕ) = 2 := congrArg Sigma.fst heq; omega)
    | ⟨k + 3, gate, _⟩, hm =>
      False.elim (by
        rcases hcover ⟨k + 3, gate⟩ hm with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
        · have : k + 3 = 1 := congrArg Sigma.fst heq; omega
        · have : k + 3 = 2 := congrArg Sigma.fst heq; omega)
  have hinj : Function.Injective f := by
    rintro ⟨⟨a₁, g₁, w₁⟩, hm₁⟩ ⟨⟨a₂, g₂, w₂⟩, hm₂⟩ heq
    apply Subtype.ext
    change PlacedGate.mk a₁ g₁ w₁ = PlacedGate.mk a₂ g₂ w₂
    rcases hcover ⟨a₁, g₁⟩ hm₁ with ⟨_, _, ha1⟩ | ⟨_, _, ha1⟩ <;>
    rcases hcover ⟨a₂, g₂⟩ hm₂ with ⟨_, _, ha2⟩ | ⟨_, _, ha2⟩
    · have e1 : a₁ = 1 := congrArg Sigma.fst ha1
      have e2 : a₂ = 1 := congrArg Sigma.fst ha2
      subst e1; subst e2
      dsimp only [f] at heq
      injection heq with hpair
      have hg : g₁ = g₂ := congrArg (fun p : S₁ × Fin n ↦ p.1.1) hpair
      have hw : w₁ 0 = w₂ 0 := congrArg Prod.snd hpair
      subst hg
      congr 1
      apply Function.Embedding.ext
      intro i
      rw [Fin.eq_zero i]
      exact hw
    · have e1 : a₁ = 1 := congrArg Sigma.fst ha1
      have e2 : a₂ = 2 := congrArg Sigma.fst ha2
      subst e1; subst e2
      dsimp only [f] at heq
      cases heq
    · have e1 : a₁ = 2 := congrArg Sigma.fst ha1
      have e2 : a₂ = 1 := congrArg Sigma.fst ha2
      subst e1; subst e2
      dsimp only [f] at heq
      cases heq
    · have e1 : a₁ = 2 := congrArg Sigma.fst ha1
      have e2 : a₂ = 2 := congrArg Sigma.fst ha2
      subst e1; subst e2
      dsimp only [f] at heq
      injection heq with hpair
      have hg : g₁ = g₂ := congrArg (fun p : S₂ × (Fin n × Fin n) ↦ p.1.1) hpair
      have hw0 : w₁ 0 = w₂ 0 := congrArg (fun p : S₂ × (Fin n × Fin n) ↦ p.2.1) hpair
      have hw1 : w₁ 1 = w₂ 1 := congrArg (fun p : S₂ × (Fin n × Fin n) ↦ p.2.2) hpair
      subst hg
      congr 1
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact hw0
      · exact hw1
  have hfin : Finite (OneGateCircuit n L) := Finite.of_injective f hinj
  refine ⟨hfin, ?_⟩
  have hcard := Nat.card_le_card_of_injective f hinj
  have htarget : Nat.card Target = S₁.card * n + S₂.card * n ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    simp [Target, sq]
  rwa [htarget] at hcard

/-- **Remark 1 (`main.tex:94-99`)**: `mainGateLibrary n` generates at most
`10 * n ^ 3` one-gate circuits on `n` wires (for all `n ≥ 1`), and therefore satisfies the
hypotheses of Lemma 6 (`worst_case_lower_bound`). -/
theorem mainGateLibrary_oneGate_poly (n : ℕ) (hn : 1 ≤ n) :
    Finite (OneGateCircuit n (mainGateLibrary n)) ∧
      Nat.card (OneGateCircuit n (mainGateLibrary n)) ≤ 10 * n ^ 3 := by
  classical
  let S₁ : Finset (Gate 1) := {Gate.not, gateS, Gate.phaseT, Gate.hadamard}
  let rxPos : Finset (Gate 2) :=
    (Finset.Icc 1 (n - 3)).image fun k ↦ Gate.controlled (gateRx (Real.pi / (2 : ℝ) ^ k))
  let rxNeg : Finset (Gate 2) :=
    (Finset.Icc 1 (n - 3)).image fun k ↦ Gate.controlled (gateRx (-(Real.pi / (2 : ℝ) ^ k)))
  let vPos : Finset (Gate 2) :=
    (Finset.Icc 1 (n - 2)).image fun i ↦ Gate.controlled (gateV i)
  let vNeg : Finset (Gate 2) :=
    (Finset.Icc 1 (n - 2)).image fun i ↦ Gate.controlled (gateV i)⁻¹
  let S₂ : Finset (Gate 2) :=
    {Gate.cnot, Gate.controlled (gateRx Real.pi)} ∪ rxPos ∪ rxNeg ∪ vPos ∪ vNeg
  have hcover : ∀ g ∈ mainGateLibrary n, (∃ U ∈ S₁, g = ⟨1, U⟩) ∨ (∃ U ∈ S₂, g = ⟨2, U⟩) := by
    intro g hg
    rw [mem_mainGateLibrary_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, hk1, hk2, rfl | rfl⟩ |
        ⟨i, hi1, hi2, rfl | rfl⟩
    · exact Or.inl ⟨Gate.not, by simp [S₁], rfl⟩
    · exact Or.inl ⟨gateS, by simp [S₁], rfl⟩
    · exact Or.inl ⟨Gate.phaseT, by simp [S₁], rfl⟩
    · exact Or.inl ⟨Gate.hadamard, by simp [S₁], rfl⟩
    · exact Or.inr ⟨Gate.cnot, by simp [S₂], rfl⟩
    · exact Or.inr ⟨Gate.controlled (gateRx Real.pi), by simp [S₂], rfl⟩
    · refine Or.inr ⟨Gate.controlled (gateRx (Real.pi / (2 : ℝ) ^ k)), ?_, rfl⟩
      simp only [S₂, Finset.mem_union]
      left; left; left; right
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
    · refine Or.inr ⟨Gate.controlled (gateRx (-(Real.pi / (2 : ℝ) ^ k))), ?_, rfl⟩
      simp only [S₂, Finset.mem_union]
      left; left; right
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
    · refine Or.inr ⟨Gate.controlled (gateV i), ?_, rfl⟩
      simp only [S₂, Finset.mem_union]
      left; right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
    · refine Or.inr ⟨Gate.controlled (gateV i)⁻¹, ?_, rfl⟩
      simp only [S₂, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
  rcases card_oneGate_of_arity_le_two (n := n) S₁ S₂ hcover with ⟨hfin, hcard⟩
  refine ⟨hfin, le_trans hcard ?_⟩
  have hS1 : S₁.card ≤ 4 := by
    have h1 :=
      Finset.card_insert_le Gate.not ({gateS, Gate.phaseT, Gate.hadamard} : Finset (Gate 1))
    have h2 := Finset.card_insert_le gateS ({Gate.phaseT, Gate.hadamard} : Finset (Gate 1))
    have h3 := Finset.card_insert_le Gate.phaseT ({Gate.hadamard} : Finset (Gate 1))
    have h4 : ({Gate.hadamard} : Finset (Gate 1)).card = 1 := Finset.card_singleton _
    dsimp only [S₁]
    omega
  have hrxP : rxPos.card ≤ n := by
    calc rxPos.card ≤ (Finset.Icc 1 (n - 3)).card := Finset.card_image_le
      _ ≤ n := by rw [Nat.card_Icc]; omega
  have hrxN : rxNeg.card ≤ n := by
    calc rxNeg.card ≤ (Finset.Icc 1 (n - 3)).card := Finset.card_image_le
      _ ≤ n := by rw [Nat.card_Icc]; omega
  have hvP : vPos.card ≤ n := by
    calc vPos.card ≤ (Finset.Icc 1 (n - 2)).card := Finset.card_image_le
      _ ≤ n := by rw [Nat.card_Icc]; omega
  have hvN : vNeg.card ≤ n := by
    calc vNeg.card ≤ (Finset.Icc 1 (n - 2)).card := Finset.card_image_le
      _ ≤ n := by rw [Nat.card_Icc]; omega
  have hpair : ({Gate.cnot, Gate.controlled (gateRx Real.pi)} : Finset (Gate 2)).card ≤ 2 := by
    have := Finset.card_insert_le Gate.cnot ({Gate.controlled (gateRx Real.pi)} : Finset (Gate 2))
    simp only [Finset.card_singleton] at this
    omega
  have hS2 : S₂.card ≤ 2 + 4 * n := by
    have h1 := Finset.card_union_le
      ({Gate.cnot, Gate.controlled (gateRx Real.pi)} : Finset (Gate 2)) rxPos
    have h2 := Finset.card_union_le
      (({Gate.cnot, Gate.controlled (gateRx Real.pi)} : Finset (Gate 2)) ∪ rxPos) rxNeg
    have h3 := Finset.card_union_le
      ((({Gate.cnot, Gate.controlled (gateRx Real.pi)} : Finset (Gate 2)) ∪ rxPos) ∪ rxNeg) vPos
    have h4 := Finset.card_union_le
      (((({Gate.cnot, Gate.controlled (gateRx Real.pi)} : Finset (Gate 2)) ∪ rxPos) ∪ rxNeg) ∪
        vPos) vNeg
    dsimp only [S₂]
    omega
  have hS1n : S₁.card * n ≤ 4 * n := Nat.mul_le_mul_right n hS1
  have hS2n : S₂.card * n ^ 2 ≤ (2 + 4 * n) * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hS2
  have hn1 : n ≤ n ^ 3 := by nlinarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hpow : (2 + 4 * n) * n ^ 2 = 2 * n ^ 2 + 4 * n ^ 3 := by ring
  calc S₁.card * n + S₂.card * n ^ 2
      ≤ 4 * n + (2 + 4 * n) * n ^ 2 := Nat.add_le_add hS1n hS2n
    _ = 4 * n + 2 * n ^ 2 + 4 * n ^ 3 := by rw [hpow]; ring
    _ ≤ 4 * n ^ 3 + 2 * n ^ 3 + 4 * n ^ 3 := by omega
    _ = 10 * n ^ 3 := by ring

/-- **Remark 2 (Part 1, `main.tex:277-279`)**: any gate library with polynomially many one-qubit
and two-qubit gates generates polynomially many one-gate circuits on `n` wires. -/
theorem poly_one_two_qubit_oneGate_poly (L : ℕ → Set (Σ k, Gate k))
    (P k : ℕ)
    (hcover : ∀ n, 1 ≤ n → ∃ (S₁ : Finset (Gate 1)) (S₂ : Finset (Gate 2)),
      S₁.card ≤ P * n ^ k ∧ S₂.card ≤ P * n ^ k ∧
      ∀ g ∈ L n, (∃ U ∈ S₁, g = ⟨1, U⟩) ∨ (∃ U ∈ S₂, g = ⟨2, U⟩)) :
    (∀ n, 1 ≤ n → Finite (OneGateCircuit n (L n))) ∧
    (∀ n, 1 ≤ n → Nat.card (OneGateCircuit n (L n)) ≤ (2 * P) * n ^ (k + 2)) := by
  constructor
  · intro n hn
    rcases hcover n hn with ⟨S₁, S₂, _, _, hc⟩
    exact (card_oneGate_of_arity_le_two S₁ S₂ hc).1
  · intro n hn
    rcases hcover n hn with ⟨S₁, S₂, h1, h2, hc⟩
    have hle := (card_oneGate_of_arity_le_two (n := n) S₁ S₂ hc).2
    have hn_le : n ≤ n ^ 2 := by nlinarith
    calc Nat.card (OneGateCircuit n (L n))
        ≤ S₁.card * n + S₂.card * n ^ 2 := hle
      _ ≤ (P * n ^ k) * n ^ 2 + (P * n ^ k) * n ^ 2 := by
          have ha : S₁.card * n ≤ (P * n ^ k) * n ^ 2 := Nat.mul_le_mul h1 hn_le
          have hb : S₂.card * n ^ 2 ≤ (P * n ^ k) * n ^ 2 := Nat.mul_le_mul_right _ h2
          omega
      _ = (2 * P) * n ^ (k + 2) := by
          rw [pow_add]
          ring

/-- A circuit on `n + a` wires computes `f : Equiv.Perm (Fin n → Bool)` using `a` ancillary bits
(up to global phase) if on every input `|x⟩ ⊗ |0^a⟩` it maps to `e^{i φ} |f x⟩ ⊗ |0^a⟩`. -/
@[nolint defsWithUnderscore]
def ComputesPermWithAncillas {n a : ℕ} (C : Circuit (n + a)) (f : Equiv.Perm (Fin n → Bool)) :
    Prop :=
  ∃ φ : ℝ, ∀ x : Fin n → Bool,
    C.eval (ket (fun i : Fin (n + a) ↦ if h : i.val < n then x ⟨i.val, h⟩ else false)) =
      Complex.exp (Complex.I * φ) •
        ket (fun i : Fin (n + a) ↦ if h : i.val < n then f x ⟨i.val, h⟩ else false)

private lemma computesPermWithAncillas_unique {n a : ℕ} {C : Circuit (n + a)}
    {f g : Equiv.Perm (Fin n → Bool)}
    (hf : ComputesPermWithAncillas C f) (hg : ComputesPermWithAncillas C g) : f = g := by
  rcases hf with ⟨φ, hφ⟩
  rcases hg with ⟨ψ, hψ⟩
  ext x i
  let y : Fin (n + a) → Bool := fun j ↦ if h : j.val < n then f x ⟨j.val, h⟩ else false
  let z : Fin (n + a) → Bool := fun j ↦ if h : j.val < n then g x ⟨j.val, h⟩ else false
  have heq : Complex.exp (Complex.I * φ) • ket y = Complex.exp (Complex.I * ψ) • ket z := by
    rw [← hφ x, hψ x]
  have hy := congrArg (fun v : Qubits (n + a) ↦ v.ofLp y) heq
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hy
  have hyz : y = z := by
    by_contra hne
    simp only [hne, ↓reduceIte, mul_zero] at hy
    exact Complex.exp_ne_zero _ hy
  have hi := congrFun hyz ⟨i.val, by omega⟩
  simpa [y, z, i.isLt] using hi

/-- **Remark 2 (Part 2, `main.tex:277-279`)**: the `Ω(2 ^ n * n / log n)` worst-case lower bound
still holds when `a(n) ≤ poly(n)` ancillary qubits are allowed. -/
theorem worst_case_lower_bound_with_poly_ancillas (L : ℕ → Set (Σ k, Gate k)) (a : ℕ → ℕ)
    (hfin : ∀ m, 2 ≤ m → Finite (OneGateCircuit m (L m)))
    (hpolyL : ∃ P k : ℕ, 1 ≤ P ∧ 1 ≤ k ∧
      ∀ m, 2 ≤ m → Nat.card (OneGateCircuit m (L m)) ≤ P * m ^ k)
    (hpolyA : ∃ A r : ℕ, 1 ≤ A ∧ ∀ n, 2 ≤ n → a n ≤ A * n ^ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ d : ℕ,
      (∀ f : Equiv.Perm (Fin n → Bool),
        ∃ C : Circuit (n + a n), C.IsOver (L (n + a n)) ∧ C.length ≤ d ∧
          ComputesPermWithAncillas C f) →
      c * ((2 : ℝ) ^ n * (n : ℝ) / Real.log (n : ℝ)) ≤ (d : ℝ) := by
  classical
  rcases hpolyL with ⟨P, k, hP, hk, hb⟩
  rcases hpolyA with ⟨A, r, hA, ha⟩
  let P' := P * (A + 1) ^ k
  let k' := k * (r + 1)
  have hP' : 1 ≤ P' := Nat.mul_pos hP (Nat.pow_pos (by omega))
  have hk' : 1 ≤ k' := Nat.mul_pos hk (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP'_pos : (1 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hP'
  have hlog2P'_pos : 0 < Real.log (2 * (P' : ℝ)) := Real.log_pos (by linarith)
  refine ⟨Real.log 2 / (4 * (Real.log (2 * (P' : ℝ)) / Real.log 2 + (k' : ℝ))),
    by positivity, fun n hn d hsynth ↦ ?_⟩
  let m := n + a n
  have hm : 2 ≤ m := by omega
  have _ : Finite (OneGateCircuit m (L m)) := hfin m hm
  let S := { C : Circuit m // C.length ≤ d ∧ C.IsOver (L m) }
  have _ : Finite S := finite_circuits_le d
  let pick : Equiv.Perm (Fin n → Bool) → S := fun f ↦
    let h := hsynth f
    ⟨h.choose, h.choose_spec.2.1, h.choose_spec.1⟩
  have hpick_inj : Function.Injective pick := by
    intro f₁ f₂ heq
    have hCeq : (hsynth f₁).choose = (hsynth f₂).choose := congrArg Subtype.val heq
    have h1 := (hsynth f₁).choose_spec.2.2
    have h2 := (hsynth f₂).choose_spec.2.2
    rw [hCeq] at h1
    exact computesPermWithAncillas_unique h1 h2
  have hperm_card : Nat.card (Equiv.Perm (Fin n → Bool)) = (2 ^ n).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hcount : (2 ^ n).factorial ≤ (Nat.card (OneGateCircuit m (L m)) + 1) ^ d := by
    calc (2 ^ n).factorial
        = Nat.card (Equiv.Perm (Fin n → Bool)) := hperm_card.symm
      _ ≤ Nat.card S := Nat.card_le_card_of_injective pick hpick_inj
      _ ≤ (Nat.card (OneGateCircuit m (L m)) + 1) ^ d := card_circuits_le_bound d
  have hm_le : m ≤ (A + 1) * n ^ (r + 1) := by
    have hn1 : n ≤ n ^ (r + 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnr : n ^ r ≤ n ^ (r + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ r)
    have ha' : a n ≤ A * n ^ (r + 1) := le_trans (ha n hn) (Nat.mul_le_mul_left A hnr)
    calc m = n + a n := rfl
      _ ≤ n ^ (r + 1) + A * n ^ (r + 1) := Nat.add_le_add hn1 ha'
      _ = (A + 1) * n ^ (r + 1) := by ring
  have hb' : Nat.card (OneGateCircuit m (L m)) ≤ P' * n ^ k' := by
    calc Nat.card (OneGateCircuit m (L m))
        ≤ P * m ^ k := hb m hm
      _ ≤ P * ((A + 1) * n ^ (r + 1)) ^ k := Nat.mul_le_mul_left P (Nat.pow_le_pow_left hm_le k)
      _ = P * ((A + 1) ^ k * (n ^ (r + 1)) ^ k) := by rw [mul_pow]
      _ = P' * n ^ k' := by rw [← pow_mul, mul_comm (r + 1) k, mul_assoc]
  exact lower_bound_from_counting hn hP' hk' hb' hcount

end Papers.arxiv_2302_06074
