module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Gates

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Gate Decompositions (Figs. 3–5 and Controlled Operations)

Exact circuit decompositions of Toffoli, Fredkin (CSWAP), `CR_y`, `CCR_y`, `CS`, and controlled-`H`
over `{U(2), CNOT}` and `{H, S, T, CNOT}`.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Matrix Real

/-! ### Fig. 3: Toffoli Decomposition Using `{H, S, T, CNOT}` -/

/-- Exact 15-gate Toffoli decomposition over `{H, T, T†, CNOT}` (Fig. 3, Shende--Markov 2008),
with each `T†` expanded to `circuitTdag` over `{H, S, T, CNOT}`. -/
@[expose] noncomputable def circuitToffoli {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Circuit n :=
  [place1 Gate.hadamard c, place2 Gate.cnot b c hbc] ++
  circuitTdag c ++
  [place2 Gate.cnot a c hac, place1 Gate.phaseT c, place2 Gate.cnot b c hbc] ++
  circuitTdag c ++
  [place2 Gate.cnot a c hac, place1 Gate.phaseT b, place1 Gate.phaseT c,
   place2 Gate.cnot a b hab, place1 Gate.hadamard c, place1 Gate.phaseT a] ++
  circuitTdag b ++
  [place2 Gate.cnot a b hab]

theorem circuitToffoli_eq {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    circuitToffoli a b c hab hac hbc =
      [place1 Gate.hadamard c, place2 Gate.cnot b c hbc] ++
      circuitTdag c ++
      [place2 Gate.cnot a c hac, place1 Gate.phaseT c, place2 Gate.cnot b c hbc] ++
      circuitTdag c ++
      [place2 Gate.cnot a c hac, place1 Gate.phaseT b, place1 Gate.phaseT c,
       place2 Gate.cnot a b hab, place1 Gate.hadamard c, place1 Gate.phaseT a] ++
      circuitTdag b ++
      [place2 Gate.cnot a b hab] := rfl

theorem circuitToffoli_length {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (circuitToffoli a b c hab hac hbc).length = 24 := rfl

theorem circuitToffoli_isOver_HSTCNOT {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.IsOver gateSetHSTCNOT (circuitToffoli a b c hab hac hbc) := by
  intro g hg
  simp only [circuitToffoli, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((((((h | h) | h) | h) | h) | h) | h)
  · rcases h with rfl | rfl
    · exact hadamard_mem_gateSetHSTCNOT
    · exact cnot_mem_gateSetHSTCNOT
  · exact circuitTdag_isOver_HSTCNOT c g h
  · rcases h with rfl | rfl | rfl
    · exact cnot_mem_gateSetHSTCNOT
    · exact phaseT_mem_gateSetHSTCNOT
    · exact cnot_mem_gateSetHSTCNOT
  · exact circuitTdag_isOver_HSTCNOT c g h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cnot_mem_gateSetHSTCNOT
    · exact phaseT_mem_gateSetHSTCNOT
    · exact phaseT_mem_gateSetHSTCNOT
    · exact cnot_mem_gateSetHSTCNOT
    · exact hadamard_mem_gateSetHSTCNOT
    · exact phaseT_mem_gateSetHSTCNOT
  · exact circuitTdag_isOver_HSTCNOT b g h
  · rcases h with rfl; exact cnot_mem_gateSetHSTCNOT

/-- Action of a placed `CNOT` on a basis state. -/
theorem place2_cnot_eval_ket {n : ℕ} (u v : Fin n) (huv : u ≠ v) (x : Fin n → Bool) :
    (place2 Gate.cnot u v huv).eval (ket x) = ket (Function.update x v (x v ^^ x u)) := by
  change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 u v huv)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hju : j = u
  · subst hju
    exact (splitEquiv_symm_apply_wire (wire2 j v huv) _ _ 0).trans
      (by rw [Function.update_of_ne huv]; rfl)
  · by_cases hjv : j = v
    · subst hjv
      exact (splitEquiv_symm_apply_wire (wire2 u j huv) _ _ 1).trans
        (by rw [Function.update_self]; rfl)
    · have hnot : ¬∃ i, wire2 u v huv i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hju hi.symm
        · exact hjv hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hjv]

/-- Action of a placed `Toffoli` on a basis state. -/
theorem place3_toffoli_eval_ket {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin n → Bool) :
    (place3 Gate.toffoli a b c hab hac hbc).eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  change (PlacedGate.mk 3 (Gate.ofPerm _) (wire3 a b c hab hac hbc)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hja : j = a
  · subst hja
    exact (splitEquiv_symm_apply_wire (wire3 j b c hab hac hbc) _ _ 0).trans
      (by rw [Function.update_of_ne hac]; rfl)
  · by_cases hjb : j = b
    · subst hjb
      exact (splitEquiv_symm_apply_wire (wire3 a j c hab hac hbc) _ _ 1).trans
        (by rw [Function.update_of_ne hbc]; rfl)
    · by_cases hjc : j = c
      · subst hjc
        exact (splitEquiv_symm_apply_wire (wire3 a b j hab hac hbc) _ _ 2).trans
          (by rw [Function.update_self]; rfl)
      · have hnot : ¬∃ i, wire3 a b c hab hac hbc i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hja hi.symm
          · exact hjb hi.symm
          · exact hjc hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
          Function.update_of_ne hjc]

private theorem place1_matrix_apply {n : ℕ} (U : Gate 1) (a : Fin n) (y x : Fin n → Bool) :
    ((place1 U a).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if (∀ j, j ≠ a → y j = x j) then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y a) (fun _ => x a)
      else 0 := by
  rw [place1_eq, PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 1, wire1 a i = j) → y j = x j) ↔ (∀ j, j ≠ a → y j = x j) := by
    constructor
    · intro h j hj; exact h j (fun ⟨_, heq⟩ => hj heq.symm)
    · intro h j hj; exact h j (fun heq => hj ⟨0, heq.symm⟩)
  have hcy : y ∘ wire1 a = fun _ => y a := rfl
  have hcx : x ∘ wire1 a = fun _ => x a := rfl
  rw [hcy, hcx]
  exact if_congr hiff rfl rfl

private theorem place2_matrix_apply {n : ℕ} (U : Gate 2) (a b : Fin n) (hab : a ≠ b)
    (y x : Fin n → Bool) :
    ((place2 U a b hab).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if (∀ j, j ≠ a → j ≠ b → y j = x j) then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ wire2 a b hab) (x ∘ wire2 a b hab)
      else 0 := by
  rw [place2_eq, PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 2, wire2 a b hab i = j) → y j = x j) ↔
      (∀ j, j ≠ a → j ≠ b → y j = x j) := by
    constructor
    · intro h j hja hjb
      refine h j fun ⟨i, hi⟩ => ?_
      fin_cases i
      · exact hja hi.symm
      · exact hjb hi.symm
    · intro h j hj
      exact h j (fun heq => hj ⟨0, heq.symm⟩) (fun heq => hj ⟨1, heq.symm⟩)
  exact if_congr hiff rfl rfl

private theorem place3_matrix_apply {n : ℕ} (U : Gate 3) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (y x : Fin n → Bool) :
    ((place3 U a b c hab hac hbc).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if (∀ j, j ≠ a → j ≠ b → j ≠ c → y j = x j) then
        (U : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
          (y ∘ wire3 a b c hab hac hbc) (x ∘ wire3 a b c hab hac hbc)
      else 0 := by
  rw [place3_eq, PlacedGate.matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 3, wire3 a b c hab hac hbc i = j) → y j = x j) ↔
      (∀ j, j ≠ a → j ≠ b → j ≠ c → y j = x j) := by
    constructor
    · intro h j hja hjb hjc
      refine h j fun ⟨i, hi⟩ => ?_
      fin_cases i
      · exact hja hi.symm
      · exact hjb hi.symm
      · exact hjc hi.symm
    · intro h j hj
      exact h j (fun e => hj ⟨0, e.symm⟩) (fun e => hj ⟨1, e.symm⟩) (fun e => hj ⟨2, e.symm⟩)
  exact if_congr hiff rfl rfl

/-- Action of a placed controlled 1-qubit gate on a basis state. -/
theorem place2_controlled_eval_ket {n : ℕ} (V : Gate 1) (a b : Fin n) (hab : a ≠ b)
    (x : Fin n → Bool) :
    (place2 (Gate.controlled V) a b hab).eval (ket x) =
      if x a then (place1 V b).eval (ket x) else ket x := by
  by_cases hxa : x a = true
  · rw [ite_eq_left hxa]
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.eval_ket_apply,
      place2_matrix_apply, place1_matrix_apply]
    by_cases hoff2 : ∀ j, j ≠ a → j ≠ b → y j = x j
    · by_cases hya : y a = x a
      · have hoff1 : ∀ j, j ≠ b → y j = x j := fun j hjb =>
          if hja : j = a then hja ▸ hya else hoff2 j hja hjb
        rw [ite_eq_left hoff2, ite_eq_left hoff1]
        simp [Gate.controlled_apply, hya, hxa]
      · have hnot1 : ¬∀ j, j ≠ b → y j = x j := fun h => hya (h a hab)
        rw [ite_eq_left hoff2, ite_eq_right hnot1]
        simp [Gate.controlled_apply, hya]
    · have hnot1 : ¬∀ j, j ≠ b → y j = x j := fun h => hoff2 fun j _ hjb => h j hjb
      rw [ite_eq_right hoff2, ite_eq_right hnot1]
  · rw [ite_eq_right hxa]
    have hxf : x a = false := Bool.eq_false_iff.mpr hxa
    ext y
    rw [PlacedGate.eval_ket_apply, place2_matrix_apply, ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp [Gate.controlled_apply, hxf]
    · by_cases hoff2 : ∀ j, j ≠ a → j ≠ b → y j = x j
      · rw [ite_eq_left hoff2, ite_eq_right hyx]
        simp only [Gate.controlled_apply, Function.comp_apply,
          wire2_apply_zero, wire2_apply_one, hxf, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hya hyb
        · exfalso; apply hyx; funext j
          by_cases hja : j = a
          · exact hja ▸ hya.trans hxf.symm
          · by_cases hjb : j = b
            · exact hjb ▸ hyb
            · exact hoff2 j hja hjb
        · simp [hyb]
        · rfl
      · rw [ite_eq_right hoff2, ite_eq_right hyx]

/-- Action of a placed diagonal 1-qubit gate on a basis state. -/
theorem place1_diag_eval_ket {n : ℕ} (U : Gate 1) (d : Bool → ℂ)
    (hU : ∀ y x : Fin 1 → Bool,
      (U : Matrix _ _ ℂ) y x = if y 0 = x 0 then d (x 0) else 0)
    (a : Fin n) (x : Fin n → Bool) :
    (place1 U a).eval (ket x) = d (x a) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, place1_matrix_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx; simp [hU]
  · by_cases hoff : ∀ j, j ≠ a → y j = x j
    · have hne : y a ≠ x a := fun ha => hyx (funext fun j =>
        if hja : j = a then hja ▸ ha else hoff j hja)
      rw [ite_eq_left hoff, ite_eq_right hyx]
      simp [hU, hne]
    · rw [ite_eq_right hoff, ite_eq_right hyx]; simp

/-- Action of a placed `H` gate on a basis state. -/
theorem place1_hadamard_eval_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (place1 Gate.hadamard a).eval (ket x) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update x a false) +
          (if x a then (-1 : ℂ) else 1) • ket (Function.update x a true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, place1_matrix_apply]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    ket_apply]
  by_cases hoff : ∀ j, j ≠ a → y j = x j
  · have hfa : (y = Function.update x a false) ↔ y a = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simpa using ha
        · rw [Function.update_of_ne hja]; exact hoff j hja
    have hta : (y = Function.update x a true) ↔ y a = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simpa using ha
        · rw [Function.update_of_ne hja]; exact hoff j hja
    rw [ite_eq_left hoff]
    simp only [Gate.hadamard_apply, hfa, hta]
    cases hy : y a <;> cases hx : x a <;> simp
  · have h1 : y ≠ Function.update x a false := fun h => hoff fun j hj => by
      rw [h, Function.update_of_ne hj]
    have h2 : y ≠ Function.update x a true := fun h => hoff fun j hj => by
      rw [h, Function.update_of_ne hj]
    rw [ite_eq_right hoff, ite_eq_right h1, ite_eq_right h2]; simp

theorem circuitToffoli_matrix {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.matrix (circuitToffoli a b c hab hac hbc) =
      (place3 Gate.toffoli a b c hab hac hbc).matrix := by
  have hT (u : Fin n) (x : Fin n → Bool) :
      (place1 Gate.phaseT u).eval (ket x) =
        (if x u then Complex.exp (Complex.I * (π / 4)) else 1) • ket x :=
    place1_diag_eval_ket Gate.phaseT
      (fun b => if b then Complex.exp (Complex.I * (π / 4)) else 1)
      (fun y x => Gate.phaseT_apply y x) u x
  have hTd (u : Fin n) (x : Fin n → Bool) :
      Circuit.eval (circuitTdag u) (ket x) =
        (if x u then Complex.exp (-Complex.I * (π / 4)) else 1) • ket x := by
    have hm : Circuit.eval (circuitTdag u) (ket x) = (place1 gateTdag u).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, circuitTdag_matrix]
    rw [hm]
    exact place1_diag_eval_ket gateTdag
      (fun b => if b then Complex.exp (-Complex.I * (π / 4)) else 1)
      (fun y x => gateTdag_apply y x) u x
  -- Middle phase block between the two Hadamards on `c` acts as `CCZ` on basis states
  let mid : Circuit n :=
    [place2 Gate.cnot b c hbc] ++ circuitTdag c ++
    [place2 Gate.cnot a c hac, place1 Gate.phaseT c, place2 Gate.cnot b c hbc] ++
    circuitTdag c ++
    [place2 Gate.cnot a c hac, place1 Gate.phaseT b, place1 Gate.phaseT c,
     place2 Gate.cnot a b hab]
  let tail : Circuit n :=
    [place1 Gate.phaseT a] ++ circuitTdag b ++ [place2 Gate.cnot a b hab]
  have hphase_id (ba bb bc : Bool) :
      (if ba then Complex.exp (Complex.I * (π / 4)) else 1) *
      (if bb ^^ ba then Complex.exp (-Complex.I * (π / 4)) else 1) *
      (if bc then Complex.exp (Complex.I * (π / 4)) else 1) *
      (if bb then Complex.exp (Complex.I * (π / 4)) else 1) *
      (if bc ^^ ba then Complex.exp (-Complex.I * (π / 4)) else 1) *
      (if bc ^^ bb ^^ ba then Complex.exp (Complex.I * (π / 4)) else 1) *
      (if bc ^^ bb then Complex.exp (-Complex.I * (π / 4)) else 1) =
      if ba && bb && bc then (-1 : ℂ) else 1 := by
    cases ba <;> cases bb <;> cases bc <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false,
        Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_one, ← Complex.exp_add]
    all_goals
      ring_nf
      simp [Complex.exp_zero, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I]
  have hmid_ket (z : Fin n → Bool) :
      Circuit.eval (mid ++ [place1 Gate.hadamard c] ++ tail) (ket z) =
        (if z a && z b && z c then (-1 : ℂ) else 1) •
          (place1 Gate.hadamard c).eval (ket z) := by
    have h1 : Circuit.eval mid (ket z) =
        ((if z c then Complex.exp (Complex.I * (π / 4)) else 1) *
         (if z b then Complex.exp (Complex.I * (π / 4)) else 1) *
         (if z c ^^ z a then Complex.exp (-Complex.I * (π / 4)) else 1) *
         (if z c ^^ z b ^^ z a then Complex.exp (Complex.I * (π / 4)) else 1) *
         (if z c ^^ z b then Complex.exp (-Complex.I * (π / 4)) else 1)) •
        ket (Function.update z b (z b ^^ z a)) := by
      simp only [mid, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
        place2_cnot_eval_ket, hT, hTd, map_smul, smul_smul]
      simp only [Function.update_self, Function.update_of_ne hac,
        Function.update_of_ne hbc, Function.update_idem]
      have hx2 : (z c ^^ z b ^^ z a ^^ z b ^^ z a) = z c := by
        cases z a <;> cases z b <;> cases z c <;> rfl
      have hx1 : (z c ^^ z b ^^ z a ^^ z b) = (z c ^^ z a) := by
        cases z a <;> cases z b <;> cases z c <;> rfl
      rw [hx2, hx1, Function.update_eq_self]
      congr 1; ring
    have htail_ket (w : Fin n → Bool) :
        Circuit.eval tail (ket w) =
          ((if w a then Complex.exp (Complex.I * (π / 4)) else 1) *
           (if w b then Complex.exp (-Complex.I * (π / 4)) else 1)) •
          ket (Function.update w b (w b ^^ w a)) := by
      simp only [tail, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
        place2_cnot_eval_ket, hT, hTd, map_smul, smul_smul]
    rw [Circuit.eval_append (mid ++ [place1 Gate.hadamard c]) tail,
      Circuit.eval_append mid [place1 Gate.hadamard c], h1]
    simp only [Circuit.eval_cons, Circuit.eval_nil, map_smul]
    rw [place1_hadamard_eval_ket]
    simp only [map_smul, map_add, htail_ket]
    simp only [Function.update_of_ne hac, Function.update_of_ne hbc,
      Function.update_of_ne hbc.symm, Function.update_of_ne hab, Function.update_self]
    have hbb : (z b ^^ z a ^^ z a) = z b := by cases z a <;> cases z b <;> rfl
    have hcomm1 : Function.update (Function.update (Function.update z b (z b ^^ z a)) c false)
        b (z b ^^ z a ^^ z a) = Function.update z c false := by
      rw [hbb, Function.update_comm hbc.symm, Function.update_idem, Function.update_eq_self]
    have hcomm2 : Function.update (Function.update (Function.update z b (z b ^^ z a)) c true)
        b (z b ^^ z a ^^ z a) = Function.update z c true := by
      rw [hbb, Function.update_comm hbc.symm, Function.update_idem, Function.update_eq_self]
    rw [hcomm1, hcomm2, place1_hadamard_eval_ket]
    have hcoef := hphase_id (z a) (z b) (z c)
    rw [smul_comm (if z c = true then (-1 : ℂ) else 1), ← smul_add, smul_smul, smul_smul,
      smul_smul]
    congr 1
    calc _ = ((Real.sqrt 2)⁻¹ : ℂ) *
          ((if z a then Complex.exp (Complex.I * (π / 4)) else 1) *
           (if z b ^^ z a then Complex.exp (-Complex.I * (π / 4)) else 1) *
           (if z c then Complex.exp (Complex.I * (π / 4)) else 1) *
           (if z b then Complex.exp (Complex.I * (π / 4)) else 1) *
           (if z c ^^ z a then Complex.exp (-Complex.I * (π / 4)) else 1) *
           (if z c ^^ z b ^^ z a then Complex.exp (Complex.I * (π / 4)) else 1) *
           (if z c ^^ z b then Complex.exp (-Complex.I * (π / 4)) else 1)) := by ring
      _ = _ := by rw [hcoef]; ring
  have hfull : Circuit.matrix (circuitToffoli a b c hab hac hbc) =
      Circuit.matrix [place3 Gate.toffoli a b c hab hac hbc] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    have hdecomp : circuitToffoli a b c hab hac hbc =
        [place1 Gate.hadamard c] ++ (mid ++ [place1 Gate.hadamard c] ++ tail) := by
      simp [circuitToffoli, mid, tail, List.append_assoc]
    rw [hdecomp, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      place1_hadamard_eval_ket]
    simp only [map_smul, map_add, hmid_ket, place1_hadamard_eval_ket]
    simp only [Function.update_self, Function.update_of_ne hac,
      Function.update_of_ne hbc, Function.update_idem,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [Circuit.eval_cons, Circuit.eval_nil, place3_toffoli_eval_ket]
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext y
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ket_apply]
    cases hxa : x a <;> cases hxb : x b <;> cases hxc : x c
    all_goals
      simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.true_xor,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      have hupd_eq : Function.update x c (x c) = x := Function.update_eq_self c x
      rw [hxc] at hupd_eq
      ring_nf
      simp only [show ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 by rw [sq]; exact h2]
      ring
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

/-! ### Fig. 4: Fredkin (CSWAP) Decomposition Using CNOT & Toffoli -/

/-- Action of a placed Fredkin (CSWAP) gate on a basis state. -/
theorem place3_fredkin_eval_ket {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin n → Bool) :
    (place3 gateFredkin a b c hab hac hbc).eval (ket x) =
      if x a then ket (Function.update (Function.update x b (x c)) c (x b)) else ket x := by
  change (PlacedGate.mk 3 (Gate.ofPerm _) (wire3 a b c hab hac hbc)).eval (ket x) = _
  rw [PlacedGate.eval_ofPerm_ket]
  split_ifs with hxa
  · congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      exact (splitEquiv_symm_apply_wire (wire3 j b c hab hac hbc) _ _ 0).trans
        (by rw [Function.update_of_ne hac, Function.update_of_ne hab]
            change (if x j then _ else _) = _; rw [ite_eq_left hxa]; rfl)
    · by_cases hjb : j = b
      · subst hjb
        exact (splitEquiv_symm_apply_wire (wire3 a j c hab hac hbc) _ _ 1).trans
          (by rw [Function.update_of_ne hbc, Function.update_self]
              change (if x a then _ else _) = _; rw [ite_eq_left hxa]; rfl)
      · by_cases hjc : j = c
        · subst hjc
          exact (splitEquiv_symm_apply_wire (wire3 a b j hab hac hbc) _ _ 2).trans
            (by rw [Function.update_self]
                change (if x a then _ else _) = _; rw [ite_eq_left hxa]; rfl)
        · have hnot : ¬∃ i, wire3 a b c hab hac hbc i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm
            · exact hjc hi.symm
          rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
            Function.update_of_ne hjc, Function.update_of_ne hjb]
  · congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      exact (splitEquiv_symm_apply_wire (wire3 j b c hab hac hbc) _ _ 0).trans
        (by change (if x j then _ else _) = _; rw [ite_eq_right hxa]; rfl)
    · by_cases hjb : j = b
      · subst hjb
        exact (splitEquiv_symm_apply_wire (wire3 a j c hab hac hbc) _ _ 1).trans
          (by change (if x a then _ else _) = _; rw [ite_eq_right hxa]; rfl)
      · by_cases hjc : j = c
        · subst hjc
          exact (splitEquiv_symm_apply_wire (wire3 a b j hab hac hbc) _ _ 2).trans
            (by change (if x a then _ else _) = _; rw [ite_eq_right hxa]; rfl)
        · have hnot : ¬∃ i, wire3 a b c hab hac hbc i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm
            · exact hjc hi.symm
          rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd]

/-- Fig. 4: Fredkin (CSWAP) decomposed into `CNOT(c, b) · Toffoli(a, b, c) · CNOT(c, b)`
expanded into `{H, S, T, CNOT}`. -/
@[expose] noncomputable def circuitFredkin {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Circuit n :=
  [place2 Gate.cnot c b hbc.symm] ++
  circuitToffoli a b c hab hac hbc ++
  [place2 Gate.cnot c b hbc.symm]

theorem circuitFredkin_eq {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    circuitFredkin a b c hab hac hbc =
      [place2 Gate.cnot c b hbc.symm] ++
      circuitToffoli a b c hab hac hbc ++
      [place2 Gate.cnot c b hbc.symm] := rfl

theorem circuitFredkin_length {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (circuitFredkin a b c hab hac hbc).length = 26 := rfl

theorem circuitFredkin_isOver_HSTCNOT {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.IsOver gateSetHSTCNOT (circuitFredkin a b c hab hac hbc) := by
  intro g hg
  simp only [circuitFredkin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | h) | rfl
  · exact cnot_mem_gateSetHSTCNOT
  · exact circuitToffoli_isOver_HSTCNOT a b c hab hac hbc g h
  · exact cnot_mem_gateSetHSTCNOT

theorem circuitFredkin_matrix {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.matrix (circuitFredkin a b c hab hac hbc) =
      (place3 gateFredkin a b c hab hac hbc).matrix := by
  have hfull : Circuit.matrix (circuitFredkin a b c hab hac hbc) =
      Circuit.matrix [place3 gateFredkin a b c hab hac hbc] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    simp only [circuitFredkin, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    have htoff : Circuit.eval (circuitToffoli a b c hab hac hbc) =
        (place3 Gate.toffoli a b c hab hac hbc).eval := by
      ext v y
      simp [Circuit.eval, PlacedGate.eval, circuitToffoli_matrix]
    rw [htoff, place2_cnot_eval_ket, place3_toffoli_eval_ket, place2_cnot_eval_ket,
      place3_fredkin_eval_ket]
    split_ifs with hxa
    · congr 1; funext j
      by_cases hjb : j = b
      · subst hjb
        simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hbc,
          Function.update_of_ne hbc.symm, hxa, Bool.true_and]
        cases x j <;> cases x c <;> rfl
      · by_cases hjc : j = c
        · subst hjc
          simp only [Function.update_self, Function.update_of_ne hab,
            Function.update_of_ne hbc, Function.update_of_ne hbc.symm, hxa, Bool.true_and]
          cases x b <;> cases x j <;> rfl
        · simp [Function.update_of_ne hjb, Function.update_of_ne hjc]
    · have hxf : x a = false := Bool.eq_false_iff.mpr hxa
      congr 1; funext j
      by_cases hjb : j = b
      · subst hjb
        simp only [Function.update_self, Function.update_of_ne hab,
          Function.update_of_ne hbc, Function.update_of_ne hbc.symm,
          hxf, Bool.false_and, Bool.xor_false]
        cases x j <;> cases x c <;> rfl
      · by_cases hjc : j = c
        · subst hjc
          simp [Function.update_self, Function.update_of_ne hab,
            Function.update_of_ne hbc, Function.update_of_ne hbc.symm, hxf]
        · simp [Function.update_of_ne hjb, Function.update_of_ne hjc]
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

/-! ### Fig. 5: Controlled `R_y` and Doubly-Controlled `R_y` Decompositions -/

/-- Fig. 5 top: `CR_y(θ)` decomposed into `CNOT`, `R_y(-θ/2)`, `CNOT`, `R_y(θ/2)`. -/
@[expose] noncomputable def circuitCRy {n : ℕ} (θ : ℝ) (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  [place2 Gate.cnot a b hab, place1 (gateRy (-θ / 2)) b,
   place2 Gate.cnot a b hab, place1 (gateRy (θ / 2)) b]

theorem circuitCRy_isOver_U2CNOT {n : ℕ} (θ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetU2CNOT (circuitCRy θ a b hab) := by
  intro g hg
  simp only [circuitCRy, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact cnot_mem_gateSetU2CNOT
  · exact mem_gateSetU2CNOT_single _
  · exact cnot_mem_gateSetU2CNOT
  · exact mem_gateSetU2CNOT_single _

/-- Action of a placed `gateRy θ` on a basis state. -/
theorem place1_gateRy_eval_ket {n : ℕ} (θ : ℝ) (a : Fin n) (x : Fin n → Bool) :
    (place1 (gateRy θ) a).eval (ket x) =
      (if x a then (-Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ)) •
        ket (Function.update x a false) +
      (if x a then (Real.cos (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ)) •
        ket (Function.update x a true) := by
  ext y
  rw [PlacedGate.eval_ket_apply, place1_matrix_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases hoff : ∀ j, j ≠ a → y j = x j
  · have hfa : (y = Function.update x a false) ↔ y a = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simpa using ha
        · rw [Function.update_of_ne hja]; exact hoff j hja
    have hta : (y = Function.update x a true) ↔ y a = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro ha; funext j; by_cases hja : j = a
        · subst hja; simpa using ha
        · rw [Function.update_of_ne hja]; exact hoff j hja
    rw [ite_eq_left hoff]
    simp only [gateRy_apply, hfa, hta]
    cases hy : y a <;> cases hx : x a <;> simp
  · have h1 : y ≠ Function.update x a false := fun h => hoff fun j hj => by
      rw [h, Function.update_of_ne hj]
    have h2 : y ≠ Function.update x a true := fun h => hoff fun j hj => by
      rw [h, Function.update_of_ne hj]
    rw [ite_eq_right hoff, ite_eq_right h1, ite_eq_right h2]; simp

/-- Action of a placed `gateCRy θ` on a basis state. -/
theorem place2_gateCRy_eval_ket {n : ℕ} (θ : ℝ) (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    (place2 (gateCRy θ) a b hab).eval (ket x) =
      if x a then (place1 (gateRy θ) b).eval (ket x) else ket x :=
  place2_controlled_eval_ket (gateRy θ) a b hab x

theorem circuitCRy_matrix {n : ℕ} (θ : ℝ) (a b : Fin n) (hab : a ≠ b) :
    Circuit.matrix (circuitCRy θ a b hab) = (place2 (gateCRy θ) a b hab).matrix := by
  have hfull : Circuit.matrix (circuitCRy θ a b hab) =
      Circuit.matrix [place2 (gateCRy θ) a b hab] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    simp only [circuitCRy, Circuit.eval_cons, Circuit.eval_nil, place2_cnot_eval_ket,
      place1_gateRy_eval_ket, place2_gateCRy_eval_ket, map_add, map_smul,
      Function.update_self, Function.update_of_ne hab, Function.update_idem]
    have hcos_neg : Real.cos (-θ / 2 / 2) = Real.cos (θ / 4) := by
      rw [show -θ / 2 / 2 = -(θ / 4) by ring, Real.cos_neg]
    have hsin_neg : Real.sin (-θ / 2 / 2) = -Real.sin (θ / 4) := by
      rw [show -θ / 2 / 2 = -(θ / 4) by ring, Real.sin_neg]
    have hq : θ / 2 / 2 = θ / 4 := by ring
    have h2cos : Real.cos (θ / 2) = Real.cos (θ / 4) ^ 2 - Real.sin (θ / 4) ^ 2 := by
      rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul']
    have h2sin : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
      rw [show θ / 2 = 2 * (θ / 4) by ring, Real.sin_two_mul]
    have hcs : Real.cos (θ / 4) ^ 2 + Real.sin (θ / 4) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 4)
    ext y
    cases hxa : x a <;> cases hxb : x b
    all_goals
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hcos_neg, hsin_neg, hq,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hupd : Function.update x b (x b) = x := Function.update_eq_self b x
      rw [hxb] at hupd
      rw [hupd]
      simp only [h2cos, h2sin, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      have hcsC : (Real.cos (θ / 4) : ℂ) ^ 2 + (Real.sin (θ / 4) : ℂ) ^ 2 = 1 := by
        exact_mod_cast hcs
      first
      | linear_combination (if y = x then (1 : ℂ) else 0) * hcsC
      | ring
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

/-- Fig. 5 bottom: `CCR_y(θ)` decomposed into `Toffoli`, `R_y(-θ/2)`, `Toffoli`, `R_y(θ/2)`
(with `Toffoli` expanded into `{H, S, T, CNOT}`, so the whole circuit is over `{U(2), CNOT}`). -/
@[expose] noncomputable def circuitCCRy {n : ℕ} (θ : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Circuit n :=
  circuitToffoli a b c hab hac hbc ++
  [place1 (gateRy (-θ / 2)) c] ++
  circuitToffoli a b c hab hac hbc ++
  [place1 (gateRy (θ / 2)) c]

theorem circuitCCRy_isOver_U2CNOT {n : ℕ} (θ : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.IsOver gateSetU2CNOT (circuitCCRy θ a b c hab hac hbc) := by
  intro g hg
  simp only [circuitCCRy, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((h | rfl) | h) | rfl
  · exact gateSetHSTCNOT_subset_U2CNOT (circuitToffoli_isOver_HSTCNOT a b c hab hac hbc g h)
  · exact mem_gateSetU2CNOT_single _
  · exact gateSetHSTCNOT_subset_U2CNOT (circuitToffoli_isOver_HSTCNOT a b c hab hac hbc g h)
  · exact mem_gateSetU2CNOT_single _

/-- Action of a placed `gateCC V` on a basis state. -/
theorem place3_gateCC_eval_ket {n : ℕ} (V : Gate 1) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin n → Bool) :
    (place3 (gateCC V) a b c hab hac hbc).eval (ket x) =
      if x a && x b then (place1 V c).eval (ket x) else ket x := by
  by_cases hxab : (x a && x b) = true
  · rw [ite_eq_left hxab]
    ext y
    rw [PlacedGate.eval_ket_apply, PlacedGate.eval_ket_apply,
      place3_matrix_apply, place1_matrix_apply]
    by_cases hoff3 : ∀ j, j ≠ a → j ≠ b → j ≠ c → y j = x j
    · by_cases hyab : y a = x a ∧ y b = x b
      · have hoff1 : ∀ j, j ≠ c → y j = x j := fun j hjc =>
          if hja : j = a then hja ▸ hyab.1
          else if hjb : j = b then hjb ▸ hyab.2
          else hoff3 j hja hjb hjc
        rw [ite_eq_left hoff3, ite_eq_left hoff1]
        simp [gateCC_apply, hyab, hxab]
      · have hnot1 : ¬∀ j, j ≠ c → y j = x j := fun h => hyab ⟨h a hac, h b hbc⟩
        rw [ite_eq_left hoff3, ite_eq_right hnot1]
        simp [gateCC_apply, hyab]
    · have hnot1 : ¬∀ j, j ≠ c → y j = x j := fun h => hoff3 fun j _ _ hjc => h j hjc
      rw [ite_eq_right hoff3, ite_eq_right hnot1]
  · rw [ite_eq_right hxab]
    have hxf : (x a && x b) = false := Bool.eq_false_iff.mpr hxab
    ext y
    rw [PlacedGate.eval_ket_apply, place3_matrix_apply, ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp [gateCC_apply, hxf]
    · by_cases hoff3 : ∀ j, j ≠ a → j ≠ b → j ≠ c → y j = x j
      · rw [ite_eq_left hoff3, ite_eq_right hyx]
        simp only [gateCC_apply, Function.comp_apply,
          wire3_apply_zero, wire3_apply_one, wire3_apply_two, hxf, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hyab hyc
        · exfalso; apply hyx; funext j
          by_cases hja : j = a
          · exact hja ▸ hyab.1
          · by_cases hjb : j = b
            · exact hjb ▸ hyab.2
            · by_cases hjc : j = c
              · exact hjc ▸ hyc
              · exact hoff3 j hja hjb hjc
        · simp [hyc]
        · rfl
      · rw [ite_eq_right hoff3, ite_eq_right hyx]

theorem circuitCCRy_matrix {n : ℕ} (θ : ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Circuit.matrix (circuitCCRy θ a b c hab hac hbc) =
      (place3 (gateCCRy θ) a b c hab hac hbc).matrix := by
  have hfull : Circuit.matrix (circuitCCRy θ a b c hab hac hbc) =
      Circuit.matrix [place3 (gateCCRy θ) a b c hab hac hbc] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    have htoff : Circuit.eval (circuitToffoli a b c hab hac hbc) =
        (place3 Gate.toffoli a b c hab hac hbc).eval := by
      ext v y; simp [Circuit.eval, PlacedGate.eval, circuitToffoli_matrix]
    simp only [circuitCCRy, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      htoff, place3_toffoli_eval_ket, place1_gateRy_eval_ket, gateCCRy_eq, place3_gateCC_eval_ket,
      map_add, map_smul, Function.update_self, Function.update_of_ne hac,
      Function.update_of_ne hbc, Function.update_idem]
    have hcos_neg : Real.cos (-θ / 2 / 2) = Real.cos (θ / 4) := by
      rw [show -θ / 2 / 2 = -(θ / 4) by ring, Real.cos_neg]
    have hsin_neg : Real.sin (-θ / 2 / 2) = -Real.sin (θ / 4) := by
      rw [show -θ / 2 / 2 = -(θ / 4) by ring, Real.sin_neg]
    have hq : θ / 2 / 2 = θ / 4 := by ring
    have h2cos : Real.cos (θ / 2) = Real.cos (θ / 4) ^ 2 - Real.sin (θ / 4) ^ 2 := by
      rw [show θ / 2 = 2 * (θ / 4) by ring, Real.cos_two_mul']
    have h2sin : Real.sin (θ / 2) = 2 * Real.sin (θ / 4) * Real.cos (θ / 4) := by
      rw [show θ / 2 = 2 * (θ / 4) by ring, Real.sin_two_mul]
    have hcsC : (Real.cos (θ / 4) : ℂ) ^ 2 + (Real.sin (θ / 4) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 4)
    ext y
    cases hxab : (x a && x b) <;> cases hxc : x c
    all_goals
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hcos_neg, hsin_neg, hq,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hupd : Function.update x c (x c) = x := Function.update_eq_self c x
      rw [hxc] at hupd
      rw [hupd]
      simp only [h2cos, h2sin, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      first
      | linear_combination (if y = x then (1 : ℂ) else 0) * hcsC
      | ring
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

/-! ### Exact `{H, S, T, CNOT}` Decompositions for `CS` and `CH` -/

/-- Exact circuit for controlled-`S` (`CS`) over `{H, S, T, CNOT}`:
`CNOT(a, b) · T†(b) · CNOT(a, b) · T(a) · T(b)`. -/
@[expose] noncomputable def circuitCS {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  [place2 Gate.cnot a b hab] ++ circuitTdag b ++
  [place2 Gate.cnot a b hab, place1 Gate.phaseT a, place1 Gate.phaseT b]

theorem circuitCS_eq {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    circuitCS a b hab =
      [place2 Gate.cnot a b hab] ++ circuitTdag b ++
      [place2 Gate.cnot a b hab, place1 Gate.phaseT a, place1 Gate.phaseT b] := rfl

theorem circuitCS_length {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (circuitCS a b hab).length = 8 := rfl

theorem circuitCS_isOver_HSTCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetHSTCNOT (circuitCS a b hab) := by
  intro g hg
  simp only [circuitCS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | h) | (rfl | rfl | rfl)
  · exact cnot_mem_gateSetHSTCNOT
  · exact circuitTdag_isOver_HSTCNOT b g h
  · exact cnot_mem_gateSetHSTCNOT
  · exact phaseT_mem_gateSetHSTCNOT
  · exact phaseT_mem_gateSetHSTCNOT

theorem circuitCS_eval_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    Circuit.eval (circuitCS a b hab) (ket x) =
      (if x a && x b then Complex.I else 1) • ket x := by
  have hT (u : Fin n) (z : Fin n → Bool) :
      (place1 Gate.phaseT u).eval (ket z) =
        (if z u then Complex.exp (Complex.I * (π / 4)) else 1) • ket z :=
    place1_diag_eval_ket Gate.phaseT
      (fun b => if b then Complex.exp (Complex.I * (π / 4)) else 1)
      (fun y x => Gate.phaseT_apply y x) u z
  have hTd (u : Fin n) (z : Fin n → Bool) :
      Circuit.eval (circuitTdag u) (ket z) =
        (if z u then Complex.exp (-Complex.I * (π / 4)) else 1) • ket z := by
    have hm : Circuit.eval (circuitTdag u) (ket z) = (place1 gateTdag u).eval (ket z) := by
      simp [Circuit.eval, PlacedGate.eval, circuitTdag_matrix]
    rw [hm]
    exact place1_diag_eval_ket gateTdag
      (fun b => if b then Complex.exp (-Complex.I * (π / 4)) else 1)
      (fun y x => gateTdag_apply y x) u z
  simp only [circuitCS, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
    place2_cnot_eval_ket, hT, hTd, map_smul, smul_smul,
    Function.update_self, Function.update_of_ne hab, Function.update_idem]
  have hx : (x b ^^ x a ^^ x a) = x b := by cases x a <;> cases x b <;> rfl
  rw [hx, Function.update_eq_self]
  congr 1
  have hpm : Complex.exp (-(Complex.I * ((π : ℂ) / 4))) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (Complex.I * ((π : ℂ) / 4)) *
      Complex.exp (Complex.I * ((π : ℂ) / 4)) = Complex.I := by
    rw [← Complex.exp_add]
    have h : Complex.I * ((π : ℂ) / 4) + Complex.I * ((π : ℂ) / 4) =
        ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp
  cases x a <;> cases x b <;> simp [hpm, h2]

theorem circuitCS_matrix {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.matrix (circuitCS a b hab) = (place2 (Gate.controlled gateS) a b hab).matrix := by
  have hfull : Circuit.matrix (circuitCS a b hab) =
      Circuit.matrix [place2 (Gate.controlled gateS) a b hab] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    rw [circuitCS_eval_ket, Circuit.eval_cons, Circuit.eval_nil, place2_controlled_eval_ket]
    have hS : (place1 gateS b).eval (ket x) = (if x b then Complex.I else 1) • ket x :=
      place1_diag_eval_ket gateS (fun b => if b then Complex.I else 1)
        (fun y x => gateS_apply y x) b x
    rw [hS]
    cases x a <;> cases x b <;> simp
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

/-- Exact circuit for `V†` where `V = S H T H S³` satisfies `V Z V† = H`. -/
@[expose] noncomputable def circuitVdag {n : ℕ} (b : Fin n) : Circuit n :=
  [place1 gateS b, place1 gateS b, place1 gateS b, place1 Gate.hadamard b] ++
  circuitTdag b ++
  [place1 Gate.hadamard b, place1 gateS b]

/-- Exact circuit for `V = S H T H S³`. -/
@[expose] noncomputable def circuitV {n : ℕ} (b : Fin n) : Circuit n :=
  [place1 gateS b, place1 gateS b, place1 gateS b, place1 Gate.hadamard b,
   place1 Gate.phaseT b, place1 Gate.hadamard b, place1 gateS b]

/-- Exact circuit for controlled-`H` (`CH`) over `{H, S, T, CNOT}`. -/
@[expose] noncomputable def circuitControlledH {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Circuit n :=
  circuitVdag b ++
  [place1 Gate.hadamard b, place2 Gate.cnot a b hab, place1 Gate.hadamard b] ++
  circuitV b

theorem circuitControlledH_length {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (circuitControlledH a b hab).length = 20 := rfl

theorem circuitControlledH_isOver_HSTCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.IsOver gateSetHSTCNOT (circuitControlledH a b hab) := by
  intro g hg
  simp only [circuitControlledH, circuitVdag, circuitV, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with ((((rfl | rfl | rfl | rfl) | h) | (rfl | rfl)) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals first
    | exact circuitTdag_isOver_HSTCNOT b g h
    | exact hadamard_mem_gateSetHSTCNOT
    | exact gateS_mem_gateSetHSTCNOT
    | exact phaseT_mem_gateSetHSTCNOT
    | exact cnot_mem_gateSetHSTCNOT

private theorem v_mul_vdag :
    (gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard * (gateS * gateS * gateS)) *
    (gateS * Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS)) = 1 := by
  have hS4 : gateS * gateS * gateS * gateS = 1 := gateS_pow_four
  have hH2 : Gate.hadamard * Gate.hadamard = 1 := Gate.hadamard_mul_self
  have hTT : Gate.phaseT * gateTdag = 1 := phaseT_mul_gateTdag
  calc (gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard * (gateS * gateS * gateS)) *
        (gateS * Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS))
      = gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard *
        (gateS * gateS * gateS * gateS) *
        Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS) := by
        simp only [mul_assoc]
    _ = gateS * Gate.hadamard * Gate.phaseT * (Gate.hadamard * Gate.hadamard) *
        gateTdag * Gate.hadamard * (gateS * gateS * gateS) := by
        rw [hS4, mul_one]; simp only [mul_assoc]
    _ = gateS * Gate.hadamard * (Gate.phaseT * gateTdag) *
        Gate.hadamard * (gateS * gateS * gateS) := by
        rw [hH2, mul_one]; simp only [mul_assoc]
    _ = gateS * (Gate.hadamard * Gate.hadamard) * (gateS * gateS * gateS) := by
        rw [hTT, mul_one]; simp only [mul_assoc]
    _ = gateS * gateS * gateS * gateS := by
        rw [hH2, mul_one]; simp only [mul_assoc]
    _ = 1 := hS4

private theorem v_mul_pauliZ_mul_vdag :
    (gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard * (gateS * gateS * gateS)) *
    Gate.pauliZ *
    (gateS * Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS)) =
      Gate.hadamard := by
  have hS4 : gateS * gateS * gateS * gateS = 1 := gateS_pow_four
  have hSZ : (gateS * gateS * gateS) * Gate.pauliZ * gateS = Gate.pauliZ := by
    rw [← gateS_sq_eq_pauliZ]
    have h1 : gateS * gateS * gateS * (gateS * gateS) * gateS =
        (gateS * gateS * gateS * gateS) * (gateS * gateS) := by simp only [mul_assoc]
    rw [h1, hS4, one_mul]
  have hHZH : Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not := by
    rw [← gateS_sq_eq_pauliZ, ← mul_assoc, gateX_eq_H_S_sq_H]
  have step1 : (gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard * (gateS * gateS * gateS)) *
      Gate.pauliZ *
      (gateS * Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS)) =
      gateS * Gate.hadamard * Gate.phaseT * Gate.not * gateTdag *
        Gate.hadamard * (gateS * gateS * gateS) := by
    calc _ = gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard *
          ((gateS * gateS * gateS) * Gate.pauliZ * gateS) *
          Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS) := by
          simp only [mul_assoc]
      _ = gateS * Gate.hadamard * Gate.phaseT *
          (Gate.hadamard * Gate.pauliZ * Gate.hadamard) *
          gateTdag * Gate.hadamard * (gateS * gateS * gateS) := by
          rw [hSZ]; simp only [mul_assoc]
      _ = _ := by rw [hHZH]
  rw [step1]
  apply Subtype.ext
  ext y x
  have hmat1 (A B : Gate 1) (r c : Fin 1 → Bool) :
      ((A * B : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c =
        (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r (fun _ => false) *
          (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) c +
        (A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r (fun _ => true) *
          (B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) c := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ (fun _ => rfl),
      Fintype.sum_bool, add_comm]
    rfl
  have hnot (r c : Fin 1 → Bool) :
      (Gate.not : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c = if r 0 = !c 0 then 1 else 0 := by
    change ((Gate.ofPerm _ : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c = _
    rw [Gate.ofPerm_apply]
    refine if_congr ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩ rfl rfl
    rw [Fin.eq_zero i]; exact h
  have hS3 (r c : Fin 1 → Bool) :
      ((gateS * gateS * gateS : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c =
        if r 0 = c 0 then (if c 0 then -Complex.I else 1) else 0 := by
    simp only [hmat1]
    cases hr : r 0 <;> cases hc : c 0 <;> simp [gateS_apply, hr, hc]
  have hTXT (r c : Fin 1 → Bool) :
      ((Gate.phaseT * Gate.not * gateTdag : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c =
        match r 0, c 0 with
        | false, false => 0
        | false, true => Complex.exp (-Complex.I * (π / 4))
        | true, false => Complex.exp (Complex.I * (π / 4))
        | true, true => 0 := by
    simp only [hmat1]
    cases hr : r 0 <;> cases hc : c 0 <;> simp [Gate.phaseT_apply, hnot, gateTdag_apply, hr, hc]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    exact_mod_cast (by
      rw [div_eq_iff (by norm_num), eq_inv_mul_iff_mul_eq₀ (by positivity)]
      exact Real.mul_self_sqrt (by norm_num) : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹)
  have hHTXTH (r c : Fin 1 → Bool) :
      ((Gate.hadamard * (Gate.phaseT * Gate.not * gateTdag) * Gate.hadamard : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) r c =
        match r 0, c 0 with
        | false, false => ((Real.sqrt 2)⁻¹ : ℂ)
        | false, true => Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)
        | true, false => -Complex.I * ((Real.sqrt 2)⁻¹ : ℂ)
        | true, true => -((Real.sqrt 2)⁻¹ : ℂ) := by
    have hexp_p : Complex.exp (Complex.I * ((π : ℂ) / 4)) =
        (1 + Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) := by
      have h := Complex.exp_mul_I ((π / 4 : ℝ) : ℂ)
      rw [show ((π / 4 : ℝ) : ℂ) * Complex.I = Complex.I * ((π : ℂ) / 4) by push_cast; ring] at h
      rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hsq]
      ring
    have hexp_m : Complex.exp (-(Complex.I * ((π : ℂ) / 4))) =
        (1 - Complex.I) * ((Real.sqrt 2)⁻¹ : ℂ) := by
      have h := Complex.exp_mul_I (-((π / 4 : ℝ) : ℂ))
      rw [show -((π / 4 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((π : ℂ) / 4)) by push_cast; ring,
        Complex.cos_neg, Complex.sin_neg] at h
      rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hsq]
      ring
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hmat1 (Gate.hadamard * _) Gate.hadamard, hmat1 Gate.hadamard _, hmat1 Gate.hadamard _]
    cases hr : r 0 <;> cases hc : c 0 <;>
      simp only [Gate.hadamard_apply, hTXT, hr, hc, Bool.false_and, Bool.and_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add, one_mul, neg_mul,
        Complex.ofReal_inv, hexp_p, hexp_m]
    · linear_combination 2 * ((Real.sqrt 2)⁻¹ : ℂ) * h2
    · linear_combination 2 * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) * h2
    · linear_combination -2 * Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) * h2
    · linear_combination -2 * ((Real.sqrt 2)⁻¹ : ℂ) * h2
  have hassoc : gateS * Gate.hadamard * Gate.phaseT * Gate.not * gateTdag * Gate.hadamard *
      (gateS * gateS * gateS) =
      gateS * (Gate.hadamard * (Gate.phaseT * Gate.not * gateTdag) * Gate.hadamard) *
      (gateS * gateS * gateS) := by simp only [mul_assoc]
  rw [hassoc, hmat1 (gateS * _) _, hmat1 gateS _, hmat1 gateS _]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp [gateS_apply, hHTXTH, hS3, Gate.hadamard_apply, hy, hx]
  · linear_combination -((Real.sqrt 2)⁻¹ : ℂ) * Complex.I_sq
  · linear_combination -((Real.sqrt 2)⁻¹ : ℂ) * Complex.I_sq
  · linear_combination ((Real.sqrt 2)⁻¹ : ℂ) * Complex.I_sq

theorem circuitControlledH_matrix {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    Circuit.matrix (circuitControlledH a b hab) =
      (place2 (Gate.controlled Gate.hadamard) a b hab).matrix := by
  have hVmat : Circuit.matrix (circuitV b) =
      (place1 (gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard *
        (gateS * gateS * gateS)) b).matrix := by
    simp only [circuitV, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      place1_matrix, ← map_mul, mul_assoc]
  have hVdagmat : Circuit.matrix (circuitVdag b) =
      (place1 (gateS * Gate.hadamard * gateTdag * Gate.hadamard *
        (gateS * gateS * gateS)) b).matrix := by
    have htd : Circuit.matrix (circuitTdag b) = place (wire1 b) gateTdag := circuitTdag_matrix b
    simp only [circuitVdag, Circuit.matrix_append, Circuit.matrix_cons,
      Circuit.matrix_nil, one_mul, htd, place1_matrix, ← map_mul, mul_assoc]
  have hCZ (x : Fin n → Bool) :
      Circuit.eval [place1 Gate.hadamard b, place2 Gate.cnot a b hab, place1 Gate.hadamard b]
        (ket x) = if x a then (place1 Gate.pauliZ b).eval (ket x) else ket x := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, place1_hadamard_eval_ket,
      place2_cnot_eval_ket, map_add, map_smul, Function.update_of_ne hab,
      Function.update_self, Function.update_idem]
    rw [place1_diag_eval_ket Gate.pauliZ (fun b => if b then -1 else 1)
      (fun y x => by rw [Gate.pauliZ_apply]; split_ifs with h <;> simp_all) b x]
    have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    ext y
    cases hxa : x a <;> cases hxb : x b
    all_goals
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply]
      have hupd : Function.update x b (x b) = x := Function.update_eq_self b x
      rw [hxb] at hupd
      rw [hupd]
      ring_nf
      simp only [show ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 by rw [sq]; exact h2]
      ring
  have hfull : Circuit.matrix (circuitControlledH a b hab) =
      Circuit.matrix [place2 (Gate.controlled Gate.hadamard) a b hab] := by
    apply circuit_matrix_eq_of_eval_ket
    intro x
    let Vg : Gate 1 := gateS * Gate.hadamard * Gate.phaseT * Gate.hadamard * (gateS * gateS * gateS)
    let Vdg : Gate 1 := gateS * Gate.hadamard * gateTdag * Gate.hadamard * (gateS * gateS * gateS)
    rw [circuitControlledH, Circuit.eval_append, Circuit.eval_append]
    have hev1 : Circuit.eval (circuitVdag b) (ket x) = (place1 Vdg b).eval (ket x) := by
      simp [Circuit.eval, PlacedGate.eval, hVdagmat, Vdg]
    have hev3 (ψ : Qubits n) : Circuit.eval (circuitV b) ψ = (place1 Vg b).eval ψ := by
      simp [Circuit.eval, PlacedGate.eval, hVmat, Vg]
    rw [hev1, hev3]
    -- `place1 Vdg b` acts only on qubit `b`, preserving `x a`
    have hVdg_expand : (place1 Vdg b).eval (ket x) =
        (Vdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x b) •
          ket (Function.update x b false) +
        (Vdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x b) •
          ket (Function.update x b true) := by
      ext y
      rw [PlacedGate.eval_ket_apply, place1_matrix_apply]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      by_cases hoff : ∀ j, j ≠ b → y j = x j
      · have hfa : (y = Function.update x b false) ↔ y b = false := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro hb; funext j; by_cases hjb : j = b
            · subst hjb; simpa using hb
            · rw [Function.update_of_ne hjb]; exact hoff j hjb
        have hta : (y = Function.update x b true) ↔ y b = true := by
          constructor
          · intro h; rw [h, Function.update_self]
          · intro hb; funext j; by_cases hjb : j = b
            · subst hjb; simpa using hb
            · rw [Function.update_of_ne hjb]; exact hoff j hjb
        rw [ite_eq_left hoff]
        simp only [hfa, hta]
        cases hy : y b <;> simp
      · have h1 : y ≠ Function.update x b false := fun h => hoff fun j hj => by
          rw [h, Function.update_of_ne hj]
        have h2 : y ≠ Function.update x b true := fun h => hoff fun j hj => by
          rw [h, Function.update_of_ne hj]
        rw [ite_eq_right hoff, ite_eq_right h1, ite_eq_right h2]; simp
    have hCZ_on_Vdg :
        Circuit.eval [place1 Gate.hadamard b, place2 Gate.cnot a b hab, place1 Gate.hadamard b]
          ((place1 Vdg b).eval (ket x)) =
          if x a then (place1 Gate.pauliZ b).eval ((place1 Vdg b).eval (ket x))
          else (place1 Vdg b).eval (ket x) := by
      rw [hVdg_expand]
      simp only [map_add, map_smul, hCZ, Function.update_of_ne hab]
      split_ifs <;> rfl
    rw [hCZ_on_Vdg]
    have hplace_mul (U₁ U₂ : Gate 1) (ψ : Qubits n) :
        (place1 U₁ b).eval ((place1 U₂ b).eval ψ) = (place1 (U₁ * U₂) b).eval ψ := by
      have hm : Circuit.matrix [place1 U₂ b, place1 U₁ b] = (place1 (U₁ * U₂) b).matrix := by
        simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, place1_matrix]
        exact (map_mul (place (wire1 b)) U₁ U₂).symm
      calc (place1 U₁ b).eval ((place1 U₂ b).eval ψ)
          = Circuit.eval [place1 U₂ b, place1 U₁ b] ψ := by
            simp [Circuit.eval_cons, Circuit.eval_nil]
        _ = (place1 (U₁ * U₂) b).eval ψ := by
            simp [Circuit.eval, PlacedGate.eval, hm]
    have hplace_one (ψ : Qubits n) : (place1 (1 : Gate 1) b).eval ψ = ψ := by
      have hm : (place1 (1 : Gate 1) b).matrix = Circuit.matrix ([] : Circuit n) := by
        simp only [Circuit.matrix_nil, place1_matrix]
        exact map_one (place (wire1 b))
      calc (place1 (1 : Gate 1) b).eval ψ
          = Circuit.eval ([] : Circuit n) ψ := by simp [Circuit.eval, PlacedGate.eval, hm]
        _ = ψ := Circuit.eval_nil ψ
    rw [Circuit.eval_cons, Circuit.eval_nil, place2_controlled_eval_ket]
    split_ifs
    · rw [hplace_mul, hplace_mul]
      have hv : Vg * Gate.pauliZ * Vdg = Gate.hadamard := v_mul_pauliZ_mul_vdag
      rw [hv]
    · rw [hplace_mul, v_mul_vdag, hplace_one]
  simpa [Circuit.matrix_cons, Circuit.matrix_nil] using hfull

end Papers.arxiv_2303_02131
