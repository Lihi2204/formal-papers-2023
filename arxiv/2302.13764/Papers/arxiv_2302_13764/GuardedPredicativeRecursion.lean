module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.GuardedPredicativeCompile

import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# Corollary 4.19: Logical Characterization of Boolean `AC^i` and `NC^i` via `GPR`

This module proves the circuit-to-logic inclusions and headline equalities of Corollary 4.19
(`arxiv_ringcircs.tex:1657-1663`) against `Cslib.Circuits.Boolean.AC` and
`Cslib.Circuits.Boolean.NC`, together with the boundary separation at `i = 0` for `NC^0`:

* `boolean_ac_eq_gpr`: `Boolean.AC i = GPRClass i false` for all `i : ℕ`.
* `boolean_nc_eq_gpr_bound`: `Boolean.NC i = GPRClass i true` for all `i ≥ 1`.
* `boolean_nc0_ne_gpr_bound_zero`: `Boolean.NC 0 ≠ GPRClass 0 true` (witnessed by `allOnesLang`).
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits

public section

private def wireEquivSum (n g : ℕ) : Wire n g ≃ Fin n ⊕ Fin g where
  toFun
    | .input i => .inl i
    | .gate k => .inr k
  invFun
    | .inl i => .input i
    | .inr k => .gate k
  left_inv := by rintro (i | k) <;> rfl
  right_inv := by rintro (i | k) <;> rfl

private abbrev boolSigSim : Bool → Signature
  | true => Boolean.signature
  | false => Boolean.Unbounded.signature

private abbrev boolInterpSim : (bounded : Bool) → Interpretation (boolSigSim bounded) Bool
  | true => Boolean.interpretation
  | false => Boolean.Unbounded.interpretation

private def isSimConstOp : (bounded : Bool) → (boolSigSim bounded).Op → Bool → Prop
  | true, .const b, pol => b = pol
  | true, _, _ => False
  | false, _, _ => False

private def isSimAllOp : (bounded : Bool) → (boolSigSim bounded).Op → Bool → Prop
  | true, .and, true => True
  | true, .or, false => True
  | true, .not, _ => True
  | true, _, _ => False
  | false, .and _, true => True
  | false, .or _, false => True
  | false, .not, _ => True
  | false, _, _ => False

private def isSimExOp : (bounded : Bool) → (boolSigSim bounded).Op → Bool → Prop
  | true, .or, true => True
  | true, .and, false => True
  | true, _, _ => False
  | false, .or _, true => True
  | false, .and _, false => True
  | false, _, _ => False

private def simChildPol : (bounded : Bool) → (boolSigSim bounded).Op → Bool → Bool
  | true, .not, pol => !pol
  | true, _, pol => pol
  | false, .not, pol => !pol
  | false, _, pol => pol

/-- Every input wire of a gate has strictly smaller `wireDepths` than the gate itself. -/
private theorem wireDepths_lt_gate {σ : Signature} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (k : Fin g) (a : Fin (σ.Arity (p.lines k).op)),
      p.wireDepths ((p.lines k).wires a) < p.wireDepths (.gate k)
  | 0, .empty, k, _ => k.elim0
  | g + 1, .gate p line, k, a => by
    have hcast : ∀ {k₀ : Fin (g + 1)} {l₁ l₂ : Line σ n (g + 1)} (heq : l₁ = l₂)
        (a : Fin (σ.Arity l₁.op))
        (h : ∀ b : Fin (σ.Arity l₂.op), (p.gate line).wireDepths (l₂.wires b) <
          (p.gate line).wireDepths (.gate k₀)),
        (p.gate line).wireDepths (l₁.wires a) < (p.gate line).wireDepths (.gate k₀) := by
      rintro _ _ _ rfl a h; exact h a
    refine Fin.lastCases (motive := fun k : Fin (g + 1) =>
        ∀ a : Fin (σ.Arity ((p.gate line).lines k).op),
          (p.gate line).wireDepths (((p.gate line).lines k).wires a) <
            (p.gate line).wireDepths (.gate k))
      (fun a => hcast (Program.lines_gate_last p line) a fun b => ?_)
      (fun k' a => hcast (Program.lines_gate_castSucc p line k') a fun b => ?_) k a
    · change (p.gate line).wireDepths ((line.wires b).castSucc) < (p.gate line).depths (Fin.last g)
      rw [Program.wireDepths_gate_castSucc, Program.depths_gate_last]
      have hpos := Line.depth_pos line p.wireDepths
      have hle := (Line.depth_le_add_one_iff line p.wireDepths
        (d := line.depth p.wireDepths - 1)).mp (by omega) b
      omega
    · change (p.gate line).wireDepths (((p.lines k').wires b).castSucc) <
        (p.gate line).wireDepths ((Wire.gate k' : Wire n g).castSucc)
      rw [Program.wireDepths_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact wireDepths_lt_gate p k' b

private theorem exists_pow_ge_two_mul_add {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    ∃ k₀ : ℕ, ∀ n : ℕ, 2 ≤ n → 2 * (n + s n) ≤ n ^ (k₀ + 1) := by
  rw [PolynomiallyBounded] at hs
  obtain ⟨d, hd⟩ := hs
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hd
  obtain ⟨N₀, hN₀⟩ := hd
  let M : ℕ := (Finset.range N₀).sup s
  have hbound : ∀ n : ℕ, s n ≤ n ^ d + M := by
    intro n
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (Nat.le_add_right _ _)
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup (f := s) hmem).trans (Nat.le_add_left _ _)
  refine ⟨M + d + 4, fun n hn => ?_⟩
  have hsn : s n ≤ n ^ d + M := hbound n
  have h2 : n ≤ n ^ (d + 1) := le_self_pow₀ (by omega) (by omega)
  have h3 : 1 ≤ n ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have h4 : n ^ d ≤ n ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 2 * (n + s n) ≤ (2 * M + 4) * n ^ (d + 1) := by nlinarith
  have h6 : 2 * M + 4 ≤ n ^ (M + 3) := by
    calc 2 * M + 4 ≤ 2 ^ (M + 3) := by
          induction M with
          | zero => decide
          | succ m ih => rw [pow_succ]; omega
      _ ≤ n ^ (M + 3) := Nat.pow_le_pow_left hn (M + 3)
  calc 2 * (n + s n) ≤ (2 * M + 4) * n ^ (d + 1) := h5
    _ ≤ n ^ (M + 3) * n ^ (d + 1) := Nat.mul_le_mul_right _ h6
    _ = n ^ (M + d + 4) := by rw [← pow_add]; congr 1; omega
    _ ≤ n ^ (M + d + 4 + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Auxiliary static relation symbols for simulating a dual-rail Boolean circuit in `GPR`. -/
private inductive DualRailSym (ar : ℕ) : ℕ → Type
  | accept0 : DualRailSym ar 0
  | accept1False : DualRailSym ar 0
  | accept1True : DualRailSym ar 0
  | isConstTrue : DualRailSym ar ar
  | isInpTrue : DualRailSym ar (ar + 1)
  | isInpFalse : DualRailSym ar (ar + 1)
  | isAll : DualRailSym ar ar
  | isEx : DualRailSym ar ar
  | isOut : DualRailSym ar ar
  | edge : DualRailSym ar (ar + ar)
  deriving DecidableEq

private def dualRailCode {ar : ℕ} : (Σ k : ℕ, DualRailSym ar k) → Fin 10
  | ⟨_, .accept0⟩ => 0 | ⟨_, .accept1False⟩ => 1 | ⟨_, .accept1True⟩ => 2
  | ⟨_, .isConstTrue⟩ => 3 | ⟨_, .isInpTrue⟩ => 4 | ⟨_, .isInpFalse⟩ => 5
  | ⟨_, .isAll⟩ => 6 | ⟨_, .isEx⟩ => 7 | ⟨_, .isOut⟩ => 8 | ⟨_, .edge⟩ => 9

private theorem dualRailCode_injective {ar : ℕ} :
    Function.Injective (dualRailCode (ar := ar)) := by
  rintro ⟨k₁, a⟩ ⟨k₂, b⟩ hab
  cases a <;> cases b <;> simp [dualRailCode] at hab ⊢

private noncomputable instance instFintypeDualRailSym (ar k : ℕ) :
    Fintype (DualRailSym ar k) :=
  Fintype.ofInjective (fun s : DualRailSym ar k => dualRailCode ⟨k, s⟩) fun _ _ hab =>
    eq_of_heq (Sigma.mk.inj (dualRailCode_injective hab)).2

private theorem isEmpty_dualRailSym_of_ge (ar k : ℕ) (hk : ar + ar + 2 ≤ k) :
    IsEmpty (DualRailSym ar k) :=
  ⟨fun s => by cases s <;> omega⟩

/-- Constant-depth `FO[Arb]` simulation of `Boolean.AC 0` (used for the `i = 0` case of
Corollary 4.19(1)). -/
private theorem boolean_ac0_subset_gpr0 : Boolean.AC 0 ⊆ GPRClass 0 false := by
  rintro S ⟨D, s, hs, hfam⟩
  obtain ⟨k₀, hk₀⟩ := exists_pow_ge_two_mul_add hs
  let ar := k₀ + 1
  let L_s := DualRailSym ar
  have hren : ∀ {v₁ v₂ : ℕ} (f : Fin v₁ → Fin v₂) (φ : BoolFOFormula true L_s [] v₁),
      ∃ ψ : BoolFOFormula true L_s [] v₂,
        ∀ (n : ℕ) (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_s) (env : Fin v₂ → Fin n),
          ψ.Realize w auxS (emptyDynRel n) env ↔
            φ.Realize w auxS (emptyDynRel n) (env ∘ f) := by
    intro v₁ v₂ f φ
    induction φ generalizing v₂ with
    | tt => exact ⟨.tt, fun _ _ _ _ => by simp⟩
    | ff => exact ⟨.ff, fun _ _ _ _ => by simp⟩
    | inputAt h x => exact ⟨.inputAt h (f x), fun _ _ _ _ => by simp⟩
    | idxEq x y => exact ⟨.idxEq (f x) (f y), fun _ _ _ _ => by simp⟩
    | idxLt x y => exact ⟨.idxLt (f x) (f y), fun _ _ _ _ => by simp⟩
    | staticRel R args => exact ⟨.staticRel R (fun j => f (args j)), fun _ _ _ _ => by simp⟩
    | dynRel P _ => exact P.1.elim0
    | not φ ih =>
      obtain ⟨ψ, hψ⟩ := ih f
      exact ⟨.not ψ, fun n w auxS env => by simp [hψ]⟩
    | and φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁⟩ := ih₁ f; obtain ⟨ψ₂, h₂⟩ := ih₂ f
      exact ⟨.and ψ₁ ψ₂, fun n w auxS env => by simp [h₁, h₂]⟩
    | or φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁⟩ := ih₁ f; obtain ⟨ψ₂, h₂⟩ := ih₂ f
      exact ⟨.or ψ₁ ψ₂, fun n w auxS env => by simp [h₁, h₂]⟩
    | imp φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁⟩ := ih₁ f; obtain ⟨ψ₂, h₂⟩ := ih₂ f
      exact ⟨.imp ψ₁ ψ₂, fun n w auxS env => by simp [h₁, h₂]⟩
    | iff φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁⟩ := ih₁ f; obtain ⟨ψ₂, h₂⟩ := ih₂ f
      exact ⟨.iff ψ₁ ψ₂, fun n w auxS env => by simp [h₁, h₂]⟩
    | ex φ ih =>
      obtain ⟨ψ, hψ⟩ := ih (Fin.snoc (α := fun _ => Fin (v₂ + 1)) (Fin.castSucc ∘ f) (Fin.last v₂))
      refine ⟨.ex ψ, fun n w auxS env => ?_⟩
      simp only [BoolFOFormula.realize_ex]
      refine exists_congr fun a => ?_
      rw [hψ]
      have heq : Fin.snoc env a ∘
          Fin.snoc (α := fun _ => Fin (v₂ + 1)) (Fin.castSucc ∘ f) (Fin.last v₂) =
          Fin.snoc (env ∘ f) a := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp
      rw [heq]
    | all φ ih =>
      obtain ⟨ψ, hψ⟩ := ih (Fin.snoc (α := fun _ => Fin (v₂ + 1)) (Fin.castSucc ∘ f) (Fin.last v₂))
      refine ⟨.all ψ, fun n w auxS env => ?_⟩
      simp only [BoolFOFormula.realize_all]
      refine forall_congr' fun a => ?_
      rw [hψ]
      have heq : Fin.snoc env a ∘
          Fin.snoc (α := fun _ => Fin (v₂ + 1)) (Fin.castSucc ∘ f) (Fin.last v₂) =
          Fin.snoc (env ∘ f) a := by
        funext j; refine Fin.lastCases ?_ ?_ j <;> simp
      rw [heq]
  have hquant : ∀ (isAll : Bool) {v : ℕ} (r : ℕ) (φ : BoolFOFormula true L_s [] (v + r)),
      ∃ ψ : BoolFOFormula true L_s [] v,
        ∀ (n : ℕ) (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_s) (env : Fin v → Fin n),
          ψ.Realize w auxS (emptyDynRel n) env ↔
            if isAll then
              ∀ t : Fin r → Fin n,
                φ.Realize w auxS (emptyDynRel n) (Fin.append env t)
            else
              ∃ t : Fin r → Fin n,
                φ.Realize w auxS (emptyDynRel n) (Fin.append env t) := by
    intro isAll v r
    induction r with
    | zero =>
      intro φ
      refine ⟨φ, fun n w auxS env => ?_⟩
      have hEq : ∀ t : Fin 0 → Fin n, Fin.append env t = env := fun t =>
        funext fun j => Fin.append_left env t j
      cases isAll <;> simp [hEq]
    | succ r ih =>
      intro φ
      let φ' : BoolFOFormula true L_s [] (v + r) := if isAll then .all φ else .ex φ
      obtain ⟨ψ, hψ⟩ := ih φ'
      refine ⟨ψ, fun n w auxS env => ?_⟩
      rw [hψ]
      have hAppSnoc : ∀ (t : Fin r → Fin n) (a : Fin n),
          Fin.append env (Fin.snoc t a) = Fin.snoc (Fin.append env t) a := fun t a => by
        funext p; induction p using Fin.addCases with
        | left j =>
          rw [Fin.append_left]
          change env j =
            Fin.snoc (α := fun _ => Fin n) (Fin.append env t) a (Fin.castAdd r j).castSucc
          rw [Fin.snoc_castSucc, Fin.append_left]
        | right j =>
          rw [Fin.append_right]
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]
            change a = Fin.snoc (α := fun _ => Fin n) (Fin.append env t) a (Fin.last (v + r))
            rw [Fin.snoc_last]
          · intro j'
            rw [Fin.snoc_castSucc]
            change t j' =
              Fin.snoc (α := fun _ => Fin n) (Fin.append env t) a (Fin.natAdd v j').castSucc
            rw [Fin.snoc_castSucc, Fin.append_right]
      have hAppInit : ∀ (t : Fin (r + 1) → Fin n),
          Fin.snoc (Fin.append env (Fin.init t)) (t (Fin.last r)) = Fin.append env t := fun t => by
        funext p; induction p using Fin.addCases (m := v) (n := r + 1) with
        | left j =>
          rw [Fin.append_left]
          change Fin.snoc (α := fun _ => Fin n) (Fin.append env (Fin.init t)) (t (Fin.last r))
            (Fin.castAdd r j).castSucc = env j
          rw [Fin.snoc_castSucc, Fin.append_left]
        | right j =>
          rw [Fin.append_right]
          refine Fin.lastCases ?_ ?_ j
          · change Fin.snoc (α := fun _ => Fin n) (Fin.append env (Fin.init t)) (t (Fin.last r))
              (Fin.last (v + r)) = _
            rw [Fin.snoc_last]
          · intro j'
            change Fin.snoc (α := fun _ => Fin n) (Fin.append env (Fin.init t)) (t (Fin.last r))
              (Fin.natAdd v j').castSucc = t j'.castSucc
            rw [Fin.snoc_castSucc, Fin.append_right]; rfl
      cases isAll
      · simp only [Bool.false_eq_true, ↓reduceIte, φ', BoolFOFormula.realize_ex]
        exact ⟨fun ⟨t, a, h⟩ => ⟨Fin.snoc t a, by rwa [hAppSnoc]⟩,
          fun ⟨t, h⟩ => ⟨Fin.init t, t (Fin.last r), by rwa [hAppInit]⟩⟩
      · simp only [↓reduceIte, φ', BoolFOFormula.realize_all]
        exact ⟨fun h t => by rw [← hAppInit t]; exact h (Fin.init t) (t (Fin.last r)),
          fun h t a => by rw [← hAppSnoc t a]; exact h (Fin.snoc t a)⟩
  have hbuild : ∀ d : ℕ, ∃ φ : BoolFOFormula true L_s [] ar,
      ∀ (n : ℕ) (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_s)
        (C : Circuit Boolean.Unbounded.signature n 1)
        (enc : (Wire n C.size × Bool) ↪ (Fin ar → Fin n)),
        (∀ u a, auxS .isInpTrue (Fin.snoc u a) ↔ enc (.input a, true) = u) →
        (∀ u a, auxS .isInpFalse (Fin.snoc u a) ↔ enc (.input a, false) = u) →
        (∀ u, auxS .isAll u ↔ ∃ g pol, enc (.gate g, pol) = u ∧
          isSimAllOp false (C.program.lines g).op pol) →
        (∀ u, auxS .isEx u ↔ ∃ g pol, enc (.gate g, pol) = u ∧
          isSimExOp false (C.program.lines g).op pol) →
        (∀ u v, auxS .edge (Fin.append u v) ↔ ∃ g pol a, enc (.gate g, pol) = u ∧
          enc ((C.program.lines g).wires a, simChildPol false (C.program.lines g).op pol) = v) →
        ∀ (wire : Wire n C.size) (pol : Bool),
          C.program.wireDepths wire ≤ d →
          (φ.Realize w auxS (emptyDynRel n) (enc (wire, pol)) ↔
            C.program.trace Boolean.Unbounded.interpretation w wire = pol) := by
    intro d
    induction d with
    | zero =>
      let φ0 : BoolFOFormula true L_s [] ar :=
        .or (.ex (.and (.staticRel .isInpTrue (Fin.snoc (fun j => j.castSucc) (Fin.last ar)))
              (.inputAt rfl (Fin.last ar))))
            (.ex (.and (.staticRel .isInpFalse (Fin.snoc (fun j => j.castSucc) (Fin.last ar)))
              (.not (.inputAt rfl (Fin.last ar)))))
      refine ⟨φ0, fun n w auxS C enc hIT hIF _ _ _ wire pol hwd => ?_⟩
      cases wire with
      | input j =>
        simp only [φ0, BoolFOFormula.realize_or, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_and, BoolFOFormula.realize_staticRel,
          BoolFOFormula.realize_inputAt, BoolFOFormula.realize_not, Program.trace_input]
        have hsnoc : ∀ a : Fin n,
            (fun r : Fin (ar + 1) => Fin.snoc (α := fun _ => Fin n) (enc (.input j, pol)) a
              (Fin.snoc (α := fun _ => Fin (ar + 1))
                (fun k : Fin ar => k.castSucc) (Fin.last ar) r))
            = Fin.snoc (α := fun _ => Fin n) (enc (.input j, pol)) a := fun a => by
          funext r; cases r using Fin.lastCases <;> simp
        simp only [hsnoc, hIT, hIF, Fin.snoc_last]
        cases pol
        · constructor
          · rintro (⟨a, h1, _⟩ | ⟨a, h1, h2⟩)
            · exact absurd (enc.injective h1) (by simp)
            · have ha : a = j := by have := enc.injective h1; simpa using this
              subst ha; simpa using h2
          · intro hw; exact Or.inr ⟨j, rfl, by simp [hw]⟩
        · constructor
          · rintro (⟨a, h1, h2⟩ | ⟨a, h1, _⟩)
            · have ha : a = j := by have := enc.injective h1; simpa using this
              subst ha; exact h2
            · exact absurd (enc.injective h1) (by simp)
          · intro hw; exact Or.inl ⟨j, rfl, hw⟩
      | gate g =>
        have hpos : 0 < C.program.wireDepths (.gate g) := by
          change 0 < C.program.depths g
          have h0 : ∀ {g' : ℕ} (p : Program Boolean.Unbounded.signature n g') (k : Fin g'),
              0 < p.depths k := by
            intro g' p; induction p with
            | empty => intro k; exact k.elim0
            | gate p line ih =>
              intro k; refine Fin.lastCases ?_ ?_ k
              · simp [Program.depths_gate_last, Line.depth]
              · intro k'; simpa [Program.depths_gate_castSucc] using ih k'
          exact h0 C.program g
        omega
    | succ d ih =>
      obtain ⟨φd, hφd⟩ := ih
      obtain ⟨φdShift, hShift⟩ := hren (Fin.natAdd ar) φd
      obtain ⟨allBranch, hAll⟩ := hquant true ar (.imp (.staticRel .edge id) φdShift)
      obtain ⟨exBranch, hEx⟩ := hquant false ar (.and (.staticRel .edge id) φdShift)
      let baseInp : BoolFOFormula true L_s [] ar :=
        .or (.ex (.and (.staticRel .isInpTrue (Fin.snoc (fun j => j.castSucc) (Fin.last ar)))
              (.inputAt rfl (Fin.last ar))))
            (.ex (.and (.staticRel .isInpFalse (Fin.snoc (fun j => j.castSucc) (Fin.last ar)))
              (.not (.inputAt rfl (Fin.last ar)))))
      let φs : BoolFOFormula true L_s [] ar :=
        .or baseInp (.or (.and (.staticRel .isAll id) allBranch)
          (.and (.staticRel .isEx id) exBranch))
      refine ⟨φs, fun n w auxS C enc hIT hIF hAllS hExS hEdgeS wire pol hwd => ?_⟩
      cases wire with
      | input j =>
        have hnoAll : ¬ auxS .isAll (enc (.input j, pol)) := by
          rw [hAllS]; rintro ⟨g, pol', h, _⟩; exact absurd (enc.injective h) (by simp)
        have hnoEx : ¬ auxS .isEx (enc (.input j, pol)) := by
          rw [hExS]; rintro ⟨g, pol', h, _⟩; exact absurd (enc.injective h) (by simp)
        simp only [φs, BoolFOFormula.realize_or, BoolFOFormula.realize_and,
          BoolFOFormula.realize_staticRel, id_eq, hnoAll, hnoEx, false_and, or_false,
          Program.trace_input]
        have hsnoc : ∀ a : Fin n,
            (fun r : Fin (ar + 1) => Fin.snoc (α := fun _ => Fin n) (enc (.input j, pol)) a
              (Fin.snoc (α := fun _ => Fin (ar + 1))
                (fun k : Fin ar => k.castSucc) (Fin.last ar) r))
            = Fin.snoc (α := fun _ => Fin n) (enc (.input j, pol)) a := fun a => by
          funext r; cases r using Fin.lastCases <;> simp
        simp only [baseInp, BoolFOFormula.realize_or, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_and, BoolFOFormula.realize_staticRel, BoolFOFormula.realize_inputAt,
          BoolFOFormula.realize_not, hsnoc, hIT, hIF, Fin.snoc_last]
        cases pol
        · constructor
          · rintro (⟨a, h1, _⟩ | ⟨a, h1, h2⟩)
            · exact absurd (enc.injective h1) (by simp)
            · have ha : a = j := by have := enc.injective h1; simpa using this
              subst ha; simpa using h2
          · intro hw; exact Or.inr ⟨j, rfl, by simp [hw]⟩
        · constructor
          · rintro (⟨a, h1, h2⟩ | ⟨a, h1, _⟩)
            · have ha : a = j := by have := enc.injective h1; simpa using this
              subst ha; exact h2
            · exact absurd (enc.injective h1) (by simp)
          · intro hw; exact Or.inl ⟨j, rfl, hw⟩
      | gate g =>
        have hnoInp :
            ¬ baseInp.Realize w auxS (emptyDynRel n) (enc (.gate g, pol)) := by
          have hsnoc : ∀ a : Fin n,
              (fun r : Fin (ar + 1) => Fin.snoc (α := fun _ => Fin n) (enc (.gate g, pol)) a
                (Fin.snoc (α := fun _ => Fin (ar + 1))
                  (fun k : Fin ar => k.castSucc) (Fin.last ar) r)) =
              Fin.snoc (α := fun _ => Fin n) (enc (.gate g, pol)) a := fun a => by
            funext r; cases r using Fin.lastCases <;> simp
          simp only [baseInp, BoolFOFormula.realize_or, BoolFOFormula.realize_ex,
            BoolFOFormula.realize_and, BoolFOFormula.realize_staticRel,
            BoolFOFormula.realize_inputAt, BoolFOFormula.realize_not, hsnoc, hIT, hIF, not_or,
            not_exists, not_and]
          exact ⟨fun a h1 _ => absurd (enc.injective h1) (by simp),
            fun a h1 _ => absurd (enc.injective h1) (by simp)⟩
        have hchildD : ∀ a : Fin (C.program.lines g).op.arity,
            C.program.wireDepths ((C.program.lines g).wires a) ≤ d := fun a => by
          have hlt := wireDepths_lt_gate C.program g a; omega
        simp only [φs, BoolFOFormula.realize_or, BoolFOFormula.realize_and,
          BoolFOFormula.realize_staticRel, BoolFOFormula.realize_imp, hnoInp, false_or, id_eq,
          hAll, hEx, ↓reduceIte, Bool.false_eq_true, hShift, hEdgeS]
        have huniq : ∀ g' pol', enc (.gate g', pol') = enc (.gate g, pol) → g' = g ∧ pol' = pol :=
          fun g' pol' h => by have := enc.injective h; simpa using this
        have hAllEval :
            (∀ t : Fin ar → Fin n,
              (∃ g' pol' a, enc (.gate g', pol') = enc (.gate g, pol) ∧
                enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol') = t) →
              φd.Realize w auxS (emptyDynRel n)
                (Fin.append (enc (.gate g, pol)) t ∘ Fin.natAdd ar)) ↔
            ∀ a : Fin (C.program.lines g).op.arity,
              C.program.trace Boolean.Unbounded.interpretation w ((C.program.lines g).wires a) =
                simChildPol false (C.program.lines g).op pol := by
          constructor
          · intro h a
            have h1 := h _ ⟨g, pol, a, rfl, rfl⟩
            have hcomp : Fin.append (enc (.gate g, pol))
                (enc ((C.program.lines g).wires a,
                  simChildPol false (C.program.lines g).op pol)) ∘
                Fin.natAdd ar =
                enc ((C.program.lines g).wires a,
                  simChildPol false (C.program.lines g).op pol) := by
              funext j; exact Fin.append_right _ _ j
            rw [hcomp] at h1
            exact (hφd n w auxS C enc hIT hIF hAllS hExS hEdgeS _ _ (hchildD a)).mp h1
          · intro h t ⟨g', pol', a, hgp, ht⟩
            obtain ⟨hg, hp⟩ := huniq g' pol' hgp
            subst hg; subst hp; subst ht
            have hcomp : Fin.append (enc (.gate g', pol'))
                (enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol')) ∘
                Fin.natAdd ar =
                enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol') := by
              funext j; exact Fin.append_right _ _ j
            rw [hcomp]
            exact (hφd n w auxS C enc hIT hIF hAllS hExS hEdgeS _ _ (hchildD a)).mpr (h a)
        have hExEval :
            (∃ t : Fin ar → Fin n,
              (∃ g' pol' a, enc (.gate g', pol') = enc (.gate g, pol) ∧
                enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol') = t) ∧
              φd.Realize w auxS (emptyDynRel n)
                (Fin.append (enc (.gate g, pol)) t ∘ Fin.natAdd ar)) ↔
            ∃ a : Fin (C.program.lines g).op.arity,
              C.program.trace Boolean.Unbounded.interpretation w ((C.program.lines g).wires a) =
                simChildPol false (C.program.lines g).op pol := by
          constructor
          · rintro ⟨t, ⟨g', pol', a, hgp, ht⟩, h1⟩
            obtain ⟨hg, hp⟩ := huniq g' pol' hgp
            subst hg; subst hp; subst ht
            have hcomp : Fin.append (enc (.gate g', pol'))
                (enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol')) ∘
                Fin.natAdd ar =
                enc ((C.program.lines g').wires a,
                  simChildPol false (C.program.lines g').op pol') := by
              funext j; exact Fin.append_right _ _ j
            rw [hcomp] at h1
            exact ⟨a, (hφd n w auxS C enc hIT hIF hAllS hExS hEdgeS _ _ (hchildD a)).mp h1⟩
          · rintro ⟨a, ha⟩
            refine ⟨_, ⟨g, pol, a, rfl, rfl⟩, ?_⟩
            have hcomp : Fin.append (enc (.gate g, pol))
                (enc ((C.program.lines g).wires a,
                  simChildPol false (C.program.lines g).op pol)) ∘
                Fin.natAdd ar =
                enc ((C.program.lines g).wires a,
                  simChildPol false (C.program.lines g).op pol) := by
              funext j; exact Fin.append_right _ _ j
            rw [hcomp]
            exact (hφd n w auxS C enc hIT hIF hAllS hExS hEdgeS _ _ (hchildD a)).mpr ha
        rw [hAllEval, hExEval, Program.trace_gate]
        have hAllC : auxS .isAll (enc (.gate g, pol)) ↔
            isSimAllOp false (C.program.lines g).op pol := by
          rw [hAllS]
          constructor
          · rintro ⟨g', pol', hgp, hm⟩
            obtain ⟨hg, hp⟩ := huniq g' pol' hgp
            subst hg; subst hp; exact hm
          · intro hm; exact ⟨g, pol, rfl, hm⟩
        have hExC : auxS .isEx (enc (.gate g, pol)) ↔
            isSimExOp false (C.program.lines g).op pol := by
          rw [hExS]
          constructor
          · rintro ⟨g', pol', hgp, hm⟩
            obtain ⟨hg, hp⟩ := huniq g' pol' hgp
            subst hg; subst hp; exact hm
          · intro hm; exact ⟨g, pol, rfl, hm⟩
        rw [hAllC, hExC]
        have hlineStep : ∀ (l : Line Boolean.Unbounded.signature n C.size),
            (isSimAllOp false l.op pol ∧
              ∀ a : Fin l.op.arity,
                C.program.trace Boolean.Unbounded.interpretation w (l.wires a) =
                  simChildPol false l.op pol) ∨
            (isSimExOp false l.op pol ∧
              ∃ a : Fin l.op.arity,
                C.program.trace Boolean.Unbounded.interpretation w (l.wires a) =
                  simChildPol false l.op pol) ↔
            Boolean.Unbounded.interpretation l.op
              (fun a => C.program.trace Boolean.Unbounded.interpretation w (l.wires a)) = pol := by
          rintro ⟨op, ws⟩
          cases op <;> cases pol <;>
            simp [isSimAllOp, isSimExOp, simChildPol, Boolean.Unbounded.interpretation,
              Fin.forall_fin_one]
        exact hlineStep (C.program.lines g)
  obtain ⟨evalD, hevalD⟩ := hbuild D
  obtain ⟨evalD0, hevalD0⟩ := hren (Fin.natAdd 0) evalD
  obtain ⟨geTwoF, hGeTwoF⟩ := hquant false ar (.and (.staticRel .isOut (Fin.natAdd 0)) evalD0)
  let isEmpty : BoolFOFormula true L_s [] 0 := .not (.ex (.idxEq 0 0))
  let isOne : BoolFOFormula true L_s [] 0 := .and (.ex (.idxEq 0 0)) (.not (.ex (.ex (.idxLt 0 1))))
  let oneClause : BoolFOFormula true L_s [] 0 :=
    .ex (.or (.and (.inputAt rfl 0) (.staticRel .accept1True Fin.elim0))
      (.and (.not (.inputAt rfl 0)) (.staticRel .accept1False Fin.elim0)))
  let sent : GPRSentence L_s 0 false :=
    .fo (.or (.and isEmpty (.staticRel .accept0 Fin.elim0))
      (.or (.and isOne oneClause)
        (.and (.and (.not isEmpty) (.not isOne)) geTwoF)))
  rw [mem_gprClass_iff]
  refine ⟨L_s, fun _ => inferInstance, ar + ar + 2, fun k hk => isEmpty_dualRailSym_of_ge ar k hk,
    sent, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    let auxS : BoolRelInterp (Fin 0) L_s := fun {_} sym _ =>
      match sym with | .accept0 => ([] : List Bool) ∈ S | _ => False
    refine ⟨auxS, fun w => ?_⟩
    simp [sent, isEmpty, isOne, auxS]
  · by_cases hn1 : n = 1
    · subst hn1
      let auxS : BoolRelInterp (Fin 1) L_s := fun {_} sym _ =>
        match sym with
        | .accept1True => ([true] : List Bool) ∈ S
        | .accept1False => ([false] : List Bool) ∈ S
        | _ => False
      refine ⟨auxS, fun w => ?_⟩
      have hnotE : ¬ isEmpty.Realize w auxS (emptyDynRel 1) Fin.elim0 := by
        simp [isEmpty]
      have hOne : isOne.Realize w auxS (emptyDynRel 1) Fin.elim0 := by
        simp only [isOne, BoolFOFormula.realize_and, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_idxEq, BoolFOFormula.realize_not, BoolFOFormula.realize_idxLt,
          not_exists]
        refine ⟨⟨0, trivial⟩, fun a b hab => absurd (Subsingleton.elim _ _) (ne_of_lt hab)⟩
      simp only [sent, GPRFormula.realize_fo, BoolFOFormula.realize_or, BoolFOFormula.realize_and,
        BoolFOFormula.realize_not, hnotE, hOne, false_and, true_and, not_true_eq_false, and_false,
        or_false, false_or, oneClause, BoolFOFormula.realize_ex, BoolFOFormula.realize_inputAt,
        BoolFOFormula.realize_staticRel, auxS]
      have hw : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
      rw [hw]
      simp only [Fin.exists_fin_one]
      have hs : Fin.snoc (α := fun _ => Fin 1) Fin.elim0 0 (0 : Fin 1) = 0 := Fin.snoc_last 0 _
      rw [hs]
      cases h0 : w 0 <;> simp
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨C, hcomp, hdep, hsz⟩ := hfam n
      have hcard : Fintype.card (Wire n C.size × Bool) ≤ Fintype.card (Fin ar → Fin n) := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
        have hwire : Fintype.card (Wire n C.size) = n + C.size := by
          rw [Fintype.card_congr (wireEquivSum n C.size),
            Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        rw [hwire]
        have := hk₀ n hn2
        nlinarith
      obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard
      let auxS : BoolRelInterp (Fin n) L_s := fun {_} sym args =>
        match sym with
        | .accept0 | .accept1False | .accept1True | .isConstTrue => False
        | .isInpTrue => enc (.input (args (Fin.last ar)), true) = Fin.init args
        | .isInpFalse => enc (.input (args (Fin.last ar)), false) = Fin.init args
        | .isAll => ∃ g pol, enc (.gate g, pol) = args ∧
          isSimAllOp false (C.program.lines g).op pol
        | .isEx => ∃ g pol, enc (.gate g, pol) = args ∧
          isSimExOp false (C.program.lines g).op pol
        | .isOut => enc (C.outputs 0, true) = args
        | .edge => ∃ g pol a, enc (.gate g, pol) = (fun j => args (Fin.castAdd ar j)) ∧
          enc ((C.program.lines g).wires a, simChildPol false (C.program.lines g).op pol) =
            (fun j => args (Fin.natAdd ar j))
      refine ⟨auxS, fun w => ?_⟩
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      have hnotE : ¬ isEmpty.Realize w auxS (emptyDynRel n) Fin.elim0 := by
        simp only [isEmpty, BoolFOFormula.realize_not, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_idxEq, not_not]
        exact ⟨p0, trivial⟩
      have hnotOne : ¬ isOne.Realize w auxS (emptyDynRel n) Fin.elim0 := by
        simp only [isOne, BoolFOFormula.realize_and, BoolFOFormula.realize_not,
          BoolFOFormula.realize_ex, BoolFOFormula.realize_idxLt, not_and, not_not]
        intro _
        refine ⟨p0, p1, ?_⟩
        change Fin.snoc (α := fun _ => Fin n) (Fin.snoc Fin.elim0 p0) p1 (0 : Fin 1).castSucc <
          Fin.snoc (α := fun _ => Fin n) (Fin.snoc Fin.elim0 p0) p1 (Fin.last 1)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Fin.mk_lt_mk.mpr (by omega : 0 < 1)
      simp only [sent, GPRFormula.realize_fo, BoolFOFormula.realize_or, BoolFOFormula.realize_and,
        BoolFOFormula.realize_not, hnotE, hnotOne, false_and, not_false_eq_true, and_self,
        true_and, false_or, hGeTwoF, Bool.false_eq_true, ↓reduceIte,
        BoolFOFormula.realize_staticRel, hevalD0]
      have hApp0 : ∀ t : Fin ar → Fin n, Fin.append Fin.elim0 t ∘ Fin.natAdd 0 = t := fun t => by
        funext j; exact Fin.append_right Fin.elim0 t j
      have hGeIff :
          (∃ t : Fin ar → Fin n,
            auxS .isOut (fun j => Fin.append Fin.elim0 t (Fin.natAdd 0 j)) ∧
            evalD.Realize w auxS (emptyDynRel n)
              (Fin.append Fin.elim0 t ∘ Fin.natAdd 0)) ↔
          C.eval Boolean.Unbounded.interpretation w 0 = true := by
        simp only [hApp0]
        have hOut : ∀ t, auxS .isOut (fun j => Fin.append Fin.elim0 t (Fin.natAdd 0 j)) ↔
            enc (C.outputs 0, true) = t := fun t => by
          dsimp only [auxS]
          rw [show (fun j => Fin.append Fin.elim0 t (Fin.natAdd 0 j)) = t from
            funext fun j => Fin.append_right Fin.elim0 t j]
        simp only [hOut]
        have hev := hevalD n w auxS C enc
          (fun u a => by simp [auxS]) (fun u a => by simp [auxS])
          (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          (fun u v => by
            dsimp only [auxS]
            rw [show (fun j => Fin.append u v (Fin.castAdd ar j)) = u from
                funext fun j => Fin.append_left u v j,
              show (fun j => Fin.append u v (Fin.natAdd ar j)) = v from
                funext fun j => Fin.append_right u v j])
          (C.outputs 0) true ((C.outputDepths_le_depth 0).trans (by simpa using hdep))
        exact ⟨fun ⟨_, h, ht⟩ => by subst h; exact hev.mp ht,
          fun h => ⟨enc (C.outputs 0, true), rfl, hev.mpr h⟩⟩
      rw [hGeIff, ← Language.slice_eq_true_iff]
      have hc := congrFun (hcomp w) 0
      simpa [single_apply] using congrArg (· = true) hc.symm

/-- Unified circuit-to-`GPR` simulation for `i ≥ 1` (`Boolean.AC i ⊆ GPRClass i false` and
`Boolean.NC i ⊆ GPRClass i true`), using `seqDCode_lt_strictLexHalfRel` and dual-rail positive
guarded predicative recursion (`Definition B.2`). -/
private theorem boolean_circuit_subset_gpr_pos {i : ℕ} (hi : 1 ≤ i) (bounded : Bool)
    {S : Language Bool} (hS : if bounded then S ∈ Boolean.NC i else S ∈ Boolean.AC i) :
    S ∈ GPRClass i bounded := by
  have hfam0 : ∃ (cd : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n, ∃ C : Circuit (boolSigSim bounded) n 1,
        C.Computes (boolInterpSim bounded) (single (S.slice n)) ∧
        C.depth ≤ cd * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
    cases bounded <;> simpa [boolSigSim, boolInterpSim, Boolean.AC, Boolean.NC,
      Boolean.PolylogDepth, Boolean.DepthClass] using hS
  obtain ⟨cd, s, hs, hfam⟩ := hfam0
  obtain ⟨k₀, hk₀⟩ := exists_pow_ge_two_mul_add hs
  let c : ℕ := 2 * cd + 2
  let ar := i * c + (k₀ + 1)
  let L_s := DualRailSym ar
  let varY0 : Fin ar → Fin (0 + (0 + 1) * ar) := fun j => Fin.cast (by ring) j
  let varY1 : Fin ar → Fin (0 + (0 + 2) * ar) := fun j => Fin.cast (by omega) (Fin.castAdd ar j)
  let varZ1 : Fin ar → Fin (0 + (0 + 2) * ar) := fun j => Fin.cast (by omega) (Fin.natAdd ar j)
  let guardEdge : BoolFOFormula false L_s [] (0 + (0 + 2) * ar) :=
    .staticRel .edge (Fin.append varY1 varZ1)
  let baseFormula : BoolFOFormula true L_s [] (0 + (0 + 1) * ar) :=
    .or (.staticRel .isConstTrue varY0)
      (.or (.ex (.and (.staticRel .isInpTrue
              (Fin.snoc (fun j => (varY0 j).castSucc) (Fin.last _)))
            (.inputAt rfl (Fin.last _))))
        (.ex (.and (.staticRel .isInpFalse
              (Fin.snoc (fun j => (varY0 j).castSucc) (Fin.last _)))
            (.not (.inputAt rfl (Fin.last _))))))
  let recBody : GPRBodyFormula L_s [] i bounded 0 c (k₀ + 1) 0 :=
    .or (.base baseFormula)
      (.or (.and (.base (.staticRel .isAll varY0)) (.guardedAll guardEdge (.recCall 0)))
        (.and (.base (.staticRel .isEx varY0)) (.guardedEx guardEdge (.recCall 0))))
  let ars1 : List ℕ := [0 + ar]
  let recSym : DynAux ars1 ar := ⟨0, Nat.zero_add ar⟩
  have hexAr : ∃ ψ : BoolFOFormula true L_s ars1 0,
      ∀ (n : ℕ) (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_s)
        (auxD : BoolRelInterp (Fin n) (DynAux ars1)),
        ψ.Realize w auxS auxD Fin.elim0 ↔
          ∃ t : Fin ar → Fin n, auxS .isOut t ∧ auxD recSym t := by
    have hq : ∀ (r : ℕ) (φ : BoolFOFormula true L_s ars1 r),
        ∃ ψ : BoolFOFormula true L_s ars1 0,
          ∀ (n : ℕ) (w : Fin n → Bool) (auxS : BoolRelInterp (Fin n) L_s)
            (auxD : BoolRelInterp (Fin n) (DynAux ars1)),
            ψ.Realize w auxS auxD Fin.elim0 ↔ ∃ t : Fin r → Fin n, φ.Realize w auxS auxD t := by
      intro r
      induction r with
      | zero =>
        intro φ
        refine ⟨φ, fun n w auxS auxD => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨t, h⟩ => ?_⟩⟩
        rwa [Subsingleton.elim t Fin.elim0] at h
      | succ r ih =>
        intro φ
        obtain ⟨ψ, hψ⟩ := ih (.ex φ)
        refine ⟨ψ, fun n w auxS auxD => ?_⟩
        rw [hψ]
        simp only [BoolFOFormula.realize_ex]
        exact ⟨fun ⟨t, a, h⟩ => ⟨Fin.snoc t a, h⟩,
          fun ⟨t, h⟩ => ⟨Fin.init t, t (Fin.last r), by simpa using h⟩⟩
    obtain ⟨ψ, hψ⟩ := hq ar (.and (.staticRel .isOut id) (.dynRel recSym id))
    exact ⟨ψ, fun n w auxS auxD => by simpa using hψ n w auxS auxD⟩
  obtain ⟨geTwoF, hGeTwoF⟩ := hexAr
  let isEmpty : BoolFOFormula true L_s ars1 0 := .not (.ex (.idxEq 0 0))
  let isOne : BoolFOFormula true L_s ars1 0 :=
    .and (.ex (.idxEq 0 0)) (.not (.ex (.ex (.idxLt 0 1))))
  let oneClause : BoolFOFormula true L_s ars1 0 :=
    .ex (.or (.and (.inputAt rfl 0) (.staticRel .accept1True Fin.elim0))
      (.and (.not (.inputAt rfl 0)) (.staticRel .accept1False Fin.elim0)))
  let sent : GPRSentence L_s i bounded :=
    .recBind 0 c (k₀ + 1) recBody
      (.fo (.or (.and isEmpty (.staticRel .accept0 Fin.elim0))
        (.or (.and isOne oneClause)
          (.and (.and (.not isEmpty) (.not isOne)) geTwoF))))
  rw [mem_gprClass_iff]
  refine ⟨L_s, fun _ => inferInstance, ar + ar + 2, fun k hk => isEmpty_dualRailSym_of_ge ar k hk,
    sent, fun n => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    let auxS : BoolRelInterp (Fin 0) L_s := fun {_} sym _ =>
      match sym with | .accept0 => ([] : List Bool) ∈ S | _ => False
    refine ⟨auxS, fun w => ?_⟩
    simp [sent, isEmpty, isOne, auxS]
  · by_cases hn1 : n = 1
    · subst hn1
      let auxS : BoolRelInterp (Fin 1) L_s := fun {_} sym _ =>
        match sym with
        | .accept1True => ([true] : List Bool) ∈ S
        | .accept1False => ([false] : List Bool) ∈ S
        | _ => False
      refine ⟨auxS, fun w => ?_⟩
      have hnotE : ∀ auxD, ¬ isEmpty.Realize w auxS auxD Fin.elim0 := fun _ => by simp [isEmpty]
      have hOne : ∀ auxD, isOne.Realize w auxS auxD Fin.elim0 := fun _ => by
        simp only [isOne, BoolFOFormula.realize_and, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_idxEq, BoolFOFormula.realize_not, BoolFOFormula.realize_idxLt,
          not_exists]
        refine ⟨⟨0, trivial⟩, fun a b hab => absurd (Subsingleton.elim _ _) (ne_of_lt hab)⟩
      simp only [sent, GPRFormula.realize_recBind, GPRFormula.realize_fo, BoolFOFormula.realize_or,
        BoolFOFormula.realize_and, BoolFOFormula.realize_not, hnotE, hOne, false_and, true_and,
        not_true_eq_false, and_false, or_false, false_or, oneClause, BoolFOFormula.realize_ex,
        BoolFOFormula.realize_inputAt, BoolFOFormula.realize_staticRel, auxS]
      have hw : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
      rw [hw]
      simp only [Fin.exists_fin_one]
      have hs : Fin.snoc (α := fun _ => Fin 1) Fin.elim0 0 (0 : Fin 1) = 0 := Fin.snoc_last 0 _
      rw [hs]
      cases h0 : w 0 <;> simp
    · have hn2 : 2 ≤ n := by omega
      have hnPos : 0 < n := by omega
      obtain ⟨C, hcomp, hdep, hsz⟩ := hfam n
      let B := c * Nat.log 2 n
      have hlogPos : 1 ≤ Nat.log 2 n := Nat.log_pos (by omega) hn2
      have hcdLe : cd * (Nat.log 2 n + 1) ^ i ≤ B ^ i - 1 := by
        have hstep : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
        have hpow : (Nat.log 2 n + 1) ^ i ≤ (2 * Nat.log 2 n) ^ i := Nat.pow_le_pow_left hstep i
        have hmul : (cd + 1) * (2 * Nat.log 2 n) ^ i ≤ B ^ i := by
          calc (cd + 1) * (2 * Nat.log 2 n) ^ i
              ≤ (cd + 1) ^ i * (2 * Nat.log 2 n) ^ i :=
                Nat.mul_le_mul_right _ (le_self_pow₀ (by omega) (by omega))
            _ = ((cd + 1) * (2 * Nat.log 2 n)) ^ i := (mul_pow _ _ _).symm
            _ = (c * Nat.log 2 n) ^ i := by congr 1; dsimp only [c]; ring
        have hpos2 : 1 ≤ (2 * Nat.log 2 n) ^ i := Nat.one_le_pow i _ (by omega)
        have hle1 : cd * (Nat.log 2 n + 1) ^ i + 1 ≤ (cd + 1) * (2 * Nat.log 2 n) ^ i := by
          calc cd * (Nat.log 2 n + 1) ^ i + 1
              ≤ cd * (2 * Nat.log 2 n) ^ i + (2 * Nat.log 2 n) ^ i :=
                Nat.add_le_add (Nat.mul_le_mul_left cd hpow) hpos2
            _ = (cd + 1) * (2 * Nat.log 2 n) ^ i := by ring
        omega
      have hdepB : C.depth ≤ B ^ i - 1 := hdep.trans hcdLe
      have hBpos : 1 ≤ B ^ i := Nat.one_le_pow i _ (by dsimp only [B, c]; nlinarith)
      have hcard : Fintype.card (Wire n C.size × Bool) ≤ Fintype.card (Fin (k₀ + 1) → Fin n) := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
        have hwire : Fintype.card (Wire n C.size) = n + C.size := by
          rw [Fintype.card_congr (wireEquivSum n C.size),
            Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
        rw [hwire]
        have := hk₀ n hn2
        nlinarith
      obtain ⟨tailEmb⟩ := Function.Embedding.nonempty_of_card_le hcard
      let enc : (Wire n C.size × Bool) ↪ RecCoord n i c (k₀ + 1) :=
        ⟨fun wp => (seqDCode hnPos c i (B ^ i - 1 - C.program.wireDepths wp.1), tailEmb wp),
          fun _ _ h => tailEmb.injective (congrArg Prod.snd h)⟩
      let flatEnc (wp : Wire n C.size × Bool) : Fin ar → Fin n := recCoordToTuple (enc wp)
      have hflatInj : Function.Injective flatEnc :=
        (recCoordToTuple_injective n i c (k₀ + 1)).comp enc.injective
      let isConstTrueGate : (g : Fin C.size) → Bool → Prop := fun g pol =>
        isSimConstOp bounded (C.program.lines g).op pol
      let isAllGate : (g : Fin C.size) → Bool → Prop := fun g pol =>
        isSimAllOp bounded (C.program.lines g).op pol
      let isExGate : (g : Fin C.size) → Bool → Prop := fun g pol =>
        isSimExOp bounded (C.program.lines g).op pol
      let childPol : (g : Fin C.size) → Bool → Bool := fun g pol =>
        simChildPol bounded (C.program.lines g).op pol
      let auxS : BoolRelInterp (Fin n) L_s := fun {_} sym args =>
        match sym with
        | .accept0 | .accept1False | .accept1True => False
        | .isConstTrue => ∃ g pol, flatEnc (.gate g, pol) = args ∧ isConstTrueGate g pol
        | .isInpTrue => flatEnc (.input (args (Fin.last ar)), true) = Fin.init args
        | .isInpFalse => flatEnc (.input (args (Fin.last ar)), false) = Fin.init args
        | .isAll => ∃ g pol, flatEnc (.gate g, pol) = args ∧ isAllGate g pol
        | .isEx => ∃ g pol, flatEnc (.gate g, pol) = args ∧ isExGate g pol
        | .isOut => flatEnc (C.outputs 0, true) = args
        | .edge => ∃ g pol a, flatEnc (.gate g, pol) = (fun j => args (Fin.castAdd ar j)) ∧
          flatEnc ((C.program.lines g).wires a, childPol g pol) = (fun j => args (Fin.natAdd ar j))
      refine ⟨auxS, fun w => ?_⟩
      let p0 : Fin n := ⟨0, by omega⟩
      let p1 : Fin n := ⟨1, by omega⟩
      have hnotE : ∀ auxD, ¬ isEmpty.Realize w auxS auxD Fin.elim0 := fun _ => by
        simp only [isEmpty, BoolFOFormula.realize_not, BoolFOFormula.realize_ex,
          BoolFOFormula.realize_idxEq, not_not]
        exact ⟨p0, trivial⟩
      have hnotOne : ∀ auxD, ¬ isOne.Realize w auxS auxD Fin.elim0 := fun _ => by
        simp only [isOne, BoolFOFormula.realize_and, BoolFOFormula.realize_not,
          BoolFOFormula.realize_ex, BoolFOFormula.realize_idxLt, not_and, not_not]
        intro _
        refine ⟨p0, p1, ?_⟩
        change Fin.snoc (α := fun _ => Fin n) (Fin.snoc Fin.elim0 p0) p1 (0 : Fin 1).castSucc <
          Fin.snoc (α := fun _ => Fin n) (Fin.snoc Fin.elim0 p0) p1 (Fin.last 1)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Fin.mk_lt_mk.mpr (by omega : 0 < 1)
      have hguardEdge : ∀ (g : Fin C.size) (pol : Bool)
          (a : Fin ((boolSigSim bounded).Arity (C.program.lines g).op)),
          C.program.wireDepths (.gate g) ≤ C.depth →
          recCoordGuard (enc (.gate g, pol))
            (enc ((C.program.lines g).wires a, childPol g pol)) := by
        intro g pol a hle
        rw [recCoordGuard_iff]
        have hlt := wireDepths_lt_gate C.program g a
        have hsub : B ^ i - 1 - C.program.wireDepths (.gate g) <
            B ^ i - 1 - C.program.wireDepths ((C.program.lines g).wires a) := by omega
        exact seqDCode_lt_strictLexHalfRel hnPos hsub (by dsimp only [B] at hBpos ⊢; omega)
      have hrecTrace : ∀ d (wire : Wire n C.size) (pol : Bool),
          C.program.wireDepths wire = d → C.program.wireDepths wire ≤ C.depth →
          (gprRecVal recBody w auxS (emptyDynRel n) Fin.elim0 (enc (wire, pol)) ↔
            C.program.trace (boolInterpSim bounded) w wire = pol) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro wire pol hwd hle
          rw [gprRecVal_eq]
          have hvarY0 : (fun j => bodyEnv Fin.elim0 (enc (wire, pol)) Fin.elim0 (varY0 j)) =
              flatEnc (wire, pol) := by
            funext j
            simp only [varY0, bodyEnv_zero, Function.comp_apply, flatEnc]
            have h1 : Fin.cast (by ring : 0 + (0 + 1) * ar = 0 + ar)
                (Fin.cast (by ring : ar = 0 + (0 + 1) * ar) j) = Fin.natAdd 0 j := by ext; simp
            rw [h1, Fin.append_right]
          have hguardEq : ∀ z : RecCoord n i c (k₀ + 1),
              guardEdge.Realize (fun _ => false) auxS (emptyDynRel n)
                (bodyEnv Fin.elim0 (enc (wire, pol)) (Fin.snoc Fin.elim0 z)) ↔
              auxS .edge (Fin.append (flatEnc (wire, pol)) (recCoordToTuple z)) := by
            intro z
            simp only [guardEdge, BoolFOFormula.realize_staticRel]
            have hargs : (fun j => bodyEnv Fin.elim0 (enc (wire, pol)) (Fin.snoc Fin.elim0 z)
                (Fin.append varY1 varZ1 j)) =
                Fin.append (flatEnc (wire, pol)) (recCoordToTuple z) := by
              funext p
              induction p using Fin.addCases with
              | left p₁ =>
                simp only [Fin.append_left, varY1, bodyEnv_succ, bodyEnv_zero,
                  Function.comp_apply, flatEnc]
                have hcast1 : Fin.cast (by ring : 0 + (0 + 2) * ar = 0 + (0 + 1) * ar + ar)
                    (Fin.cast (by omega : ar + ar = 0 + (0 + 2) * ar) (Fin.castAdd ar p₁)) =
                    Fin.castAdd ar (Fin.cast (by omega : ar = 0 + (0 + 1) * ar) p₁) := by ext; simp
                rw [hcast1, Fin.append_left]
                dsimp only [Function.comp_apply]
                have hcast2 : Fin.cast (by ring : 0 + (0 + 1) * ar = 0 + ar)
                    (Fin.cast (by omega : ar = 0 + (0 + 1) * ar) p₁) = Fin.natAdd 0 p₁ := by
                  ext; simp
                rw [hcast2, Fin.append_right, Fin.append_left]
              | right p₂ =>
                simp only [Fin.append_right, varZ1, bodyEnv_succ, Function.comp_apply]
                have hcast1 : Fin.cast (by ring : 0 + (0 + 2) * ar = 0 + (0 + 1) * ar + ar)
                    (Fin.cast (by omega : ar + ar = 0 + (0 + 2) * ar) (Fin.natAdd ar p₂)) =
                    Fin.natAdd (0 + (0 + 1) * ar) p₂ := by ext; simp; omega
                rw [hcast1, Fin.append_right, Fin.snoc_last]
            rw [hargs]
          have hsnocY : ∀ a : Fin n,
              (fun r : Fin (ar + 1) =>
                Fin.snoc (α := fun _ => Fin n) (bodyEnv Fin.elim0 (enc (wire, pol)) Fin.elim0) a
                  (Fin.snoc (α := fun _ => Fin (0 + (0 + 1) * ar + 1))
                    (fun j => (varY0 j).castSucc) (Fin.last _) r)) =
              Fin.snoc (α := fun _ => Fin n) (flatEnc (wire, pol)) a := fun a => by
            funext r
            cases r using Fin.lastCases with
            | last =>
              rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
            | cast j =>
              simp only [Fin.snoc_castSucc]
              exact congrFun hvarY0 j
          cases wire with
          | input j =>
            have hnoC : ¬ auxS .isConstTrue (flatEnc (.input j, pol)) := by
              rintro ⟨g, pol', h, _⟩; exact absurd (hflatInj h) (by simp)
            have hnoA : ¬ auxS .isAll (flatEnc (.input j, pol)) := by
              rintro ⟨g, pol', h, _⟩; exact absurd (hflatInj h) (by simp)
            have hnoE : ¬ auxS .isEx (flatEnc (.input j, pol)) := by
              rintro ⟨g, pol', h, _⟩; exact absurd (hflatInj h) (by simp)
            have hlastY : ∀ a : Fin n,
                Fin.snoc (α := fun _ => Fin n) (bodyEnv Fin.elim0 (enc (.input j, pol)) Fin.elim0)
                  a (Fin.last (0 + (0 + 1) * ar)) = a := fun a => by rw [Fin.snoc_last]
            simp only [recBody, GPRBodyFormula.realize_or, GPRBodyFormula.realize_and,
              GPRBodyFormula.realize_base, baseFormula, BoolFOFormula.realize_or,
              BoolFOFormula.realize_ex, BoolFOFormula.realize_and, BoolFOFormula.realize_staticRel,
              BoolFOFormula.realize_inputAt, BoolFOFormula.realize_not, hvarY0, hsnocY, hnoC, hnoA,
              hnoE, false_and, false_or, or_false, hlastY, Program.trace_input]
            simp only [auxS, Fin.snoc_last, Fin.init_snoc]
            cases pol
            · constructor
              · rintro (⟨a, h1, _⟩ | ⟨a, h1, h2⟩)
                · exact absurd (hflatInj h1) (by simp)
                · have ha : a = j := by have := hflatInj h1; simpa using this
                  subst ha; simpa using h2
              · intro hw; exact Or.inr ⟨j, rfl, by simp [hw]⟩
            · constructor
              · rintro (⟨a, h1, h2⟩ | ⟨a, h1, _⟩)
                · have ha : a = j := by have := hflatInj h1; simpa using this
                  subst ha; exact h2
                · exact absurd (hflatInj h1) (by simp)
              · intro hw; exact Or.inl ⟨j, rfl, hw⟩
          | gate g =>
            have hnoIT : ∀ a : Fin n, ¬ auxS .isInpTrue (Fin.snoc (flatEnc (.gate g, pol)) a) := by
              intro a h; simp only [auxS, Fin.snoc_last, Fin.init_snoc] at h
              exact absurd (hflatInj h) (by simp)
            have hnoIF : ∀ a : Fin n, ¬ auxS .isInpFalse (Fin.snoc (flatEnc (.gate g, pol)) a) := by
              intro a h; simp only [auxS, Fin.snoc_last, Fin.init_snoc] at h
              exact absurd (hflatInj h) (by simp)
            have huniq : ∀ g' pol', flatEnc (.gate g', pol') = flatEnc (.gate g, pol) →
                g' = g ∧ pol' = pol := fun g' pol' h => by
              have := hflatInj h; simpa using this
            have hS_edge : activeGPRGuardSet bounded auxS Fin.elim0 (enc (.gate g, pol)) Fin.elim0
                guardEdge =
                Finset.univ.image (fun a => enc ((C.program.lines g).wires a, childPol g pol)) := by
              have hiff : ∀ z, z ∈ Finset.univ.image
                  (fun a => enc ((C.program.lines g).wires a, childPol g pol)) ↔
                  recCoordGuard (enc (.gate g, pol)) z ∧
                    guardEdge.Realize (fun _ => false) auxS (emptyDynRel n)
                      (bodyEnv Fin.elim0 (enc (.gate g, pol)) (Fin.snoc Fin.elim0 z)) := by
                intro z
                rw [hguardEq z]
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                dsimp only [auxS]
                rw [show (fun j => Fin.append (flatEnc (.gate g, pol)) (recCoordToTuple z)
                      (Fin.castAdd ar j)) = flatEnc (.gate g, pol) from
                    funext fun j => Fin.append_left _ _ j,
                  show (fun j => Fin.append (flatEnc (.gate g, pol)) (recCoordToTuple z)
                      (Fin.natAdd ar j)) = recCoordToTuple z from
                    funext fun j => Fin.append_right _ _ j]
                constructor
                · rintro ⟨a, rfl⟩
                  exact ⟨hguardEdge g pol a hle, g, pol, a, rfl, rfl⟩
                · rintro ⟨_, g', pol', a, hgp, hz⟩
                  obtain ⟨rfl, rfl⟩ := huniq g' pol' hgp
                  exact ⟨a, recCoordToTuple_injective n i c (k₀ + 1) hz⟩
              rw [activeGPRGuardSet_eq bounded auxS Fin.elim0 (enc (.gate g, pol)) Fin.elim0
                guardEdge hiff]
              cases bounded
              · rfl
              · simp only [↓reduceIte]
                have hfan2 : Boolean.signature.Arity (C.program.lines g).op ≤ 2 :=
                  Program.fanInAtMost_iff.mp C.program.fanInAtMost_two g
                exact @topTwo_eq_self_of_card_le_two _ (recCoordLinearOrder n i c (k₀ + 1)) _
                  (Finset.card_image_le.trans (by simpa using hfan2))
            have hpredIff : ∀ a : Fin ((boolSigSim bounded).Arity (C.program.lines g).op),
                gprRecVal recBody w auxS (emptyDynRel n) Fin.elim0
                  (enc ((C.program.lines g).wires a, childPol g pol)) ↔
                C.program.trace (boolInterpSim bounded) w ((C.program.lines g).wires a) =
                  childPol g pol := fun a => by
              have hlt := wireDepths_lt_gate C.program g a
              exact ih _ (by omega) _ _ rfl (by omega)
            simp only [recBody, GPRBodyFormula.realize_or, GPRBodyFormula.realize_and,
              GPRBodyFormula.realize_base, GPRBodyFormula.realize_guardedAll,
              GPRBodyFormula.realize_guardedEx, GPRBodyFormula.realize_recCall, baseFormula,
              BoolFOFormula.realize_or, BoolFOFormula.realize_ex, BoolFOFormula.realize_and,
              BoolFOFormula.realize_staticRel, BoolFOFormula.realize_inputAt,
              BoolFOFormula.realize_not, hvarY0, hsnocY, hnoIT, hnoIF, false_and, exists_false,
              or_false, hS_edge, Finset.mem_image, Finset.mem_univ, true_and]
            have hAllBranch :
                (∀ z, (∃ a, enc ((C.program.lines g).wires a, childPol g pol) = z) →
                  gprRecVal recBody w auxS (emptyDynRel n) Fin.elim0
                    (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0 z (0 : Fin 1))) ↔
                ∀ a, C.program.trace (boolInterpSim bounded) w ((C.program.lines g).wires a) =
                  childPol g pol := by
              constructor
              · intro h a
                have h1 := h _ ⟨a, rfl⟩
                have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a, childPol g pol)) (0 : Fin 1) =
                    enc ((C.program.lines g).wires a, childPol g pol) := Fin.snoc_last _ _
                rw [hs] at h1
                exact (hpredIff a).mp h1
              · rintro h z ⟨a, rfl⟩
                have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a, childPol g pol)) (0 : Fin 1) =
                    enc ((C.program.lines g).wires a, childPol g pol) := Fin.snoc_last _ _
                rw [hs]
                exact (hpredIff a).mpr (h a)
            have hExBranch :
                (∃ z, (∃ a, enc ((C.program.lines g).wires a, childPol g pol) = z) ∧
                  gprRecVal recBody w auxS (emptyDynRel n) Fin.elim0
                    (Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0 z (0 : Fin 1))) ↔
                ∃ a, C.program.trace (boolInterpSim bounded) w ((C.program.lines g).wires a) =
                  childPol g pol := by
              constructor
              · rintro ⟨z, ⟨a, rfl⟩, h1⟩
                have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a, childPol g pol)) (0 : Fin 1) =
                    enc ((C.program.lines g).wires a, childPol g pol) := Fin.snoc_last _ _
                rw [hs] at h1
                exact ⟨a, (hpredIff a).mp h1⟩
              · rintro ⟨a, ha⟩
                refine ⟨_, ⟨a, rfl⟩, ?_⟩
                have hs : Fin.snoc (α := fun _ => RecCoord n i c (k₀ + 1)) Fin.elim0
                    (enc ((C.program.lines g).wires a, childPol g pol)) (0 : Fin 1) =
                    enc ((C.program.lines g).wires a, childPol g pol) := Fin.snoc_last _ _
                rw [hs]
                exact (hpredIff a).mpr ha
            rw [hAllBranch, hExBranch, Program.trace_gate]
            have hCT : auxS .isConstTrue (flatEnc (.gate g, pol)) ↔ isConstTrueGate g pol :=
              ⟨fun ⟨g', pol', h, hm⟩ => by obtain ⟨rfl, rfl⟩ := huniq g' pol' h; exact hm,
                fun hm => ⟨g, pol, rfl, hm⟩⟩
            have hAC : auxS .isAll (flatEnc (.gate g, pol)) ↔ isAllGate g pol :=
              ⟨fun ⟨g', pol', h, hm⟩ => by obtain ⟨rfl, rfl⟩ := huniq g' pol' h; exact hm,
                fun hm => ⟨g, pol, rfl, hm⟩⟩
            have hEC : auxS .isEx (flatEnc (.gate g, pol)) ↔ isExGate g pol :=
              ⟨fun ⟨g', pol', h, hm⟩ => by obtain ⟨rfl, rfl⟩ := huniq g' pol' h; exact hm,
                fun hm => ⟨g, pol, rfl, hm⟩⟩
            rw [hCT, hAC, hEC]
            dsimp only [isConstTrueGate, isAllGate, isExGate, childPol]
            have hlineStep : ∀ (l : Line (boolSigSim bounded) n C.size),
                isSimConstOp bounded l.op pol ∨
                (isSimAllOp bounded l.op pol ∧
                  ∀ a, C.program.trace (boolInterpSim bounded) w (l.wires a) =
                    simChildPol bounded l.op pol) ∨
                (isSimExOp bounded l.op pol ∧
                  ∃ a, C.program.trace (boolInterpSim bounded) w (l.wires a) =
                    simChildPol bounded l.op pol) ↔
                boolInterpSim bounded l.op
                  (fun a => C.program.trace (boolInterpSim bounded) w (l.wires a)) = pol := by
              rintro ⟨op, ws⟩
              cases bounded
              · cases op <;> cases pol <;>
                  simp [isSimConstOp, isSimAllOp, isSimExOp, simChildPol, boolInterpSim,
                    Boolean.Unbounded.interpretation, Fin.forall_fin_one]
              · cases op with
                | const b =>
                  cases b <;> cases pol <;>
                    simp [isSimConstOp, isSimAllOp, isSimExOp, simChildPol, boolInterpSim,
                      Boolean.interpretation]
                | not =>
                  cases pol <;>
                    simp [isSimConstOp, isSimAllOp, isSimExOp, simChildPol, boolInterpSim,
                      Boolean.interpretation, Fin.forall_fin_one]
                | and =>
                  cases pol <;>
                    simp only [isSimConstOp, isSimAllOp, isSimExOp, simChildPol, boolInterpSim,
                      Boolean.interpretation, Fin.forall_fin_two, Fin.exists_fin_two,
                      false_and, true_and, false_or, or_false] <;>
                    cases C.program.trace Boolean.interpretation w (ws 0) <;>
                    cases C.program.trace Boolean.interpretation w (ws 1) <;> decide
                | or =>
                  cases pol <;>
                    simp only [isSimConstOp, isSimAllOp, isSimExOp, simChildPol, boolInterpSim,
                      Boolean.interpretation, Fin.forall_fin_two, Fin.exists_fin_two,
                      false_and, true_and, false_or, or_false] <;>
                    cases C.program.trace Boolean.interpretation w (ws 0) <;>
                    cases C.program.trace Boolean.interpretation w (ws 1) <;> decide
            exact hlineStep (C.program.lines g)
      simp only [sent, GPRFormula.realize_recBind, GPRFormula.realize_fo, BoolFOFormula.realize_or,
        BoolFOFormula.realize_and, BoolFOFormula.realize_not, hnotE, hnotOne, false_and,
        not_false_eq_true, and_self, true_and, false_or, hGeTwoF, recSym, ars1, consDynRel_zero]
      have hOut : (∃ t : Fin ar → Fin n,
          auxS .isOut t ∧ gprRecPred recBody w auxS (emptyDynRel n)
            (t ∘ Fin.cast (Nat.zero_add ar))) ↔
          C.eval (boolInterpSim bounded) w 0 = true := by
        have heq : gprRecPred recBody w auxS (emptyDynRel n)
            (flatEnc (C.outputs 0, true) ∘ Fin.cast (Nat.zero_add ar)) ↔
            gprRecVal recBody w auxS (emptyDynRel n) Fin.elim0
              (enc (C.outputs 0, true)) := by
          rw [gprRecPred_apply]
          have h0 : (fun j : Fin 0 => (recCoordToTuple (enc (C.outputs 0, true)) ∘
              Fin.cast (Nat.zero_add ar)) (Fin.castAdd ar j)) = Fin.elim0 :=
            funext fun j => j.elim0
          have h1 : (fun j : Fin ar => (recCoordToTuple (enc (C.outputs 0, true)) ∘
              Fin.cast (Nat.zero_add ar)) (Fin.natAdd 0 j)) =
              recCoordToTuple (enc (C.outputs 0, true)) := by funext j; simp
          dsimp only [flatEnc]
          rw [h0, h1, tupleToRecCoord_recCoordToTuple]
        constructor
        · rintro ⟨t, ht, hrec⟩
          dsimp only [auxS] at ht
          subst ht
          exact (hrecTrace _ (C.outputs 0) true rfl (C.outputDepths_le_depth 0)).mp (heq.mp hrec)
        · intro h
          refine ⟨flatEnc (C.outputs 0, true), rfl, heq.mpr ?_⟩
          exact (hrecTrace _ (C.outputs 0) true rfl (C.outputDepths_le_depth 0)).mpr h
      rw [hOut, ← Language.slice_eq_true_iff]
      have hc := congrFun (hcomp w) 0
      simpa [single_apply] using congrArg (· = true) hc.symm

/-- `AC^i ⊆ FO[Arb] + GPR^i` for all `i : ℕ` (`Corollary 4.19(1)`, `⊆` direction). -/
theorem boolean_ac_subset_gpr (i : ℕ) : Boolean.AC i ⊆ GPRClass i false := by
  cases i with
  | zero => exact boolean_ac0_subset_gpr0
  | succ i' => exact fun _ hS => boolean_circuit_subset_gpr_pos (Nat.succ_pos i') false hS

/-- `NC^i ⊆ FO[Arb] + GPR^i_bound` for all `i ≥ 1` (`Corollary 4.19(2)`, `⊆` direction). -/
theorem boolean_nc_subset_gpr_bound {i : ℕ} (hi : 1 ≤ i) :
    Boolean.NC i ⊆ GPRClass i true :=
  fun _ hS => boolean_circuit_subset_gpr_pos hi true hS

/-! ## Headline Corollary 4.19 and `i = 0` Boundary Separation -/

/-- **Corollary 4.19(1)** (`arxiv_ringcircs.tex:1660`):
`AC^i = FO[Arb] + GPR^i` for every `i : ℕ`. -/
theorem boolean_ac_eq_gpr (i : ℕ) : Boolean.AC i = GPRClass i false :=
  Set.Subset.antisymm (boolean_ac_subset_gpr i) (gpr_subset_boolean_ac i)

/-- **Corollary 4.19(2)** (`arxiv_ringcircs.tex:1661`, repaired for `i ≥ 1`):
`NC^i = FO[Arb] + GPR^i_bound` for every `i ≥ 1`. -/
theorem boolean_nc_eq_gpr_bound {i : ℕ} (hi : 1 ≤ i) : Boolean.NC i = GPRClass i true :=
  Set.Subset.antisymm (boolean_nc_subset_gpr_bound hi) (gpr_bound_subset_boolean_nc hi)

/-- The Boolean language of all-`true` words: boundary witness separating `Boolean.NC 0`
from `FO[Arb] + GPR^0_bound` (`Corollary 4.19(2)` at `i = 0`). -/
def allOnesLang : Language Bool :=
  { w : List Bool | ∀ b ∈ w, b = true }

theorem allOnesLang_mem_gpr_bound_zero : allOnesLang ∈ GPRClass 0 true := by
  let φ : GPRSentence (fun _ => Empty) 0 true := .fo (.all (.inputAt rfl 0))
  rw [mem_gprClass_iff]
  refine ⟨fun _ => Empty, fun _ => inferInstance, 0, fun _ _ => inferInstance, φ, fun n => ?_⟩
  refine ⟨(fun {_} e => nomatch e), fun w => ?_⟩
  change (∀ b ∈ List.ofFn w, b = true) ↔ _
  simp only [φ, GPRFormula.realize_fo, BoolFOFormula.realize_all, BoolFOFormula.realize_inputAt,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun a => ?_
  have hs : Fin.snoc (α := fun _ => Fin n) Fin.elim0 a (0 : Fin 1) = a := Fin.snoc_last _ _
  rw [hs]

theorem allOnesLang_notMem_boolean_nc0 : allOnesLang ∉ Boolean.NC 0 := by
  rintro ⟨D, _, _, hfam⟩
  let n := 2 ^ D + 1
  obtain ⟨C, hcomp, hdep, -⟩ := hfam n
  have hd : C.depth ≤ D := by simpa [pow_zero, mul_one] using hdep
  have hsupp : C.inputSupport.card < n := by
    have h1 := C.card_inputSupport_le_depth C.fanInAtMost_two
    have h2 : max 1 2 ^ C.depth ≤ 2 ^ D := by
      have : max 1 2 = 2 := by omega
      rw [this]
      exact Nat.pow_le_pow_right (by omega) hd
    omega
  have hnotUniv : C.inputSupport ≠ Finset.univ := by
    intro hEq
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hsupp
    exact lt_irrefl n hsupp
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ C.inputSupport := by
    by_contra hall
    push Not at hall
    exact hnotUniv (Finset.eq_univ_iff_forall.mpr hall)
  let x : Fin n → Bool := fun _ => true
  let y : Fin n → Bool := Function.update x j₀ false
  have hEq : C.eval Boolean.interpretation x = C.eval Boolean.interpretation y := by
    refine C.dependsOn_eval Boolean.interpretation fun i hi => ?_
    have hne : i ≠ j₀ := fun h => hj₀ (h ▸ Finset.mem_coe.mp hi)
    simp [y, hne]
  have hx : allOnesLang.slice n x = true := by
    rw [Language.slice_eq_true_iff]
    change ∀ b ∈ List.ofFn x, b = true
    simp [x]
  have hy : allOnesLang.slice n y = false := by
    cases h : allOnesLang.slice n y with
    | false => rfl
    | true =>
      rw [Language.slice_eq_true_iff] at h
      change ∀ b ∈ List.ofFn y, b = true at h
      have hmem : y j₀ ∈ List.ofFn y := List.mem_ofFn.mpr ⟨j₀, rfl⟩
      have htf := h (y j₀) hmem
      simp [y] at htf
  have hcx := congrFun (hcomp x) 0
  have hcy := congrFun (hcomp y) 0
  rw [single_apply, hx] at hcx
  rw [single_apply, hy] at hcy
  have htf : true = false := by rw [← hcx, hEq, hcy]
  exact Bool.noConfusion htf

/-- Counterexample showing that `Corollary 4.19(2)` fails at `i = 0`
(`NC^0 ≠ GPR^0_bound`). -/
theorem boolean_nc0_ne_gpr_bound_zero : Boolean.NC 0 ≠ GPRClass 0 true := by
  intro hEq
  exact allOnesLang_notMem_boolean_nc0 (hEq ▸ allOnesLang_mem_gpr_bound_zero)

end

end Papers.arxiv_2302_13764
