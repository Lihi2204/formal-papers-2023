module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minki Hhan, Takashi Yamakawa, Aaram Yun,
   "Quantum Complexity for Discrete Logarithms and Related Problems", arXiv:2307.03065,
   https://arxiv.org/abs/2307.03065, DOI: https://doi.org/10.1007/978-3-031-68391-6_1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2307_03065.ClassicalBounds
public import Papers.arxiv_2307_03065.GGM
public import Papers.arxiv_2307_03065.QGGM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical GGM Lower Bound for `m`-MDL (Theorem 1.2), Sharpness, and Non-Vacuity Witnesses

This module proves Theorem 1.2 (`thm: GGM_MDL`, `main.tex:528-535`, Yun 2015) and its
quantum-local extension (Remark 3, `main.tex:557-559`) of Minki Hhan, Takashi Yamakawa, and
Aaram Yun, "Quantum Complexity for Discrete Logarithms and Related Problems" (`arXiv:2307.03065`),
together with a sharpness construction for unconstrained `m ≫ |G|` and intended-domain
non-vacuity witnesses for all models and main theorems:

- Linear-algebraic collision-set encoding (`mdlTrace`, `mdlSim`) proving that every winning input
  `x : Fin m → ZMod p` of a deterministic GGM algorithm making at most `Q` group operations is
  uniquely determined by its unordered set `E(x)` of at most `m` rank-increasing creation-slot
  collisions among `Q + m + 2` creation slots.
- Combinatorial bound `mdlAdvantage_le_sum_choose` and exact Yun bound
  `thm_ggm_mdl_lower_bound`:
  `Adv_{m-MDL}(A) ≤ e * (e * (Q + m + 1)^2 / (2 * m * |G|))^m`.
- Query complexity lower bounds: unconditionally `(√(2c) / e) * √(m|G|) ≤ Q + m + 1`, and in the
  standard regime `m + 1 ≤ (√(2c) / (2e)) * √(m|G|)` (in particular for any fixed `m ≥ 1` and
  sufficiently large prime `|G|`), `(√(2c) / (2e)) * √(m|G|) ≤ Q = Ω(√(m|G|))`.
- Sharpness / formalization-note counterexample (`mdlTableLookupAlg`,
  `mdl_large_m_query_counterexample`): for any prime `p` and arbitrarily large `m`, a deterministic
  GGM algorithm making only `p - 2` group operation queries (plus free equality queries) solves
  `m`-MDL with probability `1`, demonstrating that restricting `m` relative to `|G|` is necessary
  for the `Ω(√(m|G|))` query lower bound.
- Intended-domain non-vacuity witnesses on `Multiplicative (ZMod 5)`, `QuantumLocalGGMAlg`, and
  `ParallelQGGMAlg`.
-/

public section

namespace Papers.arxiv_2307_03065

/-! ### Creation-Slot Pairs and Linear-Algebraic Collision Encoding -/

/-- Unordered pairs of distinct creation slots in `Fin L`, represented canonically as ordered pairs
`(a, b)` with `a < b`. -/
abbrev SlotPair (L : ℕ) : Type := { e : Fin L × Fin L // e.1 < e.2 }

/-- Construct the canonical `SlotPair L` from two distinct slots `a ≠ b`. -/
def mkSlotPair {L : ℕ} (a b : Fin L) (hab : a ≠ b) : SlotPair L :=
  if h : a < b then ⟨(a, b), h⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩

private theorem card_slotPair (L : ℕ) : Fintype.card (SlotPair L) = L.choose 2 := by
  classical
  have h1 : Fintype.card (SlotPair L) =
      Fintype.card ↥((Finset.univ : Finset (Fin L)).powersetCard 2) := by
    refine Fintype.card_of_bijective
      (f := fun e : SlotPair L ↦
        (⟨{e.1.1, e.1.2}, by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩⟩ :
          { s : Finset (Fin L) // s ∈ (Finset.univ : Finset (Fin L)).powersetCard 2 }))
      ⟨?_, ?_⟩
    · intro e₁ e₂ heq
      have hset : ({e₁.1.1, e₁.1.2} : Finset (Fin L)) = {e₂.1.1, e₂.1.2} :=
        congrArg Subtype.val heq
      have hmem1 : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin L)) := by
        rw [← hset]; exact Finset.mem_insert_self _ _
      have hmem2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin L)) := by
        rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exact absurd (h11.trans h21.symm) (ne_of_lt e₁.2)
      · exact Subtype.ext (Prod.ext h11 h22)
      · exfalso
        have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
        have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
        rw [h12, h21] at hlt1
        exact lt_asymm hlt1 hlt2
      · exact absurd (h12.trans h22.symm) (ne_of_lt e₁.2)
    · intro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      refine ⟨mkSlotPair a b hab, Subtype.ext ?_⟩
      dsimp only [mkSlotPair]
      split_ifs
      · rfl
      · exact Finset.pair_comm b a
  rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Symbolic state during execution of a GGM algorithm on `m`-MDL: tracks the immutable creation
history `forms`, the current table-to-slot map `table`, the next free creation slot `nextSlot`,
and the list `eqs` of discovered independent linear difference forms. -/
private structure MDLState (p m : ℕ) : Type where
  nextSlot : ℕ
  forms : ℕ → AffineForm p m
  table : ℕ → ℕ
  eqs : List (AffineForm p m)

/-- The linear subspace of `Fin m → ZMod p` spanned by the linear parts of discovered equations. -/
private def spanLin {p m : ℕ} [Fact p.Prime] (eqs : List (AffineForm p m)) :
    Submodule (ZMod p) (Fin m → ZMod p) :=
  Submodule.span (ZMod p) { v | ∃ f ∈ eqs, f.lin = v }

private theorem spanLin_cons {p m : ℕ} [Fact p.Prime] (Δ : AffineForm p m)
    (eqs : List (AffineForm p m)) :
    spanLin (Δ :: eqs) = spanLin eqs ⊔ Submodule.span (ZMod p) {Δ.lin} := by
  unfold spanLin
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, rfl | hf, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨f, hf, rfl⟩
  · rintro (⟨f, hf, rfl⟩ | rfl)
    · exact ⟨f, Or.inr hf, rfl⟩
    · exact ⟨Δ, Or.inl rfl, rfl⟩

private theorem finrank_sup_span_singleton {p m : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → ZMod p)) {v : Fin m → ZMod p} (hv : v ∉ W) :
    Module.finrank (ZMod p) ↥(W ⊔ Submodule.span (ZMod p) {v}) =
      Module.finrank (ZMod p) W + 1 := by
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span (ZMod p) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwW, hwV⟩
    rw [SetLike.mem_coe] at hwW
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hwV
    rcases hwV with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv
      have hsmul : c⁻¹ • (c • v) ∈ W := W.smul_mem c⁻¹ hwW
      simpa [smul_smul, inv_mul_cancel₀ hc] using hsmul
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod p) {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
  exact hsum

/-- If `Δ.lin ∈ spanLin eqs`, then `Δ.eval` is constant on the solution set
`{ y | ∀ f ∈ eqs, f.eval y = 0 }`. -/
private theorem eval_eq_of_lin_mem_spanLin {p m : ℕ} [Fact p.Prime]
    {eqs : List (AffineForm p m)} {Δ : AffineForm p m} (hmem : Δ.lin ∈ spanLin eqs)
    {x y : Fin m → ZMod p}
    (hx : ∀ f ∈ eqs, f.eval x = 0) (hy : ∀ f ∈ eqs, f.eval y = 0) :
    Δ.eval y = Δ.eval x := by
  have hdot : ∀ v : Fin m → ZMod p, v ∈ spanLin eqs →
      ∑ j : Fin m, v j * (y j - x j) = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro w ⟨f, hf, rfl⟩
      have hfx := hx f hf
      have hfy := hy f hf
      have hdiff : f.eval y - f.eval x = ∑ j : Fin m, f.lin j * (y j - x j) :=
        f.eval_sub_eval x y
      rw [← hdiff, hfy, hfx, sub_self]
    · simp
    · intro u w _ _ hu hw
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hw, add_zero]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu, mul_zero]
  have h0 := hdot Δ.lin hmem
  have hdiff : Δ.eval y - Δ.eval x = ∑ j : Fin m, Δ.lin j * (y j - x j) :=
    Δ.eval_sub_eval x y
  rw [h0] at hdiff
  exact sub_eq_zero.mp hdiff

private theorem sub_lin_neg {p m : ℕ} (f g : AffineForm p m) :
    (g.sub f).lin = -((f.sub g).lin) := by
  funext j
  simp [AffineForm.sub_lin]

/-- Advance an `MDLState` by one group operation query `(b, i, j, k)`. -/
private def MDLState.stepGroupOp {p m : ℕ} (st : MDLState p m) (b : Bool) (i j k : ℕ) :
    MDLState p m :=
  let f := if b then (st.forms (st.table i)).sub (st.forms (st.table j))
    else (st.forms (st.table i)).add (st.forms (st.table j))
  { nextSlot := st.nextSlot + 1
    forms := Function.update st.forms st.nextSlot f
    table := Function.update st.table k st.nextSlot
    eqs := st.eqs }

/-- Valid state invariant linking an `MDLState` to the algorithm's remaining budget `L` and true
secret vector `x : Fin m → ZMod p`. -/
private structure MDLStateValid {p m L : ℕ} (st : MDLState p m) (A : GGMAlg (Fin m → ZMod p))
    (x : Fin m → ZMod p) : Prop where
  slotBound : st.nextSlot + A.maxGroupOps ≤ L
  tableLt : ∀ r : ℕ, st.table r < st.nextSlot
  eqsHold : ∀ f ∈ st.eqs, f.eval x = 0

/-- Given a real secret `x : Fin m → ZMod p`, trace `A` from `st` and collect the unordered
`Finset (SlotPair L)` of all rank-increasing `true` equality queries encountered during the run. -/
private noncomputable def mdlTrace {p m L : ℕ} [Fact p.Prime] :
    (A : GGMAlg (Fin m → ZMod p)) → (st : MDLState p m) → (x : Fin m → ZMod p) →
      MDLStateValid (L := L) st A x → Finset (SlotPair L)
  | .done _, _, _, _ => ∅
  | .groupOp b i j k next, st, x, hv =>
      have hv' : MDLStateValid (L := L) (st.stepGroupOp b i j k) next x :=
        { slotBound := by
            have := hv.slotBound
            rw [GGMAlg.maxGroupOps_groupOp] at this
            dsimp only [MDLState.stepGroupOp]
            omega
          tableLt := fun r ↦ by
            dsimp only [MDLState.stepGroupOp]
            by_cases hr : r = k
            · subst hr; simp
            · rw [Function.update_of_ne hr]
              exact Nat.lt_succ_of_lt (hv.tableLt r)
          eqsHold := hv.eqsHold }
      mdlTrace next (st.stepGroupOp b i j k) x hv'
  | .eqQuery i j next, st, x, hv =>
      let a := st.table i
      let b := st.table j
      let Δ := (st.forms a).sub (st.forms b)
      have haL : a < L :=
        lt_of_lt_of_le (hv.tableLt i) (Nat.le_trans (Nat.le_add_right _ _) hv.slotBound)
      have hbL : b < L :=
        lt_of_lt_of_le (hv.tableLt j) (Nat.le_trans (Nat.le_add_right _ _) hv.slotBound)
      have hvBranch : ∀ (t : Bool) (eqs' : List (AffineForm p m)),
          (∀ f ∈ eqs', f.eval x = 0) →
          MDLStateValid (L := L) { st with eqs := eqs' } (next t) x := fun t eqs' heqs ↦
        { slotBound := by
            have h1 := hv.slotBound
            rw [GGMAlg.maxGroupOps_eqQuery] at h1
            cases t
            · exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) h1
            · exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) h1
          tableLt := hv.tableLt
          eqsHold := heqs }
      let _ : Decidable (Δ.lin ∈ spanLin st.eqs) := Classical.propDecidable _
      if hdep : Δ.lin ∈ spanLin st.eqs then
        let tDep := @decide (∀ y : Fin m → ZMod p, (∀ f ∈ st.eqs, f.eval y = 0) → Δ.eval y = 0)
          (Classical.propDecidable _)
        mdlTrace (next tDep) st x (hvBranch tDep st.eqs hv.eqsHold)
      else
        have hab : (⟨a, haL⟩ : Fin L) ≠ ⟨b, hbL⟩ := by
          intro hfin
          have hab' : a = b := congrArg Fin.val hfin
          apply hdep
          have h0 : Δ.lin = 0 := by
            funext u
            simp [Δ, AffineForm.sub_lin, hab']
          rw [h0]
          exact Submodule.zero_mem _
        let e := mkSlotPair ⟨a, haL⟩ ⟨b, hbL⟩ hab
        let _ : Decidable ((st.forms a).eval x = (st.forms b).eval x) := Classical.propDecidable _
        if hhit : (st.forms a).eval x = (st.forms b).eval x then
          have hΔx : Δ.eval x = 0 := by
            rw [AffineForm.eval_sub, sub_eq_zero]
            exact hhit
          have heqs' : ∀ f ∈ Δ :: st.eqs, f.eval x = 0 := by
            intro f hf
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hΔx
            · exact hv.eqsHold f hf'
          insert e (mdlTrace (next true) { st with eqs := Δ :: st.eqs } x
            (hvBranch true (Δ :: st.eqs) heqs'))
        else
          mdlTrace (next false) st x (hvBranch false st.eqs hv.eqsHold)

/-- Blind simulator `mdlSim` taking ONLY the unordered set `E : Finset (SlotPair L)` (no access
to `x`!) and returning the terminal `GGMOutput (Fin m → ZMod p)`. -/
private noncomputable def mdlSim {p m L : ℕ} [Fact p.Prime] :
    (A : GGMAlg (Fin m → ZMod p)) → (st : MDLState p m) →
      (hBound : st.nextSlot + A.maxGroupOps ≤ L) → (hLt : ∀ r, st.table r < st.nextSlot) →
      Finset (SlotPair L) → GGMOutput (Fin m → ZMod p)
  | .done out, _, _, _, _ => out
  | .groupOp b i j k next, st, hBound, hLt, E =>
      mdlSim next (st.stepGroupOp b i j k)
        (by
          rw [GGMAlg.maxGroupOps_groupOp] at hBound
          dsimp only [MDLState.stepGroupOp]
          omega)
        (fun r ↦ by
          dsimp only [MDLState.stepGroupOp]
          by_cases hr : r = k
          · subst hr; simp
          · rw [Function.update_of_ne hr]; exact Nat.lt_succ_of_lt (hLt r))
        E
  | .eqQuery i j next, st, hBound, hLt, E =>
      let a := st.table i
      let b := st.table j
      let Δ := (st.forms a).sub (st.forms b)
      have haL : a < L := lt_of_lt_of_le (hLt i) (Nat.le_trans (Nat.le_add_right _ _) hBound)
      have hbL : b < L := lt_of_lt_of_le (hLt j) (Nat.le_trans (Nat.le_add_right _ _) hBound)
      have hBoundBranch : ∀ t : Bool, st.nextSlot + (next t).maxGroupOps ≤ L := fun t ↦ by
        rw [GGMAlg.maxGroupOps_eqQuery] at hBound
        cases t
        · exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) hBound
        · exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) hBound
      let _ : Decidable (Δ.lin ∈ spanLin st.eqs) := Classical.propDecidable _
      if hdep : Δ.lin ∈ spanLin st.eqs then
        let tDep := @decide (∀ y : Fin m → ZMod p, (∀ f ∈ st.eqs, f.eval y = 0) → Δ.eval y = 0)
          (Classical.propDecidable _)
        mdlSim (next tDep) st (hBoundBranch tDep) hLt E
      else
        have hab : (⟨a, haL⟩ : Fin L) ≠ ⟨b, hbL⟩ := by
          intro hfin
          have hab' : a = b := congrArg Fin.val hfin
          apply hdep
          have h0 : Δ.lin = 0 := by funext u; simp [Δ, AffineForm.sub_lin, hab']
          rw [h0]
          exact Submodule.zero_mem _
        let e := mkSlotPair ⟨a, haL⟩ ⟨b, hbL⟩ hab
        if e ∈ E then
          mdlSim (next true) { st with eqs := Δ :: st.eqs } (hBoundBranch true) hLt E
        else
          mdlSim (next false) st (hBoundBranch false) hLt E

/-- Every collision pair recorded by `mdlTrace` whose slots already exist at `st` truly collides
at `x`. -/
private theorem mdlTrace_sound {p m L : ℕ} [Fact p.Prime] :
    ∀ (A : GGMAlg (Fin m → ZMod p)) (st : MDLState p m) (x : Fin m → ZMod p)
      (hv : MDLStateValid (L := L) st A x) (e : SlotPair L),
      e ∈ mdlTrace A st x hv →
      e.1.1.1 < st.nextSlot → e.1.2.1 < st.nextSlot →
      (st.forms e.1.1.1).eval x = (st.forms e.1.2.1).eval x
  | .done _, _, _, _, _, he, _, _ => absurd he (Finset.notMem_empty _)
  | .groupOp b i j k next, st, x, hv, e, he, h1, h2 => by
      have ih := mdlTrace_sound next (st.stepGroupOp b i j k) x _ e he
        (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
      dsimp only [MDLState.stepGroupOp] at ih
      rw [Function.update_of_ne (Nat.ne_of_lt h1), Function.update_of_ne (Nat.ne_of_lt h2)] at ih
      exact ih
  | .eqQuery i j next, st, x, hv, e, he, h1, h2 => by
      unfold mdlTrace at he
      dsimp only at he
      split_ifs at he with hdep hhit
      · exact mdlTrace_sound (next _) st x _ e he h1 h2
      · rcases Finset.mem_insert.mp he with rfl | he'
        · dsimp only [mkSlotPair]
          split_ifs
          · exact hhit
          · exact hhit.symm
        · exact mdlTrace_sound (next true)
            { st with eqs := ((st.forms (st.table i)).sub (st.forms (st.table j))) :: st.eqs }
            x _ e he' h1 h2
      · exact mdlTrace_sound (next false) st x _ e he h1 h2

/-- Rank invariant: `|mdlTrace A st x| + finrank (spanLin st.eqs) ≤ m`. -/
private theorem mdlTrace_card_add_finrank_le {p m L : ℕ} [Fact p.Prime] :
    ∀ (A : GGMAlg (Fin m → ZMod p)) (st : MDLState p m) (x : Fin m → ZMod p)
      (hv : MDLStateValid (L := L) st A x),
      (mdlTrace A st x hv).card + Module.finrank (ZMod p) (spanLin st.eqs) ≤ m
  | .done _, st, _, _ => by
      simp only [mdlTrace, Finset.card_empty, zero_add]
      calc Module.finrank (ZMod p) (spanLin st.eqs)
          ≤ Module.finrank (ZMod p) (Fin m → ZMod p) := Submodule.finrank_le _
        _ = m := by simp
  | .groupOp b i j k next, st, x, hv =>
      mdlTrace_card_add_finrank_le next (st.stepGroupOp b i j k) x _
  | .eqQuery i j next, st, x, hv => by
      unfold mdlTrace
      dsimp only
      split_ifs with hdep hhit
      · exact mdlTrace_card_add_finrank_le (next _) st x _
      · let Δ := (st.forms (st.table i)).sub (st.forms (st.table j))
        have hv' : MDLStateValid (L := L) { st with eqs := Δ :: st.eqs } (next true) x :=
          { slotBound := by
              have h1 := hv.slotBound
              rw [GGMAlg.maxGroupOps_eqQuery] at h1
              exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) h1
            tableLt := hv.tableLt
            eqsHold := fun f hf ↦ by
              rcases List.mem_cons.mp hf with rfl | hf'
              · rw [AffineForm.eval_sub, sub_eq_zero]
                exact hhit
              · exact hv.eqsHold f hf' }
        have ih := mdlTrace_card_add_finrank_le (L := L) (next true)
          { st with eqs := Δ :: st.eqs } x hv'
        have hfr : Module.finrank (ZMod p) (spanLin (Δ :: st.eqs)) =
            Module.finrank (ZMod p) (spanLin st.eqs) + 1 := by
          rw [spanLin_cons]
          exact finrank_sup_span_singleton (spanLin st.eqs) hdep
        rw [hfr] at ih
        dsimp only [Δ] at ih
        refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _) ?_
        omega
      · exact mdlTrace_card_add_finrank_le (next false) st x _

/-- Key decoder agreement lemma: given any superset `E ⊇ mdlTrace A st x` whose extra pairs already
lie in `spanLin st.eqs`, the blind simulator `mdlSim A st E` produces the exact terminal
`GGMOutput` reached by executing `A` on `x` (so whenever `A.run` returns `Sum.inl y`,
`mdlSim` returns `GGMOutput.classical y`). -/
private theorem mdlSim_eq_of_run_inl {p m L : ℕ} [Fact p.Prime] :
    ∀ (A : GGMAlg (Fin m → ZMod p)) (st : MDLState p m) (x : Fin m → ZMod p)
      (hv : MDLStateValid (L := L) st A x) (E : Finset (SlotPair L)),
      mdlTrace A st x hv ⊆ E →
      (∀ e ∈ E, e ∉ mdlTrace A st x hv →
        e.1.1.1 < st.nextSlot ∧ e.1.2.1 < st.nextSlot ∧
          ((st.forms e.1.1.1).sub (st.forms e.1.2.1)).lin ∈ spanLin st.eqs) →
      ∀ y : Fin m → ZMod p,
        A.run (fun r ↦ (st.forms (st.table r)).eval x) = Sum.inl y →
        mdlSim A st hv.slotBound hv.tableLt E = GGMOutput.classical y
  | .done out, st, x, hv, E, _, _, y, hrun => by
      cases out with
      | classical z =>
        simp only [GGMAlg.run_done, GGMOutput.eval_classical] at hrun
        simp only [mdlSim, Sum.inl.inj hrun]
      | group idx =>
        simp only [GGMAlg.run_done, GGMOutput.eval_group] at hrun
        exact absurd hrun (by simp)
  | .groupOp b i j k next, st, x, hv, E, hsub, hextra, y, hrun => by
      simp only [GGMAlg.run_groupOp] at hrun
      simp only [mdlSim]
      have htab : ggmGroupOpStep (fun r ↦ (st.forms (st.table r)).eval x) b i j k =
          fun r ↦ ((st.stepGroupOp b i j k).forms ((st.stepGroupOp b i j k).table r)).eval x := by
        funext r
        dsimp only [MDLState.stepGroupOp]
        by_cases hr : r = k
        · subst hr
          rw [ggmGroupOpStep_same, Function.update_self, Function.update_self]
          cases b <;> simp
        · rw [ggmGroupOpStep_ne _ _ _ _ _ _ hr, Function.update_of_ne hr]
          have hne : st.table r ≠ st.nextSlot := Nat.ne_of_lt (hv.tableLt r)
          rw [Function.update_of_ne hne]
      rw [htab] at hrun
      refine mdlSim_eq_of_run_inl next (st.stepGroupOp b i j k) x _ E hsub (fun e he hnot ↦ ?_) y
        hrun
      obtain ⟨h1, h2, hsp⟩ := hextra e he hnot
      refine ⟨Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, ?_⟩
      dsimp only [MDLState.stepGroupOp]
      rw [Function.update_of_ne (Nat.ne_of_lt h1), Function.update_of_ne (Nat.ne_of_lt h2)]
      exact hsp
  | .eqQuery i j next, st, x, hv, E, hsub, hextra, y, hrun => by
      let a := st.table i
      let b := st.table j
      let Δ := (st.forms a).sub (st.forms b)
      unfold mdlTrace at hsub hextra
      unfold mdlSim
      dsimp only at hsub hextra ⊢
      by_cases hdep : Δ.lin ∈ spanLin st.eqs
      · -- Dependent query (`Δ.lin ∈ spanLin st.eqs`)
        have hdep' : ((st.forms (st.table i)).sub (st.forms (st.table j))).lin ∈ spanLin st.eqs :=
          hdep
        simp only [hdep', ↓reduceDIte] at hsub hextra ⊢
        have hiff : (st.forms (st.table i)).eval x = (st.forms (st.table j)).eval x ↔
            ∀ z : Fin m → ZMod p, (∀ f ∈ st.eqs, f.eval z = 0) →
              ((st.forms (st.table i)).sub (st.forms (st.table j))).eval z = 0 := by
          constructor
          · intro hev z hz
            rw [eval_eq_of_lin_mem_spanLin hdep' hv.eqsHold hz, AffineForm.eval_sub, sub_eq_zero]
            exact hev
          · intro hall
            have h0 := hall x hv.eqsHold
            rwa [AffineForm.eval_sub, sub_eq_zero] at h0
        have hdec : decide ((st.forms (st.table i)).eval x = (st.forms (st.table j)).eval x) =
            @decide (∀ z : Fin m → ZMod p, (∀ f ∈ st.eqs, f.eval z = 0) →
              ((st.forms (st.table i)).sub (st.forms (st.table j))).eval z = 0)
            (Classical.propDecidable _) :=
          decide_eq_decide.mpr hiff
        rw [GGMAlg.run_eqQuery] at hrun
        rw [hdec] at hrun
        exact mdlSim_eq_of_run_inl (next _) st x _ E hsub hextra y hrun
      · -- Independent query (`Δ.lin ∉ spanLin st.eqs`)
        have hdep' : ((st.forms (st.table i)).sub (st.forms (st.table j))).lin ∉ spanLin st.eqs :=
          hdep
        simp only [hdep', ↓reduceDIte] at hsub hextra ⊢
        have haL : st.table i < L :=
          lt_of_lt_of_le (hv.tableLt i) (Nat.le_trans (Nat.le_add_right _ _) hv.slotBound)
        have hbL : st.table j < L :=
          lt_of_lt_of_le (hv.tableLt j) (Nat.le_trans (Nat.le_add_right _ _) hv.slotBound)
        have hab : (⟨st.table i, haL⟩ : Fin L) ≠ ⟨st.table j, hbL⟩ := by
          intro hfin
          have hab' : st.table i = st.table j := congrArg Fin.val hfin
          apply hdep'
          have h0 : ((st.forms (st.table i)).sub (st.forms (st.table j))).lin = 0 := by
            funext u
            simp [AffineForm.sub_lin, hab']
          rw [h0]
          exact Submodule.zero_mem _
        let e : SlotPair L := mkSlotPair ⟨st.table i, haL⟩ ⟨st.table j, hbL⟩ hab
        by_cases hhit : (st.forms (st.table i)).eval x = (st.forms (st.table j)).eval x
        · -- Real answer = `true`: necessarily `e ∈ E`.
          simp only [hhit, ↓reduceDIte] at hsub hextra
          have hMem : e ∈ E := hsub (Finset.mem_insert_self _ _)
          have hMem' : mkSlotPair ⟨st.table i, haL⟩ ⟨st.table j, hbL⟩ hab ∈ E := hMem
          simp only [hMem', ↓reduceIte]
          rw [GGMAlg.run_eqQuery] at hrun
          simp only [hhit, decide_true] at hrun
          have hvTrue : MDLStateValid (L := L) { st with eqs := Δ :: st.eqs } (next true) x :=
            { slotBound := by
                have h1 := hv.slotBound
                rw [GGMAlg.maxGroupOps_eqQuery] at h1
                exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) h1
              tableLt := hv.tableLt
              eqsHold := fun f hf ↦ by
                rcases List.mem_cons.mp hf with rfl | hf'
                · rw [AffineForm.eval_sub, sub_eq_zero]
                  exact hhit
                · exact hv.eqsHold f hf' }
          have hsub' : mdlTrace (next true) { st with eqs := Δ :: st.eqs } x hvTrue ⊆ E :=
            Finset.Subset.trans (Finset.subset_insert _ _) hsub
          refine mdlSim_eq_of_run_inl (next true) { st with eqs := Δ :: st.eqs } x hvTrue E hsub'
            (fun e' he' hnot' ↦ ?_) y hrun
          by_cases heq : e' = e
          · subst heq
            dsimp only [e, mkSlotPair]
            split_ifs
            · refine ⟨hv.tableLt i, hv.tableLt j, ?_⟩
              rw [spanLin_cons]
              exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
            · refine ⟨hv.tableLt j, hv.tableLt i, ?_⟩
              dsimp only
              rw [spanLin_cons, sub_lin_neg (st.forms (st.table i)) (st.forms (st.table j))]
              exact Submodule.neg_mem (spanLin st.eqs ⊔ Submodule.span (ZMod p) {Δ.lin})
                (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
          · have hnotIns : e' ∉ insert e
                (mdlTrace (next true) { st with eqs := Δ :: st.eqs } x hvTrue) := by
              rw [Finset.mem_insert]
              push Not
              exact ⟨heq, hnot'⟩
            obtain ⟨h1, h2, hsp⟩ := hextra e' he' hnotIns
            refine ⟨h1, h2, ?_⟩
            rw [spanLin_cons]
            exact Submodule.mem_sup_left hsp
        · -- Real answer = `false`: necessarily `e ∉ E`.
          simp only [hhit, ↓reduceDIte] at hsub hextra
          have hvFalse : MDLStateValid (L := L) st (next false) x :=
            { slotBound := by
                have h1 := hv.slotBound
                rw [GGMAlg.maxGroupOps_eqQuery] at h1
                exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) h1
              tableLt := hv.tableLt
              eqsHold := hv.eqsHold }
          have hnotMem : e ∉ E := by
            intro hMem
            by_cases htr : e ∈ mdlTrace (next false) st x hvFalse
            · have hsnd := mdlTrace_sound (next false) st x hvFalse e htr
                (by dsimp only [e, mkSlotPair]; split_ifs <;>
                  [exact hv.tableLt i; exact hv.tableLt j])
                (by dsimp only [e, mkSlotPair]; split_ifs <;>
                  [exact hv.tableLt j; exact hv.tableLt i])
              dsimp only [e, mkSlotPair] at hsnd
              split_ifs at hsnd
              · exact hhit hsnd
              · exact hhit hsnd.symm
            · obtain ⟨_, _, hsp⟩ := hextra e hMem htr
              dsimp only [e, mkSlotPair] at hsp
              split_ifs at hsp
              · exact hdep' hsp
              · dsimp only at hsp
                rw [sub_lin_neg (st.forms (st.table i)) (st.forms (st.table j))] at hsp
                have hneg := Submodule.neg_mem (spanLin st.eqs) hsp
                rw [neg_neg] at hneg
                exact hdep' hneg
          have hnotMem' : mkSlotPair ⟨st.table i, haL⟩ ⟨st.table j, hbL⟩ hab ∉ E := hnotMem
          simp only [hnotMem', ↓reduceIte]
          rw [GGMAlg.run_eqQuery] at hrun
          simp only [hhit, decide_false] at hrun
          exact mdlSim_eq_of_run_inl (next false) st x hvFalse E hsub hextra y hrun

/-- Exact combinatorial upper bound for deterministic `m`-MDL algorithms in the classical GGM
(Yun 2015 core counting theorem): at most `∑_{k=0}^m choose (choose (Q + m + 2) 2) k` secret
tuples `x : Fin m → ZMod p` can be solved. -/
theorem mdlAdvantage_le_sum_choose {p m Q : ℕ} [Fact p.Prime]
    (A : GGMAlg (Fin m → ZMod p)) (hQ : A.maxGroupOps ≤ Q) :
    mdlAdvantage p m A ≤
      ((∑ k ∈ Finset.range (m + 1), ((Q + m + 2).choose 2).choose k : ℕ) : ℝ) /
        ((p : ℝ) ^ m) := by
  classical
  let L := Q + m + 2
  let st₀ : MDLState p m :=
    { nextSlot := m + 2
      forms := fun s ↦
        if s = 1 then AffineForm.one p m
        else if h : 2 ≤ s ∧ s ≤ m + 1 then AffineForm.var p ⟨s - 2, by omega⟩
        else AffineForm.zero p m
      table := fun r ↦ if 1 ≤ r ∧ r ≤ m + 1 then r else 0
      eqs := [] }
  have hv₀ : ∀ x : Fin m → ZMod p, MDLStateValid (L := L) st₀ A x := fun x ↦
    { slotBound := by dsimp only [st₀, L]; omega
      tableLt := fun r ↦ by dsimp only [st₀]; split_ifs <;> omega
      eqsHold := fun f hf ↦ absurd hf (List.not_mem_nil) }
  have hInit : ∀ x : Fin m → ZMod p,
      mdlInit x = fun r ↦ (st₀.forms (st₀.table r)).eval x := by
    intro x
    funext r
    dsimp only [st₀]
    by_cases h0 : r = 0
    · subst h0; simp
    · by_cases h1 : r = 1
      · subst h1; simp
      · by_cases h2 : 2 ≤ r ∧ r ≤ m + 1
        · have h1r : 1 ≤ r ∧ r ≤ m + 1 := ⟨by omega, h2.2⟩
          have hr : r = (r - 2) + 2 := by omega
          have hfin : (⟨r - 2, by omega⟩ : Fin m).1 + 2 = r := hr.symm
          rw [← hfin, mdlInit_succ x ⟨r - 2, by omega⟩]
          simp [h1r, h1, h2]
        · have hgt : m + 1 < r := by omega
          have hnot : ¬ (1 ≤ r ∧ r ≤ m + 1) := by omega
          rw [mdlInit_of_gt x hgt]
          simp [hnot]
  let win := Finset.univ.filter fun x : Fin m → ZMod p ↦ A.run (mdlInit x) = Sum.inl x
  let target : Finset (Finset (SlotPair L)) :=
    (Finset.univ : Finset (SlotPair L)).powerset.filter fun E ↦ E.card ≤ m
  let Φ : (Fin m → ZMod p) → Finset (SlotPair L) := fun x ↦ mdlTrace A st₀ x (hv₀ x)
  have hMaps : ∀ x ∈ win, Φ x ∈ target := by
    intro x _
    simp only [target, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    have hcard := mdlTrace_card_add_finrank_le A st₀ x (hv₀ x)
    change (mdlTrace A st₀ x (hv₀ x)).card ≤ m
    omega
  have hInj : Set.InjOn Φ (win : Set (Fin m → ZMod p)) := by
    intro x hx y hy hΦ
    simp only [win, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [hInit x] at hx
    rw [hInit y] at hy
    have hsx := mdlSim_eq_of_run_inl A st₀ x (hv₀ x) (Φ x) Finset.Subset.rfl
      (fun e he hnot ↦ absurd he hnot) x hx
    have hsy := mdlSim_eq_of_run_inl A st₀ y (hv₀ y) (Φ y) Finset.Subset.rfl
      (fun e he hnot ↦ absurd he hnot) y hy
    rw [hΦ] at hsx
    have hcl : GGMOutput.classical x = GGMOutput.classical y := hsx.symm.trans hsy
    exact GGMOutput.classical.inj hcl
  have hTargetCard : target.card =
      ∑ k ∈ Finset.range (m + 1), ((Q + m + 2).choose 2).choose k := by
    have hunion : target =
        (Finset.range (m + 1)).biUnion
          (fun k ↦ (Finset.univ : Finset (SlotPair L)).powersetCard k) := by
      ext E
      simp only [target, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hle
        exact ⟨E.card, Nat.lt_succ_of_le hle, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact Nat.lt_succ_iff.mp hk
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, card_slotPair]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      rw [Finset.mem_powersetCard] at hE₁ hE₂
      exact hne (hE₁.2.symm.trans hE₂.2)
  have hWinLe : win.card ≤ ∑ k ∈ Finset.range (m + 1), ((Q + m + 2).choose 2).choose k := by
    rw [← hTargetCard]
    exact Finset.card_le_card_of_injOn Φ hMaps hInj
  rw [mdlAdvantage_eq_card_div]
  have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) m
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hWinLe) hpm.le

/-! ### Elementary Combinatorial and Stirling-Type Inequalities for Theorem 1.2 -/

private theorem two_mul_choose_le_succ {P k : ℕ} (hP : 3 * k ≤ P) (hk : 1 ≤ k) :
    2 * P.choose (k - 1) ≤ P.choose k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hrec : P.choose (k' + 1) * (k' + 1) = (P - k') * P.choose k' := by
      have h := Nat.choose_succ_right_eq P k'
      linarith
    have h2 : 2 * (k' + 1) ≤ P - k' := by omega
    have hmul : 2 * P.choose k' * (k' + 1) ≤ P.choose (k' + 1) * (k' + 1) := by
      calc 2 * P.choose k' * (k' + 1)
          = (2 * (k' + 1)) * P.choose k' := by ring
        _ ≤ (P - k') * P.choose k' := Nat.mul_le_mul_right _ h2
        _ = P.choose (k' + 1) * (k' + 1) := hrec.symm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k')

private theorem sum_choose_le_two_mul_choose {P m : ℕ} (hP : 3 * m ≤ P) :
    ∑ k ∈ Finset.range (m + 1), P.choose k ≤ 2 * P.choose m := by
  suffices h : ∀ n ≤ m, ∑ k ∈ Finset.range (n + 1), P.choose k ≤ 2 * P.choose n by
    exact h m le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n' ih =>
    intro hle
    rw [Finset.sum_range_succ]
    have h1 := ih (Nat.le_of_succ_le hle)
    have h2 := two_mul_choose_le_succ (P := P) (k := n' + 1) (by omega) (Nat.succ_pos n')
    simp only [Nat.add_sub_cancel] at h2
    omega

private theorem real_exp_nat_mul (n : ℕ) (x : ℝ) : Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, ih, pow_succ]

private theorem two_mul_pow_div_factorial_le_exp {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (m : ℝ)) (Nat.cast_nonneg m) (m + 1)
  have hmem1 : m - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hmem2 : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hne : m - 1 ≠ m := by omega
  have hsub : ({m - 1, m} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hpair : ∑ k ∈ ({m - 1, m} : Finset ℕ), (m : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
  rw [Finset.sum_pair hne] at hpair
  have hterm : (m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) =
      (m : ℝ) ^ m / (m.factorial : ℝ) := by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hmpos : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfpos : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
      field_simp [hmpos, hfpos]
  rw [hterm] at hpair
  have h2 : 2 * (m : ℝ) ^ m / (m.factorial : ℝ) =
      (m : ℝ) ^ m / (m.factorial : ℝ) + (m : ℝ) ^ m / (m.factorial : ℝ) := by ring
  linarith

/-- Explicit non-asymptotic Yun (2015) bound for deterministic `m`-MDL algorithms in the classical
GGM: for all prime `p`, `m ≥ 1`, `Q ≥ 1`, and deterministic `A` with `maxGroupOps ≤ Q`,
`Adv_{m-MDL}(A) ≤ e * (e * (Q + m + 1)^2 / (2 * m * p))^m`. -/
theorem mdlAdvantage_le_yun {p m Q : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hQpos : 1 ≤ Q)
    (A : GGMAlg (Fin m → ZMod p)) (hQ : A.maxGroupOps ≤ Q) :
    mdlAdvantage p m A ≤
      Real.exp 1 *
        (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ) * (p : ℝ))) ^ m := by
  have hcomb := mdlAdvantage_le_sum_choose A hQ
  let P : ℕ := (Q + m + 2).choose 2
  have h2P : 2 * P = (Q + m + 2) * (Q + m + 1) := by
    dsimp only [P]
    have hc := Nat.choose_two_right (Q + m + 2)
    have hdiv : 2 ∣ (Q + m + 2) * (Q + m + 2 - 1) :=
      (Nat.even_mul_pred_self (Q + m + 2)).two_dvd
    rw [hc, Nat.mul_div_cancel' hdiv]
    rfl
  have hPge : 3 * m ≤ P := by
    have hmul : 6 * m ≤ (Q + m + 2) * (Q + m + 1) := by nlinarith
    omega
  have hsumLe : ∑ k ∈ Finset.range (m + 1), P.choose k ≤ 2 * P.choose m :=
    sum_choose_le_two_mul_choose hPge
  have hchooseFact : P.choose m * m.factorial ≤ P ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow P m
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfactPos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hStirling : (2 : ℝ) / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have hexp := two_mul_pow_div_factorial_le_exp hm
    have hexpPow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← real_exp_nat_mul, mul_one]
    rw [hexpPow] at hexp
    rw [div_pow, div_le_div_iff₀ hfactPos (pow_pos hmPos m)]
    have h1 := (div_le_iff₀ hfactPos).mp hexp
    linarith
  have hPR : (P : ℝ) = ((Q + m + 2 : ℝ) * (Q + m + 1 : ℝ)) / 2 := by
    have h2PR : (2 : ℝ) * (P : ℝ) = (Q + m + 2 : ℝ) * (Q + m + 1 : ℝ) := by exact_mod_cast h2P
    linarith
  have hNum : ((∑ k ∈ Finset.range (m + 1), P.choose k : ℕ) : ℝ) ≤
      Real.exp 1 * (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) ^ m := by
    have h1 : ((∑ k ∈ Finset.range (m + 1), P.choose k : ℕ) : ℝ) ≤ 2 * (P.choose m : ℝ) := by
      exact_mod_cast hsumLe
    have h2 : (P.choose m : ℝ) ≤ (P : ℝ) ^ m / (m.factorial : ℝ) := by
      rw [le_div_iff₀ hfactPos]
      exact_mod_cast hchooseFact
    have h3 : 2 * (P.choose m : ℝ) ≤ (Real.exp 1 * (P : ℝ) / (m : ℝ)) ^ m := by
      calc 2 * (P.choose m : ℝ)
          ≤ 2 * ((P : ℝ) ^ m / (m.factorial : ℝ)) := by linarith
        _ = (2 / (m.factorial : ℝ)) * (P : ℝ) ^ m := by ring
        _ ≤ (Real.exp 1 / (m : ℝ)) ^ m * (P : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hStirling (pow_nonneg (Nat.cast_nonneg P) m)
        _ = (Real.exp 1 * (P : ℝ) / (m : ℝ)) ^ m := by
            rw [← mul_pow]
            congr 1
            ring
    have hQ1Pos : (0 : ℝ) < (Q + m + 1 : ℝ) := by positivity
    have hFactor : Real.exp 1 * (P : ℝ) / (m : ℝ) =
        (1 + 1 / (Q + m + 1 : ℝ)) * (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) := by
      rw [hPR]
      field_simp [hQ1Pos.ne', hmPos.ne']
      ring
    have hExpBound : (1 + 1 / (Q + m + 1 : ℝ)) ^ m ≤ Real.exp 1 := by
      have hle1 : 1 + 1 / (Q + m + 1 : ℝ) ≤ Real.exp (1 / (Q + m + 1 : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (1 / (Q + m + 1 : ℝ))
      have hpow : (1 + 1 / (Q + m + 1 : ℝ)) ^ m ≤ (Real.exp (1 / (Q + m + 1 : ℝ))) ^ m :=
        pow_le_pow_left₀ (by positivity) hle1 m
      rw [← real_exp_nat_mul] at hpow
      refine le_trans hpow (Real.exp_le_exp.mpr ?_)
      rw [mul_one_div, div_le_one hQ1Pos]
      linarith
    calc ((∑ k ∈ Finset.range (m + 1), P.choose k : ℕ) : ℝ)
        ≤ 2 * (P.choose m : ℝ) := h1
      _ ≤ (Real.exp 1 * (P : ℝ) / (m : ℝ)) ^ m := h3
      _ = (1 + 1 / (Q + m + 1 : ℝ)) ^ m *
            (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) ^ m := by
          rw [hFactor, mul_pow]
      _ ≤ Real.exp 1 * (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) ^ m :=
          mul_le_mul_of_nonneg_right hExpBound (by positivity)
  refine le_trans hcomb ?_
  calc ((∑ k ∈ Finset.range (m + 1), P.choose k : ℕ) : ℝ) / ((p : ℝ) ^ m)
      ≤ (Real.exp 1 * (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ))) ^ m) /
          ((p : ℝ) ^ m) := div_le_div_of_nonneg_right hNum (pow_nonneg hpPos.le m)
    _ = Real.exp 1 * (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ) * (p : ℝ))) ^ m := by
        rw [mul_div_assoc, ← div_pow]
        congr 2
        ring

/-! ### Theorem 1.2: Unified Statements for Prime-Order Cyclic Groups and Remark 3 -/

/-- Theorem 1.2 (`thm: GGM_MDL`, `main.tex:528-535`, Yun 2015):
For any prime-order cyclic group `G` with generator `g`, any positive integers `m ≥ 1` and `Q ≥ 1`,
and any randomized GGM adversary making at most `Q` group operation queries for the `m`-MDL
problem, `Adv_{m-MDL}(A) ≤ e * (e * (Q + m + 1)^2 / (2 * m * |G|))^m`. -/
theorem thm_ggm_mdl_lower_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {m Q : ℕ} (hm : 1 ≤ m) (hQpos : 1 ≤ Q)
    (R : RandGGMAlg (Fin m → ZMod (Fintype.card G)) Q) :
    mdlAdvantageGroup g hg m R ≤
      Real.exp 1 *
        (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ) * (Fintype.card G : ℝ))) ^ m := by
  have hfact : Fact (Fintype.card G).Prime := ⟨hp⟩
  have hnz : NeZero (Fintype.card G) := ⟨hp.ne_zero⟩
  rw [mdlAdvantageGroup_eq_rand]
  exact mdlAdvantageRand_le_of_det (Fintype.card G) m R fun A hA ↦
    mdlAdvantage_le_yun hm hQpos A hA

/-- Unconditional query-plus-instance lower bound derived from Theorem 1.2 (`main.tex:528-535`):
for any constant `c ∈ (0, 1]` and any `m`-MDL adversary with advantage `≥ c`,
`(√(2c) / e) * √(m * |G|) ≤ Q + m + 1`. -/
theorem thm_ggm_mdl_query_plus_m_lower_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {m Q : ℕ} (hm : 1 ≤ m) (hQpos : 1 ≤ Q)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (R : RandGGMAlg (Fin m → ZMod (Fintype.card G)) Q)
    (hAdv : c ≤ mdlAdvantageGroup g hg m R) :
    (Real.sqrt (2 * c) / Real.exp 1) * Real.sqrt ((m : ℝ) * (Fintype.card G : ℝ)) ≤
      (Q + m + 1 : ℝ) := by
  have hbound := le_trans hAdv (thm_ggm_mdl_lower_bound hp g hg hm hQpos R)
  have hePos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have heGt1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  let u : ℝ := Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ) * (Fintype.card G : ℝ))
  have huNonneg : 0 ≤ u := by positivity
  have hcu : c / Real.exp 1 ≤ u ^ m := (div_le_iff₀' hePos).mpr hbound
  have hceLt1 : c / Real.exp 1 < 1 := (div_lt_one hePos).mpr (lt_of_le_of_lt hc1 heGt1)
  have huGe : c / Real.exp 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    have huLt1 : u < 1 := lt_trans hlt hceLt1
    have hpow : u ^ m ≤ u := by
      have hm1 : 1 ≤ m := hm
      calc u ^ m ≤ u ^ 1 := pow_le_pow_of_le_one huNonneg huLt1.le hm1
        _ = u := pow_one u
    linarith
  have hdenPos : (0 : ℝ) < 2 * (m : ℝ) * (Fintype.card G : ℝ) := by
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hpPos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hp.pos
    positivity
  have hsq : (2 * c / (Real.exp 1) ^ 2) * ((m : ℝ) * (Fintype.card G : ℝ)) ≤
      (Q + m + 1 : ℝ) ^ 2 := by
    have h1 : (c / Real.exp 1) * (2 * (m : ℝ) * (Fintype.card G : ℝ)) ≤
        Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) := (le_div_iff₀ hdenPos).mp huGe
    have h2 : (c / Real.exp 1) * (2 * (m : ℝ) * (Fintype.card G : ℝ)) / Real.exp 1 ≤
        (Q + m + 1 : ℝ) ^ 2 := (div_le_iff₀' hePos).mpr h1
    have h3 : (c / Real.exp 1) * (2 * (m : ℝ) * (Fintype.card G : ℝ)) / Real.exp 1 =
        (2 * c / (Real.exp 1) ^ 2) * ((m : ℝ) * (Fintype.card G : ℝ)) := by
      field_simp [hePos.ne']
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hePos.le,
    Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- Theorem 1.2 (`thm: GGM_MDL`, `main.tex:534`, query complexity corollary):
whenever `m` lies in the standard regime `m + 1 ≤ (√(2c) / (2e)) * √(m * |G|)` (which holds in
particular for every fixed `m ≥ 1` and all sufficiently large prime-order groups `G`), any
constant-advantage (`≥ c ∈ (0, 1]`) GGM algorithm solving `m`-MDL makes at least
`(√(2c) / (2e)) * √(m * |G|) = Ω(√(m * |G|))` group operation queries. -/
theorem thm_ggm_mdl_query_lower_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {m Q : ℕ} (hm : 1 ≤ m) (hQpos : 1 ≤ Q)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hRegime : (m + 1 : ℝ) ≤
      (Real.sqrt (2 * c) / (2 * Real.exp 1)) * Real.sqrt ((m : ℝ) * (Fintype.card G : ℝ)))
    (R : RandGGMAlg (Fin m → ZMod (Fintype.card G)) Q)
    (hAdv : c ≤ mdlAdvantageGroup g hg m R) :
    (Real.sqrt (2 * c) / (2 * Real.exp 1)) * Real.sqrt ((m : ℝ) * (Fintype.card G : ℝ)) ≤
      (Q : ℝ) := by
  have h := thm_ggm_mdl_query_plus_m_lower_bound hp g hg hm hQpos hc0 hc1 R hAdv
  have hhalf : Real.sqrt (2 * c) / Real.exp 1 = 2 * (Real.sqrt (2 * c) / (2 * Real.exp 1)) := by
    field_simp [(Real.exp_pos 1).ne']
  rw [hhalf] at h
  linarith

/-- Remark 3 (`remark: quantum_alg_in_GGM`, `main.tex:557-559`) applied to Theorem 1.2:
the Yun `m`-MDL upper bound holds unchanged for adversaries with arbitrary quantum local
computation over any complex inner-product space `H` that make at most `Q ≥ 1` classical group
operation queries. -/
theorem thm_ggm_mdl_quantum_local_bound {G : Type*} [Group G] [Fintype G]
    (hp : Nat.Prime (Fintype.card G)) {m Q : ℕ} (hm : 1 ≤ m) (hQpos : 1 ≤ Q)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : QuantumLocalGGMAlg H (Fin m → ZMod (Fintype.card G))) (hQ : A.maxGroupOps ≤ Q) :
    @mdlAdvantageQuantumLocal H _ _ (Fintype.card G) m ⟨hp.ne_zero⟩ A ≤
      Real.exp 1 *
        (Real.exp 1 * ((Q + m + 1 : ℝ) ^ 2) / (2 * (m : ℝ) * (Fintype.card G : ℝ))) ^ m := by
  have hnz : NeZero (Fintype.card G) := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := exists_generator_of_prime_card hp
  rw [mdlAdvantageQuantumLocal_eq_rand (Fintype.card G) m A hQ, ← mdlAdvantageGroup_eq_rand g hg]
  exact thm_ggm_mdl_lower_bound hp g hg hm hQpos (A.toRandGGMAlg hQ)

/-! ### Formalization Note: Sharpness of the `m ≪ |G|` Regime in Theorem 1.2 (`main.tex:534`) -/

/-- Build the lookup table of all elements `2, 3, ..., k + 1 : ZMod p` into table slots
`m + 2, ..., m + k + 1` using `k` group operation queries (repeatedly adding slot `1`). -/
private def buildLookupTable (m : ℕ) {α : Type*} (k : ℕ) (cont : GGMAlg α) : GGMAlg α :=
  match k with
  | 0 => cont
  | k' + 1 =>
      let prevSlot := if k' = 0 then 1 else m + 1 + k'
      buildLookupTable m k' (GGMAlg.groupOp false prevSlot 1 (m + 2 + k') cont)

private theorem buildLookupTable_maxGroupOps (m : ℕ) {α : Type*} (k : ℕ) (cont : GGMAlg α) :
    (buildLookupTable m k cont).maxGroupOps = k + cont.maxGroupOps := by
  induction k generalizing cont with
  | zero => simp [buildLookupTable]
  | succ k' ih =>
    simp only [buildLookupTable, ih, GGMAlg.maxGroupOps_groupOp]
    omega

/-- Slot holding `(v : ZMod p)` after `buildLookupTable m (p - 2)` runs on `mdlInit x`:
`0` is in slot `0`, `1` is in slot `1`, and `v ≥ 2` is in slot `m + v`. -/
private def lookupSlot (m v : ℕ) : ℕ :=
  if v = 0 then 0 else if v = 1 then 1 else m + v

private theorem buildLookupTable_run {p m : ℕ} [Fact p.Prime] {α : Type*} (k : ℕ)
    (cont : GGMAlg α) (x : Fin m → ZMod p) :
    ∃ T : GGMTable p,
      (buildLookupTable m k cont).run (mdlInit x) = cont.run T ∧
      T 0 = 0 ∧ T 1 = 1 ∧
      (∀ j : Fin m, T (j.1 + 2) = x j) ∧
      (∀ v : ℕ, 2 ≤ v → v ≤ k + 1 → T (m + v) = (v : ZMod p)) := by
  induction k generalizing cont with
  | zero =>
    refine ⟨mdlInit x, rfl, mdlInit_zero x, mdlInit_one x, mdlInit_succ x, ?_⟩
    intro v hv1 hv2
    omega
  | succ k' ih =>
    unfold buildLookupTable
    obtain ⟨T, hrun, h0, h1, hx, hvals⟩ :=
      ih (GGMAlg.groupOp false (if k' = 0 then 1 else m + 1 + k') 1 (m + 2 + k') cont)
    rw [GGMAlg.run_groupOp] at hrun
    refine ⟨ggmGroupOpStep T false (if k' = 0 then 1 else m + 1 + k') 1 (m + 2 + k'),
      hrun, ?_, ?_, ?_, ?_⟩
    · rw [ggmGroupOpStep_ne _ _ _ _ _ _ (by omega)]; exact h0
    · rw [ggmGroupOpStep_ne _ _ _ _ _ _ (by omega)]; exact h1
    · intro j
      rw [ggmGroupOpStep_ne _ _ _ _ _ _ (by omega)]
      exact hx j
    · intro v hv1 hv2
      by_cases hv : v = k' + 2
      · subst hv
        have heqIdx : m + (k' + 2) = m + 2 + k' := by omega
        rw [heqIdx, ggmGroupOpStep_same]
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
        by_cases hk0 : k' = 0
        · subst hk0
          simp [h1]
          norm_num
        · have hprev : T (m + 1 + k') = ((k' + 1 : ℕ) : ZMod p) := by
            have heq2 : m + 1 + k' = m + (k' + 1) := by omega
            rw [heq2]
            exact hvals (k' + 1) (by omega) (by omega)
          simp only [hk0, ↓reduceIte, hprev]
          push_cast
          ring
      · rw [ggmGroupOpStep_ne _ _ _ _ _ _ (by omega)]
        exact hvals v hv1 (by omega)

/-- Recover a single coordinate `T (idx)` by comparing against `lookupSlot m 0`, ...,
`lookupSlot m (n - 1)` using only free equality queries (zero group operations). -/
private def findCoord (p m idx : ℕ) {α : Type*} :
    ℕ → (ZMod p → GGMAlg α) → GGMAlg α
  | 0, k => k 0
  | n + 1, k =>
      GGMAlg.eqQuery idx (lookupSlot m n) fun b ↦
        if b then k (n : ZMod p) else findCoord p m idx n k

private theorem findCoord_maxGroupOps (p m idx n : ℕ) {α : Type*} (k : ZMod p → GGMAlg α)
    {M : ℕ} (hM : ∀ z, (k z).maxGroupOps ≤ M) :
    (findCoord p m idx n k).maxGroupOps ≤ M := by
  induction n with
  | zero => exact hM 0
  | succ n' ih =>
    simp only [findCoord, GGMAlg.maxGroupOps_eqQuery, Bool.false_eq_true, ↓reduceIte]
    exact max_le ih (hM _)

private theorem findCoord_run {p m idx : ℕ} [Fact p.Prime] {α : Type*} (n : ℕ)
    (k : ZMod p → GGMAlg α) (T : GGMTable p)
    (hTab : ∀ v < n, T (lookupSlot m v) = (v : ZMod p))
    (hVal : (T idx).val < n) :
    (findCoord p m idx n k).run T = (k (T idx)).run T := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [findCoord]
    rw [GGMAlg.run_eqQuery]
    by_cases hEq : T idx = T (lookupSlot m n')
    · simp only [hEq, decide_true, ↓reduceIte]
      rw [hTab n' (Nat.lt_succ_self n')]
    · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : (T idx).val ≠ n' := by
        intro hval
        apply hEq
        rw [hTab n' (Nat.lt_succ_self n'), ← hval, ZMod.natCast_zmod_val]
      exact ih (fun v hv ↦ hTab v (Nat.lt_succ_of_lt hv)) (by omega)

/-- Recover all `m` coordinates `T 2, ..., T (m + 1)` using only free equality queries. -/
private def findAllCoords (p m : ℕ) :
    (r : ℕ) → (Fin r → ZMod p) → (r ≤ m) → GGMAlg (Fin m → ZMod p)
  | r, acc, hr =>
      if hlt : r < m then
        findCoord p m (r + 2) p fun val ↦
          findAllCoords p m (r + 1) (Fin.snoc acc val) hlt
      else
        GGMAlg.done (.classical (fun j ↦ acc ⟨j.1, by omega⟩))
termination_by r _ _ => m - r

private theorem findAllCoords_maxGroupOps (p m r : ℕ) (acc : Fin r → ZMod p) (hr : r ≤ m) :
    (findAllCoords p m r acc hr).maxGroupOps = 0 := by
  unfold findAllCoords
  split_ifs with hlt
  · exact Nat.eq_zero_of_le_zero (findCoord_maxGroupOps p m (r + 2) p _ fun val ↦
      le_of_eq (findAllCoords_maxGroupOps p m (r + 1) (Fin.snoc acc val) hlt))
  · exact GGMAlg.maxGroupOps_done _
termination_by m - r

private theorem findAllCoords_run {p m : ℕ} [Fact p.Prime] (r : ℕ) (acc : Fin r → ZMod p)
    (hr : r ≤ m) (T : GGMTable p) (x : Fin m → ZMod p)
    (hTab : ∀ v < p, T (lookupSlot m v) = (v : ZMod p))
    (hX : ∀ j : Fin m, T (j.1 + 2) = x j)
    (hAcc : ∀ j : Fin r, acc j = x ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
    (findAllCoords p m r acc hr).run T = Sum.inl x := by
  unfold findAllCoords
  split_ifs with hlt
  · rw [findCoord_run p _ T hTab (ZMod.val_lt _)]
    have hval : T (r + 2) = x ⟨r, hlt⟩ := hX ⟨r, hlt⟩
    rw [hval]
    refine findAllCoords_run (r + 1) (Fin.snoc acc (x ⟨r, hlt⟩)) hlt T x hTab hX fun j ↦ ?_
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.snoc_last]
    · intro j'
      simp [Fin.snoc_castSucc, hAcc j']
  · simp only [GGMAlg.run_done, GGMOutput.eval_classical]
    congr 1
    funext j
    exact hAcc ⟨j.1, by omega⟩
termination_by m - r

/-- Explicit deterministic GGM algorithm solving `m`-MDL over `ZMod p` with advantage `1` using
only `p - 2` group operation queries (computing `2, ..., p - 1` once, then identifying all `m`
discrete logarithms via free equality queries). -/
def mdlTableLookupAlg (p m : ℕ) : GGMAlg (Fin m → ZMod p) :=
  buildLookupTable m (p - 2) (findAllCoords p m 0 Fin.elim0 (Nat.zero_le m))

/-- `mdlTableLookupAlg p m` makes exactly `p - 2` group operation queries. -/
theorem mdlTableLookupAlg_maxGroupOps (p m : ℕ) :
    (mdlTableLookupAlg p m).maxGroupOps = p - 2 := by
  unfold mdlTableLookupAlg
  rw [buildLookupTable_maxGroupOps, findAllCoords_maxGroupOps, add_zero]

/-- `mdlTableLookupAlg p m` achieves `m`-MDL advantage `1` for every prime `p` and every `m`. -/
theorem mdlTableLookupAlg_advantage {p m : ℕ} [Fact p.Prime] :
    mdlAdvantage p m (mdlTableLookupAlg p m) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hrunAll : ∀ x : Fin m → ZMod p, (mdlTableLookupAlg p m).run (mdlInit x) = Sum.inl x := by
    intro x
    unfold mdlTableLookupAlg
    obtain ⟨T, hrun, h0, h1, hX, hvals⟩ :=
      buildLookupTable_run (p := p) (m :=
        m) (p - 2) (findAllCoords p m 0 Fin.elim0 (Nat.zero_le m)) x
    rw [hrun]
    refine findAllCoords_run 0 Fin.elim0 (Nat.zero_le m) T x ?_ hX (fun j ↦ Fin.elim0 j)
    intro v hv
    unfold lookupSlot
    by_cases hv0 : v = 0
    · subst hv0; simp [h0]
    · by_cases hv1 : v = 1
      · subst hv1; simp [h1]
      · simp only [hv0, hv1, ↓reduceIte]
        exact hvals v (by omega) (by omega)
  exact mdlAdvantage_eq_one_of_forall p m (mdlTableLookupAlg p m) hrunAll

/-- Formalization-note sharpness counterexample (`main.tex:528-535`, Theorem 1.2 second sentence):
without restricting `m` relative to `|G|` (e.g. `m = o(|G|)`), there is no universal constant
`C > 0` such that every constant-advantage `m`-MDL GGM algorithm makes at least `C * √(m * |G|)`
group operation queries — for any prime `p` and any `C > 0`, there exist `m ≥ 1` and a
deterministic GGM algorithm making `Q = max (p - 2) 1` queries with `m`-MDL advantage `1` yet
`Q < C * √(m * p)`. -/
theorem mdl_large_m_query_counterexample {p : ℕ} [Fact p.Prime] {C : ℝ} (hC : 0 < C) :
    ∃ (m Q : ℕ) (A : GGMAlg (Fin m → ZMod p)),
      1 ≤ m ∧ 1 ≤ Q ∧ A.maxGroupOps ≤ Q ∧
      mdlAdvantage p m A = 1 ∧
      (Q : ℝ) < C * Real.sqrt ((m : ℝ) * (p : ℝ)) := by
  let Q : ℕ := max (p - 2) 1
  have hQ1 : 1 ≤ Q := le_max_right _ _
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let m : ℕ := Nat.floor ((Q : ℝ) ^ 2 / (C ^ 2 * (p : ℝ))) + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨m, Q, mdlTableLookupAlg p m, hm1, hQ1, ?_, mdlTableLookupAlg_advantage, ?_⟩
  · rw [mdlTableLookupAlg_maxGroupOps]
    exact le_max_left _ _
  · have hlt : (Q : ℝ) ^ 2 / (C ^ 2 * (p : ℝ)) < (m : ℝ) := by
      simpa [m] using Nat.lt_floor_add_one ((Q : ℝ) ^ 2 / (C ^ 2 * (p : ℝ)))
    have hmul : (Q : ℝ) ^ 2 < C ^ 2 * ((m : ℝ) * (p : ℝ)) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < C ^ 2 * (p : ℝ))).mp hlt
      linarith
    have hsqrt : Real.sqrt ((Q : ℝ) ^ 2) < Real.sqrt (C ^ 2 * ((m : ℝ) * (p : ℝ))) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hmul
    rw [Real.sqrt_sq (Nat.cast_nonneg Q), Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC.le] at hsqrt
    exact hsqrt

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain witness for Theorem 1.1 on the prime-order cyclic group
`Multiplicative (ZMod 5)` (`|G| = 5`, `Q = 1`), exhibiting a generator `g` and concrete algorithms
with strictly positive advantage verifying the theorem's hypotheses are jointly inhabited. -/
theorem witness_thm_ggm_dl_cdh_ddh_zmod5 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nat.Prime (Fintype.card G))
      (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
      (Rdl : RandGGMAlg (ZMod (Fintype.card G)) 1)
      (Rcdh : RandGGMAlg Unit 1)
      (Rddh : RandGGMAlg Bool 1),
      Fintype.card G = 5 ∧
      0 < dlAdvantageGroup g hg Rdl ∧
      0 < cdhAdvantageGroup g hg Rcdh ∧
      dlAdvantageGroup g hg Rdl ≤ 30 * (1 : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
      cdhAdvantageGroup g hg Rcdh ≤ 30 * (1 : ℝ) ^ 2 / (Fintype.card G : ℝ) ∧
      ddhAdvantageGroup g hg Rddh ≤ 30 * (1 : ℝ) ^ 2 / (Fintype.card G : ℝ) := by
  have hp5 : Nat.Prime (Fintype.card (Multiplicative (ZMod 5))) := by
    have hcard : Fintype.card (Multiplicative (ZMod 5)) = 5 := by simp [ZMod.card]
    rw [hcard]
    decide
  obtain ⟨g, hg⟩ := exists_generator_of_prime_card (G := Multiplicative (ZMod 5)) hp5
  let Adl : GGMAlg (ZMod (Fintype.card (Multiplicative (ZMod 5)))) :=
    GGMAlg.groupOp false 1 1 3
      (GGMAlg.eqQuery 2 0 fun b0 ↦
        if b0 then GGMAlg.done (.classical 0)
        else GGMAlg.eqQuery 2 1 fun b1 ↦
          if b1 then GGMAlg.done (.classical 1)
          else GGMAlg.done (.classical 2))
  let Acdh : GGMAlg Unit := GGMAlg.groupOp false 2 3 4 (GGMAlg.done (.group 1))
  let Addh : GGMAlg Bool := GGMAlg.groupOp false 1 2 5 (GGMAlg.done (.classical true))
  have hQdl : Adl.maxGroupOps ≤ 1 := by simp [Adl]
  have hQcdh : Acdh.maxGroupOps ≤ 1 := by simp [Acdh]
  have hQddh : Addh.maxGroupOps ≤ 1 := by simp [Addh]
  let Rdl := Adl.toRand hQdl
  let Rcdh := Acdh.toRand hQcdh
  let Rddh := Addh.toRand hQddh
  have hbounds := thm_ggm_dl_cdh_ddh_lower_bound (G := Multiplicative (ZMod 5)) hp5 g hg le_rfl
    Rdl Rcdh Rddh
  have hcard : Fintype.card (Multiplicative (ZMod 5)) = 5 := by simp [ZMod.card]
  refine ⟨Multiplicative (ZMod 5), inferInstance, inferInstance, hp5, g, hg, Rdl, Rcdh, Rddh,
    hcard, ?_, ?_, by simpa using hbounds.1, by simpa using hbounds.2.1,
    by simpa using hbounds.2.2⟩
  · have hnz : NeZero (Fintype.card (Multiplicative (ZMod 5))) := ⟨hp5.ne_zero⟩
    rw [dlAdvantageGroup_eq_rand]
    have hdl0 : Adl.run (dlInit (0 : ZMod (Fintype.card (Multiplicative (ZMod 5))))) =
        Sum.inl 0 := by
      dsimp only [Adl]
      rw [GGMAlg.run_groupOp, GGMAlg.run_eqQuery]
      have h20 : ggmGroupOpStep (dlInit (0 : ZMod (Fintype.card (Multiplicative (ZMod 5)))))
          false 1 1 3 2 =
          ggmGroupOpStep (dlInit (0 : ZMod (Fintype.card (Multiplicative (ZMod 5)))))
          false 1 1 3 0 := by
        rw [ggmGroupOpStep_ne _ _ _ _ _ _ (by omega), ggmGroupOpStep_ne _ _ _ _ _ _ (by omega),
          dlInit_two, dlInit_of_ne 0 (by omega) (by omega)]
      simp [h20]
    rw [dlAdvantageRand_eq_sum_div]
    refine div_pos ?_ (Nat.cast_pos.mpr hp5.pos)
    refine Finset.sum_pos' (fun x _ ↦ Rdl.outputProb_nonneg _ _) ⟨0, Finset.mem_univ _, ?_⟩
    dsimp only [Rdl]
    rw [GGMAlg.toRand_outputProb Adl hQdl]
    simp [hdl0]
  · have hnz : NeZero (Fintype.card (Multiplicative (ZMod 5))) := ⟨hp5.ne_zero⟩
    rw [cdhAdvantageGroup_eq_rand]
    have hcdh11 : Acdh.run (cdhInit (1 : ZMod (Fintype.card (Multiplicative (ZMod 5)))) 1) =
        Sum.inr (1 * 1) := by
      dsimp only [Acdh]
      rw [GGMAlg.run_groupOp, GGMAlg.run_done, GGMOutput.eval_group,
        ggmGroupOpStep_ne _ _ _ _ _ _ (by omega), cdhInit_one, mul_one]
    rw [cdhAdvantageRand_eq_sum_div]
    refine div_pos ?_ (pow_pos (Nat.cast_pos.mpr hp5.pos) 2)
    refine Finset.sum_pos' (fun p _ ↦ Rcdh.outputProb_nonneg _ _)
      ⟨(1, 1), Finset.mem_univ _, ?_⟩
    dsimp only [Rcdh]
    rw [GGMAlg.toRand_outputProb Acdh hQcdh]
    simp [hcdh11]

/-- Non-degenerate intended-domain witness for Remark 3 (`QuantumLocalGGMAlg`) over
`EuclideanSpace ℂ (Fin 2)` using a genuine superposition measurement (`1/√2 |0⟩` and `1/√2 |1⟩`). -/
theorem witness_quantumLocal_superposition :
    ∃ A : QuantumLocalGGMAlg (EuclideanSpace ℂ (Fin 2)) (ZMod 5),
      A.maxGroupOps = 1 ∧ 0 < dlAdvantageQuantumLocal 5 A := by
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Cslib.Quantum.ket i
  have hvNorm : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hsq : ∀ i : Fin 2, ‖v i‖ ^ 2 = (1 / 2 : ℝ) := by
      intro i
      dsimp only [v]
      rw [norm_smul, Cslib.Quantum.norm_ket, mul_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt h2.le, one_div]
    simp [hsq]
  let A : QuantumLocalGGMAlg (EuclideanSpace ℂ (Fin 2)) (ZMod 5) :=
    .groupOp (fun _ ↦ false) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 3) v hvNorm
      (fun i ↦ .halt (fun _ ↦ .classical (i.1 : ZMod 5)) v hvNorm)
  refine ⟨A, ?_, ?_⟩
  · simp [A]
  · rw [dlAdvantageQuantumLocal_eq_sum_div]
    refine div_pos ?_ (by norm_num)
    refine Finset.sum_pos' (fun x _ ↦ A.outputProb_nonneg _ _) ⟨0, Finset.mem_univ _, ?_⟩
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hsq : ∀ i : Fin 2, ‖v i‖ ^ 2 = (1 / 2 : ℝ) := by
      intro i
      dsimp only [v]
      rw [norm_smul, Cslib.Quantum.norm_ket, mul_one, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt h2.le, one_div]
    dsimp only [A]
    rw [QuantumLocalGGMAlg.outputProb_groupOp]
    simp_rw [QuantumLocalGGMAlg.outputProb_halt]
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    simp [Fin.sum_univ_two, hsq, h10]

/-- Non-degenerate intended-domain witness for Theorem 1.2 on `Multiplicative (ZMod 5)` with
`m = 2` and `Q = 3`, exhibiting a generator `g` and `mdlTableLookupAlg 5 2` achieving advantage
`1`. -/
theorem witness_thm_ggm_mdl_zmod5 :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Nat.Prime (Fintype.card G))
      (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
      (R : RandGGMAlg (Fin 2 → ZMod (Fintype.card G)) 3),
      Fintype.card G = 5 ∧
      mdlAdvantageGroup g hg 2 R = 1 ∧
      mdlAdvantageGroup g hg 2 R ≤
        Real.exp 1 *
          (Real.exp 1 * ((3 + 2 + 1 : ℝ) ^ 2) / (2 * (2 : ℝ) * (Fintype.card G : ℝ))) ^ 2 := by
  have hcard : Fintype.card (Multiplicative (ZMod 5)) = 5 := by simp [ZMod.card]
  have hp5 : Nat.Prime (Fintype.card (Multiplicative (ZMod 5))) := by rw [hcard]; decide
  have hfact : Fact (Fintype.card (Multiplicative (ZMod 5))).Prime := ⟨hp5⟩
  have hnz : NeZero (Fintype.card (Multiplicative (ZMod 5))) := ⟨hp5.ne_zero⟩
  obtain ⟨g, hg⟩ := exists_generator_of_prime_card (G := Multiplicative (ZMod 5)) hp5
  let A := mdlTableLookupAlg (Fintype.card (Multiplicative (ZMod 5))) 2
  have hQ : A.maxGroupOps ≤ 3 := by
    dsimp only [A]
    rw [mdlTableLookupAlg_maxGroupOps, hcard]
  let R := A.toRand hQ
  refine ⟨Multiplicative (ZMod 5), inferInstance, inferInstance, hp5, g, hg, R, hcard, ?_,
    thm_ggm_mdl_lower_bound (G := Multiplicative (ZMod 5)) hp5 g hg (by decide) (by decide) R⟩
  rw [mdlAdvantageGroup_eq_rand]
  dsimp only [R]
  rw [mdlAdvantageRand_toRand]
  exact mdlTableLookupAlg_advantage

private def witnessParallelQInit : ParallelQueryState 2 4 :=
  fun k ↦ if k.1 = 0 then (false, 2, 0) else (false, 3, 1)

private def witnessParallelAlg : ParallelQGGMAlg (Fin 2) 2 4 (ZMod 5) :=
  { initWork := 0
    initQuery := witnessParallelQInit
    steps := [.groupOpQuery, .eqQuery]
    readout := fun p ↦ if (p.2 0).1 then .classical 1 else .classical 0 }

private theorem witnessParallelQInit_admissible : ParallelQueryAdmissible witnessParallelQInit := by
  rw [parallelQueryAdmissible_iff]
  intro k
  fin_cases k
  · refine ⟨fun k' hk' ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k'
      · exact absurd rfl hk'
      · simp [witnessParallelQInit]
    · fin_cases k' <;> simp [witnessParallelQInit]
  · refine ⟨fun k' hk' ↦ ?_, fun k' ↦ ?_⟩
    · fin_cases k'
      · simp [witnessParallelQInit]
      · exact absurd rfl hk'
    · fin_cases k' <;> simp [witnessParallelQInit]

private theorem witnessParallelAlg_prob_one :
    witnessParallelAlg.outputProb (qggmInitTable ![1, (1 : ZMod 5)]) (Sum.inl 1) = 1 := by
  let x₁ : QGGMTableState 4 5 := qggmInitTable ![1, (1 : ZMod 5)]
  let x₁' : QGGMTableState 4 5 := parallelGroupOpTableStep witnessParallelQInit x₁
  let q₁' : ParallelQueryState 2 4 := fun k ↦
    (xor (witnessParallelQInit k).1
        (decide (x₁' (witnessParallelQInit k).2.1 = x₁' (witnessParallelQInit k).2.2)),
      (witnessParallelQInit k).2.1, (witnessParallelQInit k).2.2)
  have hStep : witnessParallelAlg.finalState x₁ = Cslib.Quantum.ket ((0, q₁'), x₁') := by
    rw [ParallelQGGMAlg.finalState_eq_foldl]
    dsimp only [witnessParallelAlg]
    simp only [List.foldl_cons, List.foldl_nil, ParallelQGGMStep.toUnitary_groupOpQuery,
      ParallelQGGMStep.toUnitary_eqQuery]
    rw [parallelGroupOpUnitary_ket, parallelEqUnitary_ket]
  have hx₁'_eq : x₁' =
      qggmGroupOpTableStep (false, (3 : Fin 4), (1 : Fin 4))
        (qggmGroupOpTableStep (false, (2 : Fin 4), (0 : Fin 4)) x₁) := by
    dsimp only [x₁']
    rw [parallelGroupOpTableStep_of_admissible witnessParallelQInit_admissible]
    have hfr : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by
      simp [List.finRange_succ]
    rw [hfr, foldGroupOps_cons, foldGroupOps_cons, foldGroupOps_nil]
    rfl
  have hx₁0 : x₁ (0 : Fin 4) = 1 := by
    dsimp only [x₁]; rw [qggmInitTable_apply]; simp
  have hx₁2 : x₁ (2 : Fin 4) = 0 := by
    dsimp only [x₁]; rw [qggmInitTable_apply]; simp
  have h2 : x₁' (2 : Fin 4) = 1 := by
    have h23 : (2 : Fin 4) ≠ 3 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    rw [hx₁'_eq, qggmGroupOpTableStep_apply_ne false h23,
      qggmGroupOpTableStep_apply_same false h20, hx₁2, hx₁0]
    simp
  have h0 : x₁' (0 : Fin 4) = 1 := by
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    rw [hx₁'_eq, qggmGroupOpTableStep_apply_ne false h03,
      qggmGroupOpTableStep_apply_ne false h02, hx₁0]
  have hq0 : (q₁' 0).1 = true := by
    simp only [q₁', witnessParallelQInit, Fin.val_zero, ↓reduceIte, h2, h0, decide_true,
      Bool.xor_true, Bool.not_false]
  rw [witnessParallelAlg.outputProb_of_finalState_eq_ket x₁ ((0, q₁'), x₁') hStep]
  simp [witnessParallelAlg, hq0]

/-- Non-degenerate intended-domain witness for `ParallelQGGMAlg` with query width `K = 2`,
table size `s = 4`, working register `W = Fin 2`, over `ZMod 5`, executing a parallel group
operation query and a parallel equality query. -/
theorem witness_parallelQGGM_nontrivial :
    ∃ A : ParallelQGGMAlg (Fin 2) 2 4 (ZMod 5),
      A.groupOpDepth = 1 ∧ 0 < qggmDLAdvantage (N := 5) A := by
  refine ⟨witnessParallelAlg, ?_, ?_⟩
  · rw [ParallelQGGMAlg.groupOpDepth_eq_countP]
    rfl
  · rw [qggmDLAdvantage_eq_sum_div]
    refine div_pos ?_ (by norm_num)
    refine Finset.sum_pos' (fun x _ ↦ witnessParallelAlg.outputProb_nonneg _ _)
      ⟨1, Finset.mem_univ _, ?_⟩
    rw [witnessParallelAlg_prob_one]
    norm_num

end Papers.arxiv_2307_03065
end
