module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sapunov, "Directional movement of a
   collective of compassless automata on square lattice of width 2", arXiv:2309.00292,
   https://arxiv.org/abs/2309.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00292.AlgorithmOne
public import Papers.arxiv_2309_00292.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes: Counterexamples for Literal Readings of `main.tex:143`

Provides compiling standard-Lean-axioms counterexamples documenting the two formalization notes
in `Papers/arxiv_2309_00292/README.md` regarding the literal definition of directed movement at
`main.tex:143` of `arXiv:2309.00292`:

1. **Missing nonzero / fixed-direction requirement**:
   - `stationary_single_satisfies_literal_pos`: a stationary single automaton (type `(1, 0)`)
     satisfies the literal `main.tex:143` equation even with positive step durations `t' = t'' = 1`
     on every execution.
   - `oscillating_one_two_satisfies_literal_nonzero`: even if nonzero displacements
     `v_𝒜(t + t') - v_𝒜(t) ≠ (0, 0)` are required without fixing a common direction, a bounded
     valid execution of a type `(1, 2)` collective staying inside `{(0, 0), (1, 0)}` satisfies
     the literal condition with `c₁ = 1`, `c₂ = 5`.
2. **Arbitrary intermediate moments `t` vs. cycle checkpoints**:
   - `alg1_mixed_not_literal_pos`: on the valid execution `alg1MixedExec` of Algorithm 1
     (`main.tex:300-327`) taking the `else`-branch in iteration `0` and the `if`-branch in all
     subsequent iterations, the literal `∀ t` equation with `0 < t', 0 < t''` fails at `t = 9`
     for every `c₂ : ℕ`, because the second centroid coordinate is `2 / 5` at `t = 9` and belongs
     to `{1 / 5, 3 / 5}` for all `t > 9`.
-/

public section

namespace Papers.arxiv_2309_00292

private lemma finite_unit_notes : Finite Unit :=
  Finite.intro ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩

/-! ### Counterexample 1a: Stationary Single Automaton Satisfies `IsDirectedExecLiteralPos` -/

/-- A single-automaton collective (type `(1, 0)`) that always outputs `.stay`. -/
def stationarySingleCollective : Collective.{0} 0 where
  active :=
    { State := Unit
      finiteState := finite_unit_notes
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ _ ↦ .stay }
  pebble := fun k ↦ Fin.elim0 k
  pebble_subsingleton := fun k ↦ Fin.elim0 k
  pebble_move_cond := fun k ↦ Fin.elim0 k

/-- Every execution of `stationarySingleCollective` from `(0, 0)` remains constant and satisfies
the literal `main.tex:143` equation with `c₁ = 0`, `c₂ = 1`, `t' = t'' = 1`. -/
theorem stationary_single_satisfies_literal_pos
    (e : Execution stationarySingleCollective (fun _ ↦ (0, 0))) :
    IsDirectedExecLiteralPos e := by
  have hconst : ∀ t : ℕ, e.pos t = fun _ ↦ (0, 0) := by
    intro t
    induction t with
    | zero => exact e.pos_zero
    | succ t ih =>
      have hstep := e.step_valid t
      have hstay : e.pos (t + 1) 0 = e.pos t 0 := hstep.1
      funext i
      have hi : i = 0 := Fin.eq_zero i
      rw [hi, hstay, ih]
  refine ⟨0, 1, fun t ↦ ?_, fun t ↦ ⟨1, 1, by omega, by omega, by omega, by omega, ?_⟩⟩
  · rw [hconst t, diameter_le_iff]
    intro _ _
    simp [yInt_mk_zero]
  · rw [hconst (t + 1), hconst t, hconst (t + 1 + 1)]

/-! ### Counterexample 1b: Bounded Type `(1, 2)` Execution and `IsDirectedExecLiteralNonzero` -/

private abbrev oscInpAll : Input 2 := ⟨{0, 1, 2}, {∅}⟩
private abbrev oscInp01 : Input 2 := ⟨{0, 1}, {{2}, ∅}⟩
private abbrev oscInp02 : Input 2 := ⟨{0, 2}, {{1}, ∅}⟩

private def oscActiveOut (x : Input 2) : Output 2 :=
  if x = oscInpAll then .move ∅
  else if x = oscInp01 then .move {2}
  else if x = oscInp02 then .move {1}
  else .stay

private def oscPebbleOut (k : Fin 2) (x : Input 2) : Output 2 :=
  match k with
  | ⟨0, _⟩ => if x = oscInpAll then .move ∅ else .stay
  | ⟨1, _⟩ => if x = oscInp02 then .move {1} else .stay

/-- A type `(1, 2)` collective that shuttles `A₁`, `P₁`, `P₂` across an edge. -/
def oscTwoCollective : Collective.{0} 2 where
  active :=
    { State := Unit
      finiteState := finite_unit_notes
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ x ↦ oscActiveOut x }
  pebble := fun k ↦
    { State := Unit
      finiteState := finite_unit_notes
      init := ()
      transition := fun _ _ ↦ ()
      output := fun _ x ↦ oscPebbleOut k x }
  pebble_subsingleton := fun _ ↦ inferInstance
  pebble_move_cond := by
    intro k x
    fin_cases k
    · change oscPebbleOut 0 x = .stay ∨
        ((0 : Fin 3) ∈ x.here ∧ ∃ _ : Unit, oscActiveOut x = oscPebbleOut 0 x)
      dsimp only [oscPebbleOut]
      split_ifs with h
      · subst h; exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl
    · change oscPebbleOut 1 x = .stay ∨
        ((0 : Fin 3) ∈ x.here ∧ ∃ _ : Unit, oscActiveOut x = oscPebbleOut 1 x)
      dsimp only [oscPebbleOut]
      split_ifs with h
      · subst h; exact Or.inr ⟨by decide, (), by decide⟩
      · exact Or.inl rfl

private def mkCfg2 (v0 v1 v2 : Lattice2) : Config 2
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2

private abbrev osc0 : Config 2 := mkCfg2 (0, 0) (0, 0) (0, 0)
private abbrev osc1 : Config 2 := mkCfg2 (1, 0) (1, 0) (0, 0)
private abbrev osc2 : Config 2 := mkCfg2 (0, 0) (1, 0) (0, 0)
private abbrev osc3 : Config 2 := mkCfg2 (1, 0) (1, 0) (1, 0)
private abbrev osc4 : Config 2 := mkCfg2 (0, 0) (0, 0) (1, 0)
private abbrev osc5 : Config 2 := mkCfg2 (1, 0) (0, 0) (1, 0)

private lemma osc_validStep_of_check (p1 p2 : Config 2) (s : Finset (Fin 3))
    (hy : oscActiveOut (observe p1 (p1 0)) = .move s)
    (hw : p2 0 ∈ neighbors (p1 0))
    (hocc : occupants p1 (p2 0) = s)
    (hp : ∀ k : Fin 2,
      (p1 k.succ = p1 0 ∧
        oscPebbleOut k (observe p1 (p1 k.succ)) = oscActiveOut (observe p1 (p1 0)) ∧
        oscActiveOut (observe p1 (p1 0)) ≠ .stay → p2 k.succ = p2 0) ∧
      (¬ (p1 k.succ = p1 0 ∧
        oscPebbleOut k (observe p1 (p1 k.succ)) = oscActiveOut (observe p1 (p1 0)) ∧
        oscActiveOut (observe p1 (p1 0)) ≠ .stay) → p2 k.succ = p1 k.succ)) :
    ValidStep oscTwoCollective p1 oscTwoCollective.active.init p2 := by
  have hy' : activeOutput oscTwoCollective p1 oscTwoCollective.active.init = .move s := hy
  refine ⟨?_, fun k ↦ hp k⟩
  rw [hy']
  exact validMove_of_strictValidMove ⟨hw, hocc⟩

private lemma osc_steps :
    ValidStep oscTwoCollective osc0 oscTwoCollective.active.init osc1 ∧
    ValidStep oscTwoCollective osc1 oscTwoCollective.active.init osc2 ∧
    ValidStep oscTwoCollective osc2 oscTwoCollective.active.init osc3 ∧
    ValidStep oscTwoCollective osc3 oscTwoCollective.active.init osc4 ∧
    ValidStep oscTwoCollective osc4 oscTwoCollective.active.init osc5 ∧
    ValidStep oscTwoCollective osc5 oscTwoCollective.active.init osc0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact osc_validStep_of_check osc0 osc1 ∅ (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)
  · exact osc_validStep_of_check osc1 osc2 {2} (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)
  · exact osc_validStep_of_check osc2 osc3 {1} (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)
  · exact osc_validStep_of_check osc3 osc4 ∅ (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)
  · exact osc_validStep_of_check osc4 osc5 {2} (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)
  · exact osc_validStep_of_check osc5 osc0 {1} (by decide) (by decide) (by decide)
      (fun k ↦ by fin_cases k <;> exact ⟨by decide, by decide⟩)

/-- Period-`6` configuration schedule oscillating strictly within `{(0, 0), (1, 0)}`. -/
def oscTwoPos (t : ℕ) : Config 2 :=
  match t % 6 with
  | 0 => osc0
  | 1 => osc1
  | 2 => osc2
  | 3 => osc3
  | 4 => osc4
  | _ => osc5

/-- Valid bounded execution of `oscTwoCollective` staying inside `{(0, 0), (1, 0)}` forever. -/
def oscTwoExec : Execution oscTwoCollective (fun _ ↦ (0, 0)) where
  pos := oscTwoPos
  state := fun _ ↦ oscTwoCollective.active.init
  pos_zero := by
    funext i
    fin_cases i <;> rfl
  state_zero := rfl
  state_succ := fun _ ↦ rfl
  step_valid t := by
    have hrm : t % 6 < 6 := Nat.mod_lt t (by omega)
    dsimp only [oscTwoPos]
    have hmod : ∀ r < 6, t % 6 = r → (t + 1) % 6 = (r + 1) % 6 := fun r _ hr ↦ by omega
    have hs := osc_steps
    generalize hr : t % 6 = r at hrm
    rw [hmod r hrm hr]
    interval_cases r
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
    · exact hs.2.2.2.1
    · exact hs.2.2.2.2.1
    · exact hs.2.2.2.2.2

private lemma sum_fin_two_succ {α : Type*} [AddCommMonoid α] (f : Fin (2 + 1) → α) :
    ∑ i : Fin (2 + 1), f i = f 0 + f 1 + f 2 := by
  simpa only [add_assoc] using Fin.sum_univ_three f

/-- The execution `oscTwoExec` stays within `{(0, 0), (1, 0)}` (hence is bounded and not
directed), yet satisfies the literal `main.tex:143` condition even with `0 < t' ≤ 5`, `0 < t'' ≤ 5`,
and nonzero displacement `v_𝒜(t + t') - v_𝒜(t) ≠ (0, 0)`. -/
theorem oscillating_one_two_satisfies_literal_nonzero :
    IsBoundedExec oscTwoExec ∧ ¬ IsDirectedExec oscTwoExec ∧
      IsDirectedExecLiteralNonzero oscTwoExec := by
  have hb : IsBoundedExec oscTwoExec := by
    refine ⟨1, fun t i ↦ ?_⟩
    change (oscTwoPos t i).1.natAbs ≤ 1
    dsimp only [oscTwoPos]
    have hrm : t % 6 < 6 := Nat.mod_lt t (by omega)
    generalize t % 6 = r at hrm
    interval_cases r <;> fin_cases i <;> decide
  refine ⟨hb, not_isDirectedExec_of_isBoundedExec hb, 1, 5, ?_, ?_⟩
  · intro t
    change diameter (oscTwoPos t) ≤ 1
    dsimp only [oscTwoPos]
    have hrm : t % 6 < 6 := Nat.mod_lt t (by omega)
    generalize t % 6 = r at hrm
    interval_cases r <;> decide
  · intro t
    obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ :
        coord osc0 = (0, 0) ∧ coord osc1 = (2 / 3, 0) ∧ coord osc2 = (1 / 3, 0) ∧
        coord osc3 = (1, 0) ∧ coord osc4 = (1 / 3, 0) ∧ coord osc5 = (2 / 3, 0) := by
      simp only [coord_eq_pair, sum_fin_two_succ, osc0, osc1, osc2, osc3, osc4, osc5, mkCfg2,
        yInt_mk_zero]
      norm_num
    have hrm : t % 6 < 6 := Nat.mod_lt t (by omega)
    have hmod_add : ∀ a : ℕ, (t + a) % 6 = (t % 6 + a) % 6 := fun a ↦ by omega
    change ∃ t' t'' : ℕ, 0 < t' ∧ t' ≤ 5 ∧ 0 < t'' ∧ t'' ≤ 5 ∧
      coord (oscTwoPos (t + t')) - coord (oscTwoPos t) ≠ (0, 0) ∧
      coord (oscTwoPos (t + t')) - coord (oscTwoPos t) =
        coord (oscTwoPos (t + t' + t'')) - coord (oscTwoPos (t + t'))
    generalize hr : t % 6 = r at hrm
    have hpos_mod : ∀ a : ℕ, oscTwoPos (t + a) =
        match (r + a) % 6 with
        | 0 => osc0
        | 1 => osc1
        | 2 => osc2
        | 3 => osc3
        | 4 => osc4
        | _ => osc5 := by
      intro a
      dsimp only [oscTwoPos]
      rw [hmod_add a, hr]
    have hpos_t : oscTwoPos t = oscTwoPos (t + 0) := rfl
    interval_cases r
    · refine ⟨2, 3, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 2]; simp only [hc0, hc2]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 2, hpos_mod 5]
        simp only [hc0, hc2, hc5]; norm_num
    · refine ⟨1, 4, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 1]; simp only [hc1, hc2]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 1, hpos_mod 5]
        simp only [hc0, hc1, hc2]; norm_num
    · refine ⟨3, 4, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 3]; simp only [hc2, hc5]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 3, hpos_mod 7]
        simp only [hc2, hc3, hc5]; norm_num
    · refine ⟨2, 5, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 2]; simp only [hc3, hc5]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 2, hpos_mod 7]
        simp only [hc3, hc4, hc5]; norm_num
    · refine ⟨1, 4, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 1]; simp only [hc4, hc5]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 1, hpos_mod 5]
        simp only [hc3, hc4, hc5]; norm_num
    · refine ⟨5, 2, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hpos_t, hpos_mod 0, hpos_mod 5]; simp only [hc4, hc5]; norm_num
      · rw [Nat.add_assoc, hpos_t, hpos_mod 0, hpos_mod 5, hpos_mod 7]
        simp only [hc0, hc4, hc5]; norm_num

/-! ### Counterexample 2: Algorithm 1 Fails the Literal `∀ t` Equation at `t = 9` -/

/-- On the valid execution `alg1MixedExec` of Algorithm 1 (taking the `else`-branch in iteration
`0` and the `if`-branch thereafter), the literal `main.tex:143` equation with positive step
durations `0 < t', t''` fails at `t = 9` for every bound `c₂ : ℕ`. -/
theorem alg1_mixed_not_literal_pos : ¬ IsDirectedExecLiteralPos alg1MixedExec := by
  rintro ⟨_, _, _, hall⟩
  rcases hall 9 with ⟨t', t'', ht'pos, _, ht''pos, _, heq⟩
  have hsnd :
      (coord (alg1MixedExec.pos (9 + t'))).2 - (coord (alg1MixedExec.pos 9)).2 =
      (coord (alg1MixedExec.pos (9 + t' + t''))).2 - (coord (alg1MixedExec.pos (9 + t'))).2 :=
    congrArg Prod.snd heq
  have h9 := coord_snd_alg1MixedExec_nine
  have h1 := coord_snd_alg1MixedExec_gt_nine (t := 9 + t') (by omega)
  have h2 := coord_snd_alg1MixedExec_gt_nine (t := 9 + t' + t'') (by omega)
  rw [h9] at hsnd
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hsnd <;> norm_num at hsnd

end Papers.arxiv_2309_00292
