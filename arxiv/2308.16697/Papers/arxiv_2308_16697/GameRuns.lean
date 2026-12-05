module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.GameArena

/-!
# Evaluation Game Runs, Winning Conditions, Exclusivity, and Game Semantics

Formalization of finite and infinite evaluation-game runs, outermost infinitely-often regenerated
fixed points, winning conditions, positional strategies, mutual exclusivity of winning strategies,
and the game-exact bi-relational denotation `gameTruthSet` supporting Section 3 of Leonardo
Pacheco's "Game semantics for the constructive $\mu$-calculus" (`arXiv:2308.16697v1`).

## Main declarations

- `Run`, `FollowsStrategy`, `RegeneratedAt`, `InfOftenRegen`, `IsOutermostInfOftenRegen`: finite
  and infinite runs, strategy conformance, and outermost infinitely-often regenerated fixed points.
- `run_formula_mem_subformulas`, `existsUnique_outermost_infOftenRegen`,
  `outermost_infOftenRegen_tail`: existence, uniqueness, and tail invariance of outermost
  infinitely-often regenerated fixed points.
- `PlayerWinsRun`, `p1WinsRun_iff_not_p2WinsRun`, `IsStrategyValid`, `IsWinningStrategy`,
  `P1HasWinningStrategy`, `P2HasWinningStrategy`, `EvalGame.IsWinningStrategy`,
  `EvalGame.P1HasWinningStrategy`, `EvalGame.P2HasWinningStrategy`,
  `not_both_winning_strategies`: winning conditions, positional strategies, and mutual
  exclusivity.
- `gameTruthSet`, `fallible_subset_gameTruthSet`, `gameTruthSet_congr`,
  `gameTruthSet_op_monotone`, `gameTruthSet_eq_truthSet_of_fallible_eq_empty`,
  `gameTruthSet_eq_truthSetMdP_of_fallible_eq_empty`: exact denotational characterization of the
  evaluation game on all $\mathsf{CK}$-models and agreement with `Formula.truthSet` and
  `Formula.truthSetMdP` whenever $W^\bot = \emptyset$.

## Source correspondence

- `mu-game-semantics.tex`:
  - Runs, winning conditions, and positional strategies (L503–509, L527–540): `Run`,
    `FollowsStrategy`, `RegeneratedAt`, `InfOftenRegen`, `IsOutermostInfOftenRegen`,
    `PlayerWinsRun`, `IsStrategyValid`, `IsWinningStrategy`, `P1HasWinningStrategy`,
    `P2HasWinningStrategy`, `not_both_winning_strategies`.
  - Tail invariance of winning condition (L556–557): `outermost_infOftenRegen_tail`.
  - Exact semantics matching Table 1 for Theorem 8 (`\label{thm::corectness-game-semantics}`,
    L584–754): `gameTruthSet`, `gameTruthSet_eq_truthSet_of_fallible_eq_empty`,
    `gameTruthSet_eq_truthSetMdP_of_fallible_eq_empty`.

## Formalization Notes

- On fallible worlds ($W^\bot \neq \emptyset$), Table 1 makes every position at $v \in W^\bot$
  terminal and owned by `refuter`, so `gameTruthSet` treats $v \in W^\bot$ as winning for
  `verifier` (`fallible_subset_gameTruthSet`), whereas `Formula.truthSetMdP` skips $w_1 \in W^\bot$
  in the negation clause; `gameTruthSet` coincides with both `Formula.truthSet` and
  `Formula.truthSetMdP` whenever $W^\bot = \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Runs, Outermost Regeneration, Winning Conditions, and Exclusivity -/

/-- A valid finite or infinite run of the evaluation game starting at `start`. -/
inductive Run {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (start : Position P V M.W) :
    Type (max u v w)
  /-- Finite run ending at a terminal position. -/
  | fin (states : List (Position P V M.W)) (hne : states ≠ [])
      (hhead : states[0]'(List.length_pos_of_ne_nil hne) = start)
      (hstep : ∀ i (hi : i + 1 < states.length), EvalStep M env φ states[i] states[i + 1])
      (hterm : IsTerminal M env φ (states.getLast hne)) : Run M env φ start
  /-- Infinite run. -/
  | inf (seq : ℕ → Position P V M.W) (hzero : seq 0 = start)
      (hstep : ∀ n : ℕ, EvalStep M env φ (seq n) (seq (n + 1))) : Run M env φ start

/-- A run follows strategy `σ` for player `pl` iff whenever `pl` owns the current position,
the next position equals `σ pos`. -/
def FollowsStrategy {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) {start : Position P V M.W} :
    Run M env φ start → Prop
  | .fin states _ _ _ _ => ∀ i (hi : i + 1 < states.length),
      Position.owner M env φ states[i] = pl → states[i + 1] = σ states[i]
  | .inf seq _ _ => ∀ n : ℕ, Position.owner M env φ (seq n) = pl → seq (n + 1) = σ (seq n)

/-- Fixed point `ξ` is regenerated at step `n` of `seq` (`.var x` unfolds to `fixOp op x body`).
-/
def RegeneratedAt {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (seq : ℕ → Position P V M.W) (n : ℕ)
    (ξ : Formula P V) : Prop :=
  ∃ v r op x body, ξ = Formula.fixOp op x body ∧
    seq n = .main v (.var x) r ∧ seq (n + 1) = .main v ξ r ∧
    EvalStep M env φ (seq n) (seq (n + 1))

/-- `ξ` is regenerated infinitely often along `seq`. -/
def InfOftenRegen {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (seq : ℕ → Position P V M.W) (ξ : Formula P V) :
    Prop :=
  ∀ N : ℕ, ∃ n ≥ N, RegeneratedAt M env φ seq n ξ

/-- `ξ` is an outermost infinitely-often regenerated fixed-point subformula along `seq`. -/
def IsOutermostInfOftenRegen {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (seq : ℕ → Position P V M.W)
    (ξ : Formula P V) : Prop :=
  InfOftenRegen M env φ seq ξ ∧
    (∃ op x body, ξ = Formula.fixOp op x body ∧ ξ ∈ φ.subformulas) ∧
    ∀ ξ', InfOftenRegen M env φ seq ξ' → ξ' ∈ ξ.subformulas

section OutermostRegenLemmas

private def posMeasure {P : Type u} {V : Type v} {W : Type w} : Position P V W → ℕ
  | .main _ ψ _ => 2 * ψ.size
  | .diaAux _ ψ _ => 2 * ψ.size + 1
  | .boxAux _ ψ _ => 2 * ψ.size + 1
  | .impAux _ ψ θ _ => 2 * (ψ.size + θ.size) + 1

private lemma posMeasure_strict_of_not_regen {P : Type u} {V : Type v} {M : CKModel P}
    [DecidableEq V] {env : V → Set M.W} {φ : Formula P V} {p q : Position P V M.W}
    (hstep : EvalStep M env φ p q)
    (hnreg : ¬ ∃ v r op x body, p = .main v (.var x) r ∧ q = .main v (Formula.fixOp op x body) r) :
    posMeasure q < posMeasure p := by
  rw [evalStep_iff] at hstep
  obtain ⟨_, h⟩ := hstep
  cases p with
  | main v ψ r =>
      cases ψ with
      | prop _ | bot | top => cases h
      | var x =>
          dsimp only at h
          cases hfind : findFixOp? x φ with
          | none => rw [hfind] at h; cases h
          | some pr =>
              rw [hfind] at h
              exact absurd ⟨v, r, pr.1, x, pr.2, rfl, h⟩ hnreg
      | neg α => rcases h with ⟨u, _, rfl⟩; simp [posMeasure]
      | and α β | or α β => rcases h with rfl | rfl <;> simp [posMeasure]
      | imp α β => rcases h with ⟨u, _, rfl⟩; simp [posMeasure]; omega
      | box α | dia α => rcases h with ⟨u, _, rfl⟩; simp [posMeasure]; omega
      | mu _ α | nu _ α => subst h; simp [posMeasure]
  | diaAux v ψ r | boxAux v ψ r => rcases h with ⟨u, _, rfl⟩; simp [posMeasure]
  | impAux v ψ θ r => rcases h with rfl | rfl <;> simp [posMeasure] <;> omega

lemma run_formula_mem_subformulas {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V} {w : M.W}
    {seq : ℕ → Position P V M.W} (hzero : seq 0 = .main w φ .verifier)
    (hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1))) (n : ℕ) :
    (seq n).formula ∈ φ.subformulas := by
  induction n with
  | zero => rw [hzero]; simp
  | succ n ih =>
      have hst := hstep n
      rw [evalStep_iff] at hst
      obtain ⟨_, h⟩ := hst
      cases hsn : seq n with
      | main v ψ r =>
          rw [hsn] at h ih
          cases ψ with
          | prop _ | bot | top => cases h
          | var x =>
              dsimp only at h
              cases hfind : findFixOp? x φ with
              | none => rw [hfind] at h; cases h
              | some p => rw [hfind] at h; rw [h]; exact fixOp_mem_subformulas_of_findFixOp? hfind
          | neg α =>
              rcases h with ⟨u, _, heq⟩; rw [heq]
              exact Formula.mem_subformulas_trans (by simp) ih
          | and α β | or α β =>
              rcases h with heq | heq <;>
                (rw [heq]; exact Formula.mem_subformulas_trans (by simp) ih)
          | imp α β => rcases h with ⟨u, _, heq⟩; rw [heq]; exact ih
          | box α | dia α => rcases h with ⟨u, _, heq⟩; rw [heq]; exact ih
          | mu _ α | nu _ α => rw [h]; exact Formula.mem_subformulas_trans (by simp) ih
      | diaAux v ψ r | boxAux v ψ r =>
          rw [hsn] at h ih; rcases h with ⟨u, _, heq⟩; rw [heq]
          exact Formula.mem_subformulas_trans (by simp) ih
      | impAux v ψ θ r =>
          rw [hsn] at h ih; rcases h with heq | heq <;>
            (rw [heq]; exact Formula.mem_subformulas_trans (by simp) ih)

private lemma regen_mem_fixOpsList {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    {seq : ℕ → Position P V M.W} {n : ℕ} {ξ : Formula P V}
    (hreg : RegeneratedAt M env φ seq n ξ) :
    ∃ i : Fin (fixOpsList φ).length,
      ξ = Formula.fixOp (fixOpsList φ)[i].1 (fixOpsList φ)[i].2.1 (fixOpsList φ)[i].2.2 := by
  classical
  rcases hreg with ⟨v, r, op, x, body, hξ, hsn, hsnext, hst⟩
  have hfind : findFixOp? x φ = some (op, body) := by
    rw [evalStep_iff] at hst
    obtain ⟨_, h⟩ := hst
    rw [hsn] at h
    dsimp only at h
    cases hf : findFixOp? x φ with
    | none => rw [hf] at h; cases h
    | some p =>
        rw [hf] at h; rw [hsnext, hξ] at h
        have hinj := Position.main.inj h
        have heq := Formula.fixOp_inj.mp hinj.2.1.symm
        rcases heq with ⟨rfl, _, rfl⟩; rfl
  have hmem := fixOp_mem_subformulas_of_findFixOp? hfind
  have hin : (op, x, body) ∈ fixOpsList φ :=
    (mem_fixOpsList_iff_mem_subformulas φ op x body).2 hmem
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hin
  refine ⟨⟨i, hi⟩, ?_⟩
  rw [hξ]
  change Formula.fixOp op x body =
    Formula.fixOp (fixOpsList φ)[i].1 (fixOpsList φ)[i].2.1 (fixOpsList φ)[i].2.2
  rw [heq]

private lemma tail_subformulas_of_min_infOftenRegen {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hu : φ.UniqueBinders) {seq : ℕ → Position P V M.W}
    (hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1)))
    (i₀ : Fin (fixOpsList φ).length)
    (hinf : InfOftenRegen M env φ seq
      (Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2))
    (hmin : ∀ j : Fin (fixOpsList φ).length, j < i₀ →
      ¬ InfOftenRegen M env φ seq
        (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (seq n).formula ∈
      (Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1
        (fixOpsList φ)[i₀].2.2).subformulas := by
  classical
  let ξ₀ := Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2
  have hξ₀_mem : ξ₀ ∈ φ.subformulas :=
    (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem i₀.2)
  have hexN1 : ∀ k ≤ i₀.1, ∃ N1, ∀ j < k, ∀ n ≥ N1,
      ∀ (hj : j < (fixOpsList φ).length), ¬ RegeneratedAt M env φ seq n
        (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2) := by
    intro k hk; induction k with
    | zero => exact ⟨0, fun j hj ↦ by omega⟩
    | succ k ih =>
        obtain ⟨N₁, hN₁⟩ := ih (by omega)
        have hklt : k < (fixOpsList φ).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (le_trans hk i₀.2.le)
        have hni := hmin ⟨k, hklt⟩ (by change k < i₀.1; omega)
        simp only [InfOftenRegen, not_forall, not_exists, not_and] at hni
        obtain ⟨N₂, hN₂⟩ := hni
        exact ⟨max N₁ N₂, fun j hj n hn hj' ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hN₁ j hlt n (le_trans (le_max_left _ _) hn) hj'
          · exact hN₂ n (le_trans (le_max_right _ _) hn)⟩
  obtain ⟨N1, hN1⟩ := hexN1 i₀.1 le_rfl
  obtain ⟨n₀, _, hreg₀⟩ := hinf N1
  refine ⟨n₀ + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
      rcases hreg₀ with ⟨v, r, op, x, body, heq, _, hsnext, _⟩
      rw [Nat.add_zero, hsnext]
      simp
  | succ m ih =>
      have hstepm := hstep (n₀ + 1 + m)
      rw [evalStep_iff] at hstepm
      obtain ⟨_, h⟩ := hstepm
      cases hsm : seq (n₀ + 1 + m) with
      | main v ψ r =>
          rw [hsm] at h ih
          cases ψ with
          | prop _ | bot | top => cases h
          | var x =>
              dsimp only at h
              cases hfind : findFixOp? x φ with
              | none => rw [hfind] at h; cases h
              | some p =>
                  rcases p with ⟨op₀, body₀⟩
                  rw [hfind] at h
                  have hmem_p := fixOp_mem_subformulas_of_findFixOp? hfind
                  have hreg_p : RegeneratedAt M env φ seq (n₀ + 1 + m)
                      (Formula.fixOp op₀ x body₀) :=
                    ⟨v, r, op₀, x, body₀, rfl, hsm, h, hstep (n₀ + 1 + m)⟩
                  obtain ⟨j, hj⟩ := regen_mem_fixOpsList hreg_p
                  have hjge : i₀ ≤ j := by
                    by_contra hjlt
                    exact hN1 j.1 (lt_of_not_ge hjlt) (n₀ + 1 + m) (by omega) j.2 (hj ▸ hreg_p)
                  by_cases hxb : x ∈ ξ₀.boundVars
                  · obtain ⟨op', body', hmem'⟩ :=
                      (Formula.mem_boundVars_iff_exists_fixOp ξ₀ x).1 hxb
                    have hmem'_φ := Formula.mem_subformulas_trans hmem' hξ₀_mem
                    have ⟨hop, hbody⟩ := hu.eq_of_fixOp_mem_subformulas hmem'_φ hmem_p
                    rw [← Nat.add_assoc, h]
                    change Formula.fixOp op₀ x body₀ ∈ ξ₀.subformulas
                    rw [← hop, ← hbody]; exact hmem'
                  · have hxf : x ∈ ξ₀.freeVars := by
                      apply var_mem_freeVars_of_mem_subformulas _ hxb
                      dsimp only [ξ₀]
                      simpa using ih
                    have hxbφ : x ∈ φ.boundVars :=
                      (Formula.mem_boundVars_iff_exists_fixOp φ x).2 ⟨op₀, body₀, hmem_p⟩
                    obtain ⟨op', body', hfind', hsub'⟩ :=
                      mem_subformulas_freeVars_bound_ancestor hu hξ₀_mem hxf hxbφ
                    rw [hfind] at hfind'
                    simp only [Option.some.injEq] at hfind'
                    rcases hfind' with ⟨rfl, rfl⟩
                    have hjlt : j < i₀ := by
                      have hne : j ≠ i₀ := by
                        rintro rfl
                        have hle := Formula.size_le_of_mem_subformulas hsub'
                        have hsz : ξ₀.size < (Formula.fixOp op₀ x body₀).size := by
                          simp only [Formula.size_fixOp]; omega
                        rw [hj] at hsz; exact absurd hsz (lt_irrefl _)
                      have hsub'' : ξ₀ ∈ (Formula.fixOp (fixOpsList φ)[j].1
                          (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2).subformulas := by
                        rw [← hj]; cases op₀ <;> simp [hsub']
                      by_contra hnot
                      have hij : i₀ < j := lt_of_le_of_ne (not_lt.1 hnot) hne.symm
                      exact fixOpsList_order hu i₀.2 j.2 hij hsub''
                    exact absurd hjlt (not_lt.2 hjge)
          | neg α =>
              rcases h with ⟨u, _, heq⟩
              rw [← Nat.add_assoc, heq]
              exact Formula.mem_subformulas_trans (by simp) ih
          | and α β | or α β =>
              rcases h with heq | heq <;>
                (rw [← Nat.add_assoc, heq]; exact Formula.mem_subformulas_trans (by simp) ih)
          | imp α β =>
              rcases h with ⟨u, _, heq⟩
              rw [← Nat.add_assoc, heq]; exact ih
          | box α | dia α =>
              rcases h with ⟨u, _, heq⟩
              rw [← Nat.add_assoc, heq]; exact ih
          | mu _ α | nu _ α =>
              rw [← Nat.add_assoc, h]
              exact Formula.mem_subformulas_trans (by simp) ih
      | diaAux v ψ r | boxAux v ψ r =>
          rw [hsm] at h ih; rcases h with ⟨u, _, heq⟩
          rw [← Nat.add_assoc, heq]
          exact Formula.mem_subformulas_trans (by simp) ih
      | impAux v ψ θ r =>
          rw [hsm] at h ih; rcases h with heq | heq <;>
            (rw [← Nat.add_assoc, heq]; exact Formula.mem_subformulas_trans (by simp) ih)

/-- Every infinite run starting from `.main w φ .verifier` on a `UniqueBinders` formula has a
unique outermost infinitely-often regenerated fixed-point subformula. -/
theorem existsUnique_outermost_infOftenRegen {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W}
    {φ : Formula P V} (hu : φ.UniqueBinders) {w : M.W}
    {seq : ℕ → Position P V M.W} (_hzero : seq 0 = .main w φ .verifier)
    (hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1))) :
    ∃! ξ : Formula P V, IsOutermostInfOftenRegen M env φ seq ξ := by
  classical
  have hex_nat : ∃ i : ℕ, ∃ hi : i < (fixOpsList φ).length, InfOftenRegen M env φ seq
      (Formula.fixOp (fixOpsList φ)[i].1 (fixOpsList φ)[i].2.1 (fixOpsList φ)[i].2.2) := by
    by_contra hnone
    push Not at hnone
    have hbound : ∀ j : ℕ, j < (fixOpsList φ).length → ∃ Nj, ∀ n ≥ Nj,
        ∀ (hj : j < (fixOpsList φ).length), ¬ RegeneratedAt M env φ seq n
          (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2) := by
      intro j hj
      have := hnone j hj
      simp only [InfOftenRegen, not_forall, not_exists, not_and] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, fun n hn _ ↦ hN n hn⟩
    have hexM₀ : ∀ k ≤ (fixOpsList φ).length, ∃ M₀, ∀ j < k, ∀ n ≥ M₀,
        ∀ (hj : j < (fixOpsList φ).length), ¬ RegeneratedAt M env φ seq n
          (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2) := by
      intro k hk; induction k with
      | zero => exact ⟨0, fun j hj ↦ by omega⟩
      | succ k ih =>
          obtain ⟨M₁, hM₁⟩ := ih (by omega)
          obtain ⟨M₂, hM₂⟩ := hbound k (by omega)
          exact ⟨max M₁ M₂, fun j hj n hn hj' ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hM₁ j hlt n (le_trans (le_max_left _ _) hn) hj'
            · exact hM₂ n (le_trans (le_max_right _ _) hn) hj'⟩
    obtain ⟨M₀, hM₀⟩ := hexM₀ _ le_rfl
    have hno_regen : ∀ n ≥ M₀, ¬ ∃ v r op x body, seq n = .main v (.var x) r ∧
        seq (n + 1) = .main v (Formula.fixOp op x body) r := by
      intro n hn ⟨v, r, op, x, body, hsn, hsnext⟩
      have hreg : RegeneratedAt M env φ seq n (Formula.fixOp op x body) :=
        ⟨v, r, op, x, body, rfl, hsn, hsnext, hstep n⟩
      obtain ⟨i, hi⟩ := regen_mem_fixOpsList hreg
      exact hM₀ i.1 i.2 n hn i.2 (hi ▸ hreg)
    have hdec : ∀ k : ℕ, posMeasure (seq (M₀ + k)) ≤ posMeasure (seq M₀) - k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          have hlt := posMeasure_strict_of_not_regen (hstep (M₀ + k))
            (hno_regen (M₀ + k) (by omega))
          rw [← Nat.add_assoc]; omega
    have hlt := posMeasure_strict_of_not_regen (hstep (M₀ + posMeasure (seq M₀)))
      (hno_regen (M₀ + posMeasure (seq M₀)) (by omega))
    have h0 := hdec (posMeasure (seq M₀))
    omega
  let i₀val := Nat.find hex_nat
  have hi₀_spec := Nat.find_spec hex_nat
  let i₀ : Fin (fixOpsList φ).length := ⟨i₀val, hi₀_spec.1⟩
  have hi₀_inf : InfOftenRegen M env φ seq
      (Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2) :=
    hi₀_spec.2
  let ξ₀ := Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2
  have hξ₀_mem : ξ₀ ∈ φ.subformulas :=
    (mem_fixOpsList_iff_mem_subformulas φ _ _ _).1 (List.getElem_mem i₀.2)
  have hnot_inf : ∀ j : Fin (fixOpsList φ).length, j < i₀ →
      ¬ InfOftenRegen M env φ seq
        (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2) :=
    fun j hj hinf ↦ Nat.find_min hex_nat hj ⟨j.2, hinf⟩
  obtain ⟨N₀, hN₀⟩ := tail_subformulas_of_min_infOftenRegen hu hstep i₀ hi₀_inf hnot_inf
  refine ⟨ξ₀, ⟨hi₀_inf, ⟨(fixOpsList φ)[i₀].1, (fixOpsList φ)[i₀].2.1,
    (fixOpsList φ)[i₀].2.2, rfl, hξ₀_mem⟩, fun ξ' hinf' ↦ ?_⟩, fun ξ' houter ↦ ?_⟩
  · obtain ⟨n, hn, _, _, _, _, _, rfl, _, hsnext, _⟩ := hinf' N₀
    have hmem := hN₀ (n + 1) (by omega)
    rw [hsnext] at hmem
    dsimp only [ξ₀]
    simpa using hmem
  · have h₁ := houter.2.2 ξ₀ hi₀_inf
    have h₃ : ξ' ∈ ξ₀.subformulas := by
      obtain ⟨n, hn, _, _, _, _, _, rfl, _, hsnext, _⟩ := houter.1 N₀
      have hmem := hN₀ (n + 1) (by omega)
      rw [hsnext] at hmem
      dsimp only [ξ₀]
      simpa using hmem
    exact Formula.eq_of_mem_subformulas_of_mem_subformulas h₃ h₁

lemma outermost_infOftenRegen_tail {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hu : φ.UniqueBinders) {seq : ℕ → Position P V M.W}
    (hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1)))
    {ξ₀ : Formula P V} (houter : IsOutermostInfOftenRegen M env φ seq ξ₀) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (seq n).formula ∈ ξ₀.subformulas := by
  classical
  rcases houter.2.1 with ⟨op₀, x₀, body₀, rfl, hmem⟩
  obtain ⟨k₀, hk₀, hget⟩ := List.mem_iff_getElem.1
    ((mem_fixOpsList_iff_mem_subformulas φ op₀ x₀ body₀).2 hmem)
  let i₀ : Fin (fixOpsList φ).length := ⟨k₀, hk₀⟩
  have hξ_eq : Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2 =
      Formula.fixOp op₀ x₀ body₀ := by
    change Formula.fixOp (fixOpsList φ)[k₀].1 (fixOpsList φ)[k₀].2.1 (fixOpsList φ)[k₀].2.2 =
      Formula.fixOp op₀ x₀ body₀
    rw [hget]
  have hi₀_inf : InfOftenRegen M env φ seq
      (Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1 (fixOpsList φ)[i₀].2.2) :=
    hξ_eq ▸ houter.1
  have hmin : ∀ j : Fin (fixOpsList φ).length, j < i₀ →
      ¬ InfOftenRegen M env φ seq
        (Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2) := by
    intro j hj hinfj
    have hsub : Formula.fixOp (fixOpsList φ)[j].1 (fixOpsList φ)[j].2.1 (fixOpsList φ)[j].2.2 ∈
        (Formula.fixOp (fixOpsList φ)[i₀].1 (fixOpsList φ)[i₀].2.1
          (fixOpsList φ)[i₀].2.2).subformulas :=
      hξ_eq ▸ houter.2.2 _ hinfj
    exact fixOpsList_order hu j.2 i₀.2 hj hsub
  obtain ⟨N₀, hN₀⟩ := tail_subformulas_of_min_infOftenRegen hu hstep i₀ hi₀_inf hmin
  exact ⟨N₀, fun n hn ↦ hξ_eq ▸ hN₀ n hn⟩

end OutermostRegenLemmas

/-- Winning condition for player `pl` on a run `r` starting at `.main w φ .verifier`. -/
def PlayerWinsRun {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    {start : Position P V M.W} : Run M env φ start → Prop
  | .fin states hne _ _ _ => Position.owner M env φ (states.getLast hne) = pl.dual
  | .inf seq _ _ => ∃ ξ, IsOutermostInfOftenRegen M env φ seq ξ ∧
      (∃ op x body, ξ = Formula.fixOp op x body ∧ fixOwner φ op x body = pl)

/-- For any run starting at `.main w φ .verifier` of a `UniqueBinders` formula, `P1` wins iff
`P2` does not win. -/
theorem p1WinsRun_iff_not_p2WinsRun {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hu : φ.UniqueBinders) {w : M.W} (r : Run M env φ (.main w φ .verifier)) :
    PlayerWinsRun M env φ .P1 r ↔ ¬ PlayerWinsRun M env φ .P2 r := by
  cases r with
  | fin states hne hhead hstep hterm =>
      simp only [PlayerWinsRun]
      cases Position.owner M env φ (states.getLast hne) <;> simp
  | inf seq hzero hstep =>
      obtain ⟨ξ₀, houter₀, huniq⟩ := existsUnique_outermost_infOftenRegen hu hzero hstep
      rcases houter₀.2.1 with ⟨op₀, x₀, body₀, heq₀, _⟩
      constructor
      · rintro ⟨ξ₁, houter₁, op₁, x₁, body₁, rfl, hown₁⟩ ⟨ξ₂, houter₂, op₂, x₂, body₂, rfl, hown₂⟩
        have heq := (huniq _ houter₁).trans (huniq _ houter₂).symm
        rcases Formula.fixOp_inj.mp heq with ⟨rfl, rfl, rfl⟩
        rw [hown₁] at hown₂; cases hown₂
      · intro hnot
        refine ⟨ξ₀, houter₀, op₀, x₀, body₀, heq₀, ?_⟩
        by_contra hne
        have hP2 : fixOwner φ op₀ x₀ body₀ = .P2 := by
          cases h : fixOwner φ op₀ x₀ body₀ <;> simp_all
        exact hnot ⟨_, houter₀, op₀, x₀, body₀, heq₀, hP2⟩

/-- A positional strategy `σ` for player `pl` is valid iff it chooses a valid step at every
non-terminal position owned by `pl`. -/
def IsStrategyValid {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) : Prop :=
  ∀ pos : Position P V M.W, Position.owner M env φ pos = pl → ¬ IsTerminal M env φ pos →
    EvalStep M env φ pos (σ pos)

/-- `σ` is a winning positional strategy for player `pl` in the evaluation game for `φ` at `w`. -/
def IsWinningStrategy {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (w : M.W) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) : Prop :=
  IsStrategyValid M env φ pl σ ∧
    ∀ r : Run M env φ (.main w φ .verifier), FollowsStrategy M env φ pl σ r →
      PlayerWinsRun M env φ pl r

/-- Player `P1` has a positional winning strategy in the evaluation game for `φ` at `w`. -/
def P1HasWinningStrategy {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (w : M.W) (φ : Formula P V) : Prop :=
  ∃ σ : Position P V M.W → Position P V M.W, IsWinningStrategy M env φ w .P1 σ

/-- Player `P2` has a positional winning strategy in the evaluation game for `φ` at `w`. -/
def P2HasWinningStrategy {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (w : M.W) (φ : Formula P V) : Prop :=
  ∃ τ : Position P V M.W → Position P V M.W, IsWinningStrategy M env φ w .P2 τ

namespace EvalGame

/-- A positional strategy `σ` wins `G` for player `pl`. -/
abbrev IsWinningStrategy {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (G : EvalGame.{u, v, w} P V) (pl : Player)
    (σ : Position P V G.model.W → Position P V G.model.W) : Prop :=
  Papers.arxiv_2308_16697.IsWinningStrategy G.model G.env G.formula G.world pl σ

/-- Player `P1` has a winning strategy in `G`. -/
abbrev P1HasWinningStrategy {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (G : EvalGame.{u, v, w} P V) : Prop :=
  Papers.arxiv_2308_16697.P1HasWinningStrategy G.model G.env G.world G.formula

/-- Player `P2` has a winning strategy in `G`. -/
abbrev P2HasWinningStrategy {P : Type u} {V : Type v} [DecidableEq P] [DecidableEq V]
    (G : EvalGame.{u, v, w} P V) : Prop :=
  Papers.arxiv_2308_16697.P2HasWinningStrategy G.model G.env G.world G.formula

end EvalGame

private noncomputable def runOfStrategies {P : Type u} {V : Type v} (M : CKModel.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (w : M.W)
    (σ τ : Position P V M.W → Position P V M.W)
    (hσ : IsStrategyValid M env φ .P1 σ) (hτ : IsStrategyValid M env φ .P2 τ) :
    Σ' r : Run M env φ (.main w φ .verifier),
      FollowsStrategy M env φ .P1 σ r ∧ FollowsStrategy M env φ .P2 τ r := by
  classical
  let next : Position P V M.W → Position P V M.W :=
    fun pos ↦ if Position.owner M env φ pos = .P1 then σ pos else τ pos
  let seq : ℕ → Position P V M.W := fun n ↦ Nat.rec (.main w φ .verifier) (fun _ cur ↦ next cur) n
  have hnext_step : ∀ pos, ¬ IsTerminal M env φ pos → EvalStep M env φ pos (next pos) := by
    intro pos hnt
    dsimp only [next]
    split_ifs with hown
    · exact hσ pos hown hnt
    · have hown₂ : Position.owner M env φ pos = .P2 := by
        cases h : Position.owner M env φ pos <;> simp_all
      exact hτ pos hown₂ hnt
  by_cases hex : ∃ n, IsTerminal M env φ (seq n)
  · let N := Nat.find hex
    have hN : IsTerminal M env φ (seq N) := Nat.find_spec hex
    have hnotN : ∀ i < N, ¬ IsTerminal M env φ (seq i) := fun i hi ↦ Nat.find_min hex hi
    let states : List (Position P V M.W) := List.ofFn (fun i : Fin (N + 1) ↦ seq i.1)
    have hne : states ≠ [] := by simp [states]
    have hhead : states[0]'(List.length_pos_of_ne_nil hne) = .main w φ .verifier := by
      simp [states, seq]
    have hstep : ∀ i (hi : i + 1 < states.length), EvalStep M env φ states[i] states[i + 1] := by
      intro i hi
      simp only [states, List.length_ofFn] at hi
      simp only [states, List.getElem_ofFn]
      exact hnext_step (seq i) (hnotN i (by omega))
    have hlast : states.getLast hne = seq N := by
      rw [List.getLast_eq_getElem, List.getElem_ofFn]
      simp [states]
    have hterm : IsTerminal M env φ (states.getLast hne) := by rw [hlast]; exact hN
    refine ⟨Run.fin states hne hhead hstep hterm, ?_, ?_⟩
    · intro i hi hown
      simp only [states, List.length_ofFn] at hi
      simp only [states, List.getElem_ofFn] at hown ⊢
      change next (seq i) = σ (seq i)
      simp [next, hown]
    · intro i hi hown
      simp only [states, List.length_ofFn] at hi
      simp only [states, List.getElem_ofFn] at hown ⊢
      change next (seq i) = τ (seq i)
      simp [next, hown]
  · have hnot : ∀ n, ¬ IsTerminal M env φ (seq n) := fun n hn ↦ hex ⟨n, hn⟩
    have hstep : ∀ n, EvalStep M env φ (seq n) (seq (n + 1)) :=
      fun n ↦ hnext_step (seq n) (hnot n)
    refine ⟨Run.inf seq rfl hstep, ?_, ?_⟩
    · intro n hown; change next (seq n) = σ (seq n); simp [next, hown]
    · intro n hown; change next (seq n) = τ (seq n); simp [next, hown]

/-- At most one player can have a positional winning strategy in the evaluation game. -/
theorem not_both_winning_strategies {P : Type u} {V : Type v} {M : CKModel P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    (hu : φ.UniqueBinders) (w : M.W) :
    ¬ (P1HasWinningStrategy M env w φ ∧ P2HasWinningStrategy M env w φ) := by
  rintro ⟨⟨σ, hσv, hσw⟩, ⟨τ, hτv, hτw⟩⟩
  obtain ⟨r, hf₁, hf₂⟩ := runOfStrategies M env φ w σ τ hσv hτv
  exact (p1WinsRun_iff_not_p2WinsRun hu r).1 (hσw r hf₁) (hτw r hf₂)

/-! ### Game-Exact Bi-Relational Semantics and Fallible-World Agreement -/

/-- Denotational semantics on a `CKModel` matching `P1HasWinningStrategy` at every world,
including fallible worlds $W^\bot$, and coinciding with both `Formula.truthSet` and
`Formula.truthSetMdP` whenever $W^\bot = \emptyset$. -/
def gameTruthSet {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V] :
    (V → Set M.W) → Formula P V → Set M.W
  | _, .prop p => M.val p
  | env, .var x => M.fallible ∪ env x
  | _, .bot => M.fallible
  | _, .top => Set.univ
  | env, .neg φ => M.fallible ∪ {w | ∀ v, M.le w v → v ∉ gameTruthSet M env φ}
  | env, .and φ ψ => M.fallible ∪ (gameTruthSet M env φ ∩ gameTruthSet M env ψ)
  | env, .or φ ψ => M.fallible ∪ (gameTruthSet M env φ ∪ gameTruthSet M env ψ)
  | env, .imp φ ψ => M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ (v ∈ gameTruthSet M env φ → v ∈ gameTruthSet M env ψ)}
  | env, .box φ => M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel → u ∈ gameTruthSet M env φ}
  | env, .dia φ => M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ gameTruthSet M env φ}
  | env, .mu x φ =>
      Order.lfp (fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) φ)
  | env, .nu x φ =>
      Order.gfp (fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) φ)

section GameTruthSetLemmas

variable {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V] (env : V → Set M.W)

@[simp, grind =] lemma gameTruthSet_prop (p : P) :
    gameTruthSet M env (.prop p : Formula P V) = M.val p := rfl
@[simp, grind =] lemma gameTruthSet_var (x : V) :
    gameTruthSet M env (.var x : Formula P V) = M.fallible ∪ env x := rfl
@[simp, grind =] lemma gameTruthSet_bot :
    gameTruthSet M env (.bot : Formula P V) = M.fallible := rfl
@[simp, grind =] lemma gameTruthSet_top :
    gameTruthSet M env (.top : Formula P V) = Set.univ := rfl
@[simp, grind =] lemma gameTruthSet_neg (φ : Formula P V) :
    gameTruthSet M env φ.neg =
      M.fallible ∪ {w | ∀ v, M.le w v → v ∉ gameTruthSet M env φ} := rfl
@[simp, grind =] lemma gameTruthSet_and (φ ψ : Formula P V) :
    gameTruthSet M env (φ.and ψ) =
      M.fallible ∪ (gameTruthSet M env φ ∩ gameTruthSet M env ψ) := rfl
@[simp, grind =] lemma gameTruthSet_or (φ ψ : Formula P V) :
    gameTruthSet M env (φ.or ψ) =
      M.fallible ∪ (gameTruthSet M env φ ∪ gameTruthSet M env ψ) := rfl
@[simp, grind =] lemma gameTruthSet_imp (φ ψ : Formula P V) :
    gameTruthSet M env (φ.imp ψ) = M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ (v ∈ gameTruthSet M env φ → v ∈ gameTruthSet M env ψ)} := rfl
@[simp, grind =] lemma gameTruthSet_box (φ : Formula P V) :
    gameTruthSet M env φ.box = M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ ∀ u, (v, u) ∈ M.rel → u ∈ gameTruthSet M env φ} := rfl
@[simp, grind =] lemma gameTruthSet_dia (φ : Formula P V) :
    gameTruthSet M env φ.dia = M.fallible ∪ {w | ∀ v, M.le w v →
      v ∈ M.fallible ∨ ∃ u, (v, u) ∈ M.rel ∧ u ∈ gameTruthSet M env φ} := rfl
@[simp, grind =] lemma gameTruthSet_mu (x : V) (φ : Formula P V) :
    gameTruthSet M env (.mu x φ) =
      Order.lfp (fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) φ) := rfl
@[simp, grind =] lemma gameTruthSet_nu (x : V) (φ : Formula P V) :
    gameTruthSet M env (.nu x φ) =
      Order.gfp (fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) φ) := rfl

lemma fallible_subset_gameTruthSet (φ : Formula P V) : M.fallible ⊆ gameTruthSet M env φ := by
  cases φ with
  | prop p => exact M.fallible_subset_val p
  | bot => exact le_rfl
  | top => exact Set.subset_univ _
  | var _ | neg _ | and _ _ | or _ _ | imp _ _ | box _ | dia _ =>
      exact Set.subset_union_left
  | mu x ψ =>
      intro w hw
      exact Order.le_lfp (fun _ hB ↦ Set.subset_union_left.trans hB) hw
  | nu x ψ =>
      intro w hw
      exact Order.le_gfp (F := fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) ψ)
        Set.subset_union_left hw

lemma gameTruthSet_congr {e₁ e₂ : V → Set M.W} (φ : Formula P V)
    (heq : ∀ x ∈ φ.freeVars, e₁ x = e₂ x) :
    gameTruthSet M e₁ φ = gameTruthSet M e₂ φ := by
  induction φ generalizing e₁ e₂ with
  | prop _ | bot | top => rfl
  | var x => simp [heq x (by simp)]
  | neg ψ ih =>
      have hsub := ih heq
      simp only [gameTruthSet_neg, hsub]
  | box ψ ih =>
      have hsub := ih heq
      simp only [gameTruthSet_box, hsub]
  | dia ψ ih =>
      have hsub := ih heq
      simp only [gameTruthSet_dia, hsub]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      have h₁ := ih₁ (fun x hx ↦ heq x (by simp [hx]))
      have h₂ := ih₂ (fun x hx ↦ heq x (by simp [hx]))
      simp only [gameTruthSet_and, h₁, h₂]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      have h₁ := ih₁ (fun x hx ↦ heq x (by simp [hx]))
      have h₂ := ih₂ (fun x hx ↦ heq x (by simp [hx]))
      simp only [gameTruthSet_or, h₁, h₂]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      have h₁ := ih₁ (fun x hx ↦ heq x (by simp [hx]))
      have h₂ := ih₂ (fun x hx ↦ heq x (by simp [hx]))
      simp only [gameTruthSet_imp, h₁, h₂]
  | mu x ψ ih =>
      simp only [gameTruthSet_mu]
      congr 1; funext A; congr 1
      refine ih (fun y hy ↦ ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, heq y (by simp [hy, hyx])]
  | nu x ψ ih =>
      simp only [gameTruthSet_nu]
      congr 1; funext A; congr 1
      refine ih (fun y hy ↦ ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, heq y (by simp [hy, hyx])]

private lemma gameTruthSet_mono_anti (x : V) (φ : Formula P V) :
    (OccursPos x φ → ∀ env A B, A ⊆ B →
      gameTruthSet M (Function.update env x A) φ ⊆
        gameTruthSet M (Function.update env x B) φ) ∧
    (OccursNeg x φ → ∀ env A B, A ⊆ B →
      gameTruthSet M (Function.update env x B) φ ⊆
        gameTruthSet M (Function.update env x A) φ) := by
  induction φ with
  | prop _ | bot | top => simp
  | var y =>
      constructor
      · intro _ env A B hAB
        by_cases hy : y = x
        · subst hy; simpa using Set.union_subset_union_right M.fallible hAB
        · simp [hy]
      · intro hneg env A B _
        have hy : y ≠ x := by simpa using hneg
        simp [hy]
  | neg ψ ih =>
      simp only [occursPos_neg, occursNeg_neg, gameTruthSet_neg]
      exact ⟨fun hp env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle hv ↦
          hw v hle (ih.2 hp env A B hAB hv),
        fun hn env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle hv ↦
          hw v hle (ih.1 hn env A B hAB hv)⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [occursPos_and, occursNeg_and, gameTruthSet_and]
      exact ⟨fun h env A B hAB ↦ Set.union_subset_union_right M.fallible
          (Set.inter_subset_inter (ih₁.1 h.1 env A B hAB) (ih₂.1 h.2 env A B hAB)),
        fun h env A B hAB ↦ Set.union_subset_union_right M.fallible
          (Set.inter_subset_inter (ih₁.2 h.1 env A B hAB) (ih₂.2 h.2 env A B hAB))⟩
  | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [occursPos_or, occursNeg_or, gameTruthSet_or]
      exact ⟨fun h env A B hAB ↦ Set.union_subset_union_right M.fallible
          (Set.union_subset_union (ih₁.1 h.1 env A B hAB) (ih₂.1 h.2 env A B hAB)),
        fun h env A B hAB ↦ Set.union_subset_union_right M.fallible
          (Set.union_subset_union (ih₁.2 h.1 env A B hAB) (ih₂.2 h.2 env A B hAB))⟩
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [occursPos_imp, occursNeg_imp, gameTruthSet_imp]
      exact ⟨fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun himp hv ↦
            ih₂.1 h.2 env A B hAB (himp (ih₁.2 h.1 env A B hAB hv)),
        fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun himp hv ↦
            ih₂.2 h.2 env A B hAB (himp (ih₁.1 h.1 env A B hAB hv))⟩
  | box ψ ih =>
      simp only [occursPos_box, occursNeg_box, gameTruthSet_box]
      exact ⟨fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun hu u hr ↦ ih.1 h env A B hAB (hu u hr),
        fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun hu u hr ↦ ih.2 h env A B hAB (hu u hr)⟩
  | dia ψ ih =>
      simp only [occursPos_dia, occursNeg_dia, gameTruthSet_dia]
      exact ⟨fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun ⟨u, hr, hu⟩ ↦ ⟨u, hr, ih.1 h env A B hAB hu⟩,
        fun h env A B hAB ↦ Set.union_subset_union_right M.fallible fun w hw v hle ↦
          (hw v hle).imp_right fun ⟨u, hr, hu⟩ ↦ ⟨u, hr, ih.2 h env A B hAB hu⟩⟩
  | mu y ψ ih =>
      simp only [occursPos_mu, occursNeg_mu, gameTruthSet_mu]
      refine ⟨fun h env A B hAB ↦ ?_, fun h env A B hAB ↦ ?_⟩
      · rcases h with rfl | hp
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.lfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.1 hp _ A B hAB
      · rcases h with rfl | hn
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.lfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.2 hn _ A B hAB
  | nu y ψ ih =>
      simp only [occursPos_nu, occursNeg_nu, gameTruthSet_nu]
      refine ⟨fun h env A B hAB ↦ ?_, fun h env A B hAB ↦ ?_⟩
      · rcases h with rfl | hp
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.gfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.1 hp _ A B hAB
      · rcases h with rfl | hn
        · simp [Function.update_idem]
        · by_cases hyx : y = x
          · subst hyx; simp [Function.update_idem]
          · refine Order.gfp_mono fun C ↦ Set.union_subset_union_right _ ?_
            rw [Function.update_comm (Ne.symm hyx), Function.update_comm (Ne.symm hyx)]
            exact ih.2 hn _ A B hAB

lemma gameTruthSet_op_monotone {x : V} {φ : Formula P V} (hpos : OccursPos x φ) :
    Monotone (fun A ↦ M.fallible ∪ gameTruthSet M (Function.update env x A) φ) :=
  fun _ _ hAB ↦
    Set.union_subset_union_right M.fallible ((gameTruthSet_mono_anti M x φ).1 hpos env _ _ hAB)

/-- When `M.fallible = ∅`, `gameTruthSet` coincides with literal `Formula.truthSet`. -/
theorem gameTruthSet_eq_truthSet_of_fallible_eq_empty (hbot : M.fallible = ∅) (φ : Formula P V) :
    gameTruthSet M env φ = φ.truthSet M env := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => simp [hbot]
  | neg ψ ih => simp [hbot, ih env]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [hbot, ih₁ env, ih₂ env]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [hbot, ih₁ env, ih₂ env]
  | imp ψ₁ ψ₂ ih₁ ih₂ => simp [hbot, ih₁ env, ih₂ env]
  | box ψ ih =>
      simp only [gameTruthSet_box, Formula.truthSet_box, hbot, ih env, Set.empty_union,
        Set.mem_empty_iff_false, false_or]
      ext w; exact ⟨fun h v u hle hr ↦ h v hle u hr, fun h v hle u hr ↦ h v u hle hr⟩
  | dia ψ ih => simp [hbot, ih env]
  | mu x ψ ih =>
      simp only [gameTruthSet_mu, Formula.truthSet_mu, hbot, Set.empty_union]
      congr 1; funext A; exact ih _
  | nu x ψ ih =>
      simp only [gameTruthSet_nu, Formula.truthSet_nu, hbot, Set.empty_union]
      congr 1; funext A; exact ih _

/-- When `M.fallible = ∅`, `gameTruthSet` coincides with `Formula.truthSetMdP`. -/
theorem gameTruthSet_eq_truthSetMdP_of_fallible_eq_empty (hbot : M.fallible = ∅)
    (φ : Formula P V) : gameTruthSet M env φ = φ.truthSetMdP M env := by
  rw [gameTruthSet_eq_truthSet_of_fallible_eq_empty M env hbot,
    Formula.truthSet_eq_truthSetMdP_of_fallible_eq_empty hbot]

end GameTruthSetLemmas

section GameRunAPI

lemma followsStrategy_fin {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) {start : Position P V M.W}
    (states : List (Position P V M.W)) (hne : states ≠ [])
    (hhead : states[0]'(List.length_pos_of_ne_nil hne) = start)
    (hstep : ∀ i (hi : i + 1 < states.length), EvalStep M env φ states[i] states[i + 1])
    (hterm : IsTerminal M env φ (states.getLast hne)) :
    FollowsStrategy M env φ pl σ (Run.fin states hne hhead hstep hterm) ↔
      ∀ i (hi : i + 1 < states.length),
        Position.owner M env φ states[i] = pl → states[i + 1] = σ states[i] := Iff.rfl

lemma followsStrategy_inf {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) {start : Position P V M.W}
    (seq : ℕ → Position P V M.W) (hzero : seq 0 = start)
    (hstep : ∀ n : ℕ, EvalStep M env φ (seq n) (seq (n + 1))) :
    FollowsStrategy M env φ pl σ (Run.inf seq hzero hstep) ↔
      ∀ n : ℕ, Position.owner M env φ (seq n) = pl → seq (n + 1) = σ (seq n) := Iff.rfl

lemma playerWinsRun_fin {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    {start : Position P V M.W} (states : List (Position P V M.W)) (hne : states ≠ [])
    (hhead : states[0]'(List.length_pos_of_ne_nil hne) = start)
    (hstep : ∀ i (hi : i + 1 < states.length), EvalStep M env φ states[i] states[i + 1])
    (hterm : IsTerminal M env φ (states.getLast hne)) :
    PlayerWinsRun M env φ pl (Run.fin states hne hhead hstep hterm) ↔
      Position.owner M env φ (states.getLast hne) = pl.dual := Iff.rfl

lemma playerWinsRun_inf {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    {start : Position P V M.W} (seq : ℕ → Position P V M.W) (hzero : seq 0 = start)
    (hstep : ∀ n : ℕ, EvalStep M env φ (seq n) (seq (n + 1))) :
    PlayerWinsRun M env φ pl (Run.inf seq hzero hstep) ↔
      ∃ ξ, IsOutermostInfOftenRegen M env φ seq ξ ∧
        (∃ op x body, ξ = Formula.fixOp op x body ∧ fixOwner φ op x body = pl) := Iff.rfl

lemma isStrategyValid_iff {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) :
    IsStrategyValid M env φ pl σ ↔
      ∀ pos : Position P V M.W, Position.owner M env φ pos = pl → ¬ IsTerminal M env φ pos →
        EvalStep M env φ pos (σ pos) := Iff.rfl

lemma isWinningStrategy_iff {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (φ : Formula P V) (w : M.W) (pl : Player)
    (σ : Position P V M.W → Position P V M.W) :
    IsWinningStrategy M env φ w pl σ ↔
      IsStrategyValid M env φ pl σ ∧
        ∀ r : Run M env φ (.main w φ .verifier), FollowsStrategy M env φ pl σ r →
          PlayerWinsRun M env φ pl r := Iff.rfl

lemma p1HasWinningStrategy_iff {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (w : M.W) (φ : Formula P V) :
    P1HasWinningStrategy M env w φ ↔
      ∃ σ : Position P V M.W → Position P V M.W, IsWinningStrategy M env φ w .P1 σ := Iff.rfl

lemma p2HasWinningStrategy_iff {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq P]
    [DecidableEq V] (env : V → Set M.W) (w : M.W) (φ : Formula P V) :
    P2HasWinningStrategy M env w φ ↔
      ∃ τ : Position P V M.W → Position P V M.W, IsWinningStrategy M env φ w .P2 τ := Iff.rfl

lemma regeneratedAt_iff {P : Type u} {V : Type v} (M : CKModel P) [DecidableEq V]
    (env : V → Set M.W) (φ : Formula P V) (seq : ℕ → Position P V M.W) (n : ℕ)
    (ξ : Formula P V) :
    RegeneratedAt M env φ seq n ξ ↔
      ∃ v r op x body, ξ = Formula.fixOp op x body ∧
        seq n = .main v (.var x) r ∧ seq (n + 1) = .main v ξ r ∧
        EvalStep M env φ (seq n) (seq (n + 1)) := Iff.rfl

private lemma posMeasure_le_two_mul_formula_size {P : Type u} {V : Type v} {W : Type w}
    (pos : Position P V W) : posMeasure pos ≤ 2 * pos.formula.size := by
  cases pos <;> simp [posMeasure]

lemma regen_of_prev_formula_eq_fixOp {P : Type u} {V : Type v} {M : CKModel.{u, w} P}
    [DecidableEq P] [DecidableEq V] {env : V → Set M.W} {φ : Formula P V}
    {seq : ℕ → Position P V M.W} {n : ℕ} {op₀ : FixOp} {x₀ : V} {body₀ : Formula P V}
    (hstep : EvalStep M env φ (seq n) (seq (n + 1)))
    (hprev : (seq n).formula ∈ (Formula.fixOp op₀ x₀ body₀).subformulas)
    (hnext : (seq (n + 1)).formula = Formula.fixOp op₀ x₀ body₀) :
    RegeneratedAt M env φ seq n (Formula.fixOp op₀ x₀ body₀) := by
  have hnext_main : ∃ w r, seq (n + 1) = .main w (Formula.fixOp op₀ x₀ body₀) r := by
    cases h : seq (n + 1) with
    | main w ψ r => rw [h] at hnext; exact ⟨w, r, by simpa using hnext⟩
    | diaAux v ψ r | boxAux v ψ r | impAux v ψ _ r =>
        rw [h] at hnext; cases op₀ <;> cases hnext
  rcases hnext_main with ⟨w, r', hseq_next⟩
  have hnreg : ∃ v r op x body, seq n = .main v (.var x) r ∧
      seq (n + 1) = .main v (Formula.fixOp op x body) r := by
    by_contra hnot
    have hlt := posMeasure_strict_of_not_regen hstep hnot
    have hle₁ := posMeasure_le_two_mul_formula_size (seq n)
    have hle₂ := Formula.size_le_of_mem_subformulas hprev
    have hm : posMeasure (seq (n + 1)) = 2 * (Formula.fixOp op₀ x₀ body₀).size := by
      rw [hseq_next]; rfl
    omega
  rcases hnreg with ⟨v, r, op, x, body, hsn, hsnext⟩
  rw [hsnext] at hseq_next
  have hinj := Position.main.inj hseq_next
  rcases Formula.fixOp_inj.mp hinj.2.1 with ⟨rfl, rfl, rfl⟩
  exact ⟨v, r, op, x, body, rfl, hsn, hsnext, hstep⟩

end GameRunAPI

end Papers.arxiv_2308_16697
