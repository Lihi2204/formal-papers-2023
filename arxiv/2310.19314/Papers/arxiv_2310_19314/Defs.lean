module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Infinite Two-Person Win-Lose Games: Core Definitions and Basic Properties

This module formalizes the foundational definitions and basic structural properties of infinite
two-person win-lose games from Sections 1 and 2 of Ron Holzman, *"The minimax property in infinite
two-person win-lose games"* (`arXiv:2310.19314v1`).

## Main declarations

- `WinLoseGame.Arxiv231019314.Game`: two-person win-lose game $G = (S, T, \pi)$ with payoff
  $\pi : S \times T \to \{0, 1\}$.
- `WinLoseGame.Arxiv231019314.Game.IsCountable`: countability predicate $|S| = |T| = \aleph_0$.
- `WinLoseGame.Arxiv231019314.Game.dual`: dual game $G^{\mathrm{dual}} = (T, S, 1 - \pi)$
  interchanging the roles of players 1 and 2.
- `WinLoseGame.Arxiv231019314.Game.mixedPayoffENN` /
  `WinLoseGame.Arxiv231019314.Game.mixedPayoff`: expected payoff
  $\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ under countably supported mixed strategies.
- `WinLoseGame.Arxiv231019314.Game.lowerValue`, `WinLoseGame.Arxiv231019314.Game.upperValue`,
  `WinLoseGame.Arxiv231019314.Game.HasMinimaxProperty`: maximin value, minimax value, and the
  minimax property.
- `WinLoseGame.Arxiv231019314.largerNumberGame`: the larger number game (LNG) on
  $\mathbb{N} \times \mathbb{N}$ and proof that it fails the minimax property.
- `WinLoseGame.Arxiv231019314.Game.subgame`, `WinLoseGame.Arxiv231019314.Game.IsTotallyMinimax`,
  `WinLoseGame.Arxiv231019314.Game.Iso`, `WinLoseGame.Arxiv231019314.Game.IsLNGFree`: subgames,
  total minimax property, game isomorphism, and LNG-freeness.
- `WinLoseGame.Arxiv231019314.Game.rowWinSet`, `WinLoseGame.Arxiv231019314.Game.rowWinFamily`,
  `WinLoseGame.Arxiv231019314.Game.rowWinDownFamily`,
  `WinLoseGame.Arxiv231019314.Game.colLoseSet`, `WinLoseGame.Arxiv231019314.Game.colLoseFamily`,
  `WinLoseGame.Arxiv231019314.Game.colLoseDownFamily`,
  `WinLoseGame.Arxiv231019314.IsAscendingUnionClosed`: row-win and column-loss set families,
  downward closures, and ascending-union closure.

## Source correspondence

- `\label{def:11}`: `WinLoseGame.Arxiv231019314.Game`,
  `WinLoseGame.Arxiv231019314.Game.IsCountable`.
- `\label{def:12}`: `WinLoseGame.Arxiv231019314.Game.lowerValue`,
  `WinLoseGame.Arxiv231019314.Game.upperValue`,
  `WinLoseGame.Arxiv231019314.Game.HasMinimaxProperty`.
- `\label{ex:13}`: `WinLoseGame.Arxiv231019314.largerNumberGame`,
  `WinLoseGame.Arxiv231019314.largerNumberGame_lowerValue`,
  `WinLoseGame.Arxiv231019314.largerNumberGame_upperValue`,
  `WinLoseGame.Arxiv231019314.not_largerNumberGame_hasMinimaxProperty`.
- `\label{def:14}`: `WinLoseGame.Arxiv231019314.Game.subgame`,
  `WinLoseGame.Arxiv231019314.Game.IsTotallyMinimax`.
- `\label{def:21}`: `WinLoseGame.Arxiv231019314.IsAscendingUnionClosed`.
- `\label{def:28}`: `WinLoseGame.Arxiv231019314.Game.Iso`,
  `WinLoseGame.Arxiv231019314.Game.IsLNGFree`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal

namespace WinLoseGame.Arxiv231019314

/-! ### 1. Win-lose games and countability -/

/-- A two-person win-lose game $G = (S, T, \pi)$ with pure strategy sets $S, T$ and payoff
$\pi : S \times T \to \{0, 1\}$, where $1$ denotes a win for player 1 and $0$ denotes a win
for player 2. -/
@[ext]
structure Game (S T : Type*) where
  /-- The win-lose payoff function $\pi : S \times T \to \{0, 1\}$. -/
  payoff : S → T → Fin 2

section BasicGame

variable {S T : Type*}

/-- A game $G = (S, T, \pi)$ is *countable* if $|S| = |T| = \aleph_0$. -/
def Game.IsCountable (_G : Game S T) : Prop :=
  #S = ℵ₀ ∧ #T = ℵ₀

/-- Definitional unfolding of `Game.IsCountable`. -/
lemma Game.isCountable_def (G : Game S T) : G.IsCountable = (#S = ℵ₀ ∧ #T = ℵ₀) := rfl

/-- Characterization of `Game.IsCountable` via `Countable` and `Infinite`. -/
theorem Game.isCountable_iff_countable_and_infinite (G : Game S T) :
    G.IsCountable ↔ (Countable S ∧ Infinite S) ∧ (Countable T ∧ Infinite T) := by
  rw [Game.isCountable_def, ← Cardinal.denumerable_iff, ← Cardinal.denumerable_iff,
    nonempty_denumerable_iff, nonempty_denumerable_iff]

/-- Characterization of `Game.IsCountable` via bijections with $\mathbb{N}$. -/
theorem Game.isCountable_iff_equiv_nat (G : Game S T) :
    G.IsCountable ↔ Nonempty (S ≃ ℕ) ∧ Nonempty (T ≃ ℕ) := by
  rw [Game.isCountable_def]
  constructor
  · rintro ⟨hS, hT⟩
    obtain ⟨dS⟩ := Cardinal.denumerable_iff.mpr hS
    obtain ⟨dT⟩ := Cardinal.denumerable_iff.mpr hT
    exact ⟨⟨@Denumerable.eqv S dS⟩, ⟨@Denumerable.eqv T dT⟩⟩
  · rintro ⟨⟨eS⟩, ⟨eT⟩⟩
    have : Countable S := Countable.of_equiv ℕ eS.symm
    have : Infinite S := Infinite.of_injective eS.symm eS.symm.injective
    have : Countable T := Countable.of_equiv ℕ eT.symm
    have : Infinite T := Infinite.of_injective eT.symm eT.symm.injective
    exact ⟨Cardinal.mk_eq_aleph0 S, Cardinal.mk_eq_aleph0 T⟩

/-- The dual game $G^{\mathrm{dual}} = (T, S, 1 - \pi)$ obtained by interchanging the roles of
players 1 and 2. -/
def Game.dual (G : Game S T) : Game T S where
  payoff t s := 1 - G.payoff s t

/-- Payoff evaluation in the dual game. -/
@[simp]
theorem Game.dual_payoff (G : Game S T) (t : T) (s : S) :
    G.dual.payoff t s = 1 - G.payoff s t := rfl

/-- Taking the dual game twice recovers the original game. -/
@[simp]
theorem Game.dual_dual (G : Game S T) : G.dual.dual = G := by
  ext s t
  simp only [Game.dual_payoff]
  rcases h : G.payoff s t with ⟨val, hlt⟩
  interval_cases val <;> simp

/-- The subgame $G' = (S', T', \pi')$ obtained by restricting $G$ to subsets $S' \subseteq S$
and $T' \subseteq T$. -/
def Game.subgame (G : Game S T) (S' : Set S) (T' : Set T) : Game S' T' where
  payoff s t := G.payoff s.1 t.1

/-- Payoff evaluation in a subgame. -/
@[simp]
theorem Game.subgame_payoff (G : Game S T) (S' : Set S) (T' : Set T) (s : S') (t : T') :
    (G.subgame S' T').payoff s t = G.payoff s.1 t.1 := rfl

/-- An isomorphism between two win-lose games $G_1 = (S_1, T_1, \pi_1)$ and
$G_2 = (S_2, T_2, \pi_2)$ consists of bijections $S_1 \simeq S_2$ and $T_1 \simeq T_2$
preserving the payoff function. -/
@[ext]
structure Game.Iso {S₁ T₁ S₂ T₂ : Type*} (G₁ : Game S₁ T₁) (G₂ : Game S₂ T₂) where
  /-- Bijection between player 1's pure strategies. -/
  fstEquiv : S₁ ≃ S₂
  /-- Bijection between player 2's pure strategies. -/
  sndEquiv : T₁ ≃ T₂
  /-- Payoff preservation under the strategy bijections. -/
  map_payoff : ∀ s t, G₂.payoff (fstEquiv s) (sndEquiv t) = G₁.payoff s t

/-- Identity game isomorphism. -/
@[simps]
def Game.Iso.refl (G : Game S T) : Game.Iso G G where
  fstEquiv := Equiv.refl S
  sndEquiv := Equiv.refl T
  map_payoff _ _ := rfl

/-- Inverse of a game isomorphism. -/
@[simps]
def Game.Iso.symm {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) : Game.Iso G₂ G₁ where
  fstEquiv := e.fstEquiv.symm
  sndEquiv := e.sndEquiv.symm
  map_payoff s t := by
    simpa using (e.map_payoff (e.fstEquiv.symm s) (e.sndEquiv.symm t)).symm

/-- Composition of game isomorphisms. -/
@[simps]
def Game.Iso.trans {S₁ T₁ S₂ T₂ S₃ T₃ : Type*}
    {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} {G₃ : Game S₃ T₃}
    (e₁ : Game.Iso G₁ G₂) (e₂ : Game.Iso G₂ G₃) : Game.Iso G₁ G₃ where
  fstEquiv := e₁.fstEquiv.trans e₂.fstEquiv
  sndEquiv := e₁.sndEquiv.trans e₂.sndEquiv
  map_payoff s t := by
    simp [e₂.map_payoff, e₁.map_payoff]

end BasicGame

/-! ### 2. Mixed strategies and expected payoff -/

section MixedPayoff

variable {S T : Type*}

private lemma finTwo_cast_le_one (x : Fin 2) : ((x.val : ℝ≥0∞)) ≤ 1 := by
  fin_cases x <;> simp

private lemma finTwo_cast_add_dual (x : Fin 2) :
    ((x.val : ℝ≥0∞)) + (((1 - x).val : ℝ≥0∞)) = 1 := by
  fin_cases x <;> simp

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Extended-nonnegative-real expected winning probability of player 1 under mixed strategies
$\mathbf{p} \in \Delta(S)$ and $\mathbf{q} \in \Delta(T)$. -/
noncomputable def Game.mixedPayoffENN (G : Game S T) (p : PMF S) (q : PMF T) : ℝ≥0∞ :=
  ∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞)

/-- Definitional unfolding of `Game.mixedPayoffENN`. -/
lemma Game.mixedPayoffENN_def (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞) := rfl

/-- Expected payoff $\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) \in [0, 1]$ to player 1 under
mixed strategies $\mathbf{p} \in \Delta(S)$ and $\mathbf{q} \in \Delta(T)$. -/
noncomputable def Game.mixedPayoff (G : Game S T) (p : PMF S) (q : PMF T) : ℝ :=
  (G.mixedPayoffENN p q).toReal

/-- Definitional unfolding of `Game.mixedPayoff`. -/
lemma Game.mixedPayoff_def (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = (G.mixedPayoffENN p q).toReal := rfl

/-- The extended expected payoff is bounded above by $1$. -/
theorem Game.mixedPayoffENN_le_one (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q ≤ 1 := by
  rw [Game.mixedPayoffENN_def]
  calc
    (∑' s : S, ∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞))
      ≤ ∑' s : S, ∑' t : T, p s * q t * 1 :=
        tsum_le_tsum fun s ↦ tsum_le_tsum fun t ↦ mul_le_mul_right (finTwo_cast_le_one _) _
    _ = ∑' s : S, p s * (∑' t : T, q t) := by
        refine tsum_congr fun s ↦ ?_
        simp only [mul_one, ENNReal.tsum_mul_left]
    _ = 1 := by
        simp

/-- The extended expected payoff is finite. -/
theorem Game.mixedPayoffENN_ne_top (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q ≠ ∞ :=
  ((G.mixedPayoffENN_le_one p q).trans_lt ENNReal.one_lt_top).ne

/-- Expected payoff is nonnegative. -/
theorem Game.mixedPayoff_nonneg (G : Game S T) (p : PMF S) (q : PMF T) :
    0 ≤ G.mixedPayoff p q :=
  ENNReal.toReal_nonneg

/-- Expected payoff is at most $1$. -/
theorem Game.mixedPayoff_le_one (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q ≤ 1 := by
  rw [Game.mixedPayoff_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (G.mixedPayoffENN_le_one p q)

/-- Duality identity for extended expected payoffs:
$\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q}) +
\pi_{\mathrm{dual}}^{\mathrm{mix}}(\mathbf{q}, \mathbf{p}) = 1$. -/
theorem Game.mixedPayoffENN_add_dual (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q + G.dual.mixedPayoffENN q p = 1 := by
  rw [Game.mixedPayoffENN_def, Game.mixedPayoffENN_def]
  have hcomm :
      (∑' t : T, ∑' s : S, q t * p s * ((G.dual.payoff t s).val : ℝ≥0∞)) =
        ∑' s : S, ∑' t : T, p s * q t * (((1 - G.payoff s t).val : ℝ≥0∞)) := by
    rw [tsum_comm]
    refine tsum_congr fun s ↦ tsum_congr fun t ↦ ?_
    simp [mul_comm]
  rw [hcomm, ← tsum_add]
  have hinner :
      (∑' s : S,
        ((∑' t : T, p s * q t * ((G.payoff s t).val : ℝ≥0∞)) +
          ∑' t : T, p s * q t * (((1 - G.payoff s t).val : ℝ≥0∞)))) =
      ∑' s : S, p s * (∑' t : T, q t) := by
    refine tsum_congr fun s ↦ ?_
    rw [← tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    rw [← mul_add, finTwo_cast_add_dual, mul_one]
  rw [hinner]
  simp

/-- Duality identity for real-valued expected payoffs:
$\pi_{\mathrm{dual}}^{\mathrm{mix}}(\mathbf{q}, \mathbf{p})
= 1 - \pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$. -/
theorem Game.dual_mixedPayoff (G : Game S T) (p : PMF S) (q : PMF T) :
    G.dual.mixedPayoff q p = 1 - G.mixedPayoff p q := by
  have h := congrArg ENNReal.toReal (G.mixedPayoffENN_add_dual p q)
  rw [ENNReal.toReal_add (G.mixedPayoffENN_ne_top p q) (G.dual.mixedPayoffENN_ne_top q p),
    ENNReal.toReal_one] at h
  rw [Game.mixedPayoff_def, Game.mixedPayoff_def]
  linarith

/-- Extended expected payoff when player 1 plays a pure strategy $s \in S$. -/
@[simp]
theorem Game.mixedPayoffENN_pure_left (G : Game S T) (s : S) (q : PMF T) :
    G.mixedPayoffENN (pure s) q = ∑' t : T, q t * ((G.payoff s t).val : ℝ≥0∞) := by
  rw [Game.mixedPayoffENN_def, tsum_eq_single s]
  · change ∑' t : T, PMF.pure s s * q t * ((G.payoff s t).val : ℝ≥0∞) = _
    simp [PMF.pure_apply]
  · intro s' hs'
    change ∑' t : T, PMF.pure s s' * q t * ((G.payoff s' t).val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, hs']

/-- Extended expected payoff when player 2 plays a pure strategy $t \in T$. -/
@[simp]
theorem Game.mixedPayoffENN_pure_right (G : Game S T) (p : PMF S) (t : T) :
    G.mixedPayoffENN p (pure t) = ∑' s : S, p s * ((G.payoff s t).val : ℝ≥0∞) := by
  rw [Game.mixedPayoffENN_def]
  refine tsum_congr fun s ↦ ?_
  rw [tsum_eq_single t]
  · change p s * PMF.pure t t * ((G.payoff s t).val : ℝ≥0∞) = _
    simp [PMF.pure_apply]
  · intro t' ht'
    change p s * PMF.pure t t' * ((G.payoff s t').val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, ht']

/-- Expected payoff on a pair of pure strategies. -/
@[simp]
theorem Game.mixedPayoff_pure_pure (G : Game S T) (s : S) (t : T) :
    G.mixedPayoff (pure s) (pure t) = ((G.payoff s t).val : ℝ) := by
  rw [Game.mixedPayoff_def, Game.mixedPayoffENN_pure_left, tsum_eq_single t]
  · change (PMF.pure t t * ((G.payoff s t).val : ℝ≥0∞)).toReal = _
    simp [PMF.pure_apply]
  · intro t' ht'
    change PMF.pure t t' * ((G.payoff s t').val : ℝ≥0∞) = 0
    simp [PMF.pure_apply, ht']

/-- Extended expected payoff expands linearly in player 1's mixed strategy. -/
theorem Game.mixedPayoffENN_eq_tsum_left (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' s : S, p s * G.mixedPayoffENN (pure s) q := by
  rw [Game.mixedPayoffENN_def]
  refine tsum_congr fun s ↦ ?_
  rw [Game.mixedPayoffENN_pure_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  ring

/-- Extended expected payoff expands linearly in player 2's mixed strategy. -/
theorem Game.mixedPayoffENN_eq_tsum_right (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoffENN p q = ∑' t : T, q t * G.mixedPayoffENN p (pure t) := by
  rw [Game.mixedPayoffENN_def, tsum_comm]
  refine tsum_congr fun t ↦ ?_
  rw [Game.mixedPayoffENN_pure_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  ring

/-- Real-valued expected payoff expands linearly in player 1's mixed strategy. -/
theorem Game.mixedPayoff_eq_tsum_left (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_eq_tsum_left, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun s ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro s
    exact ENNReal.mul_ne_top (p.apply_ne_top s) (G.mixedPayoffENN_ne_top (pure s) q)

/-- Real-valued expected payoff expands linearly in player 2's mixed strategy. -/
theorem Game.mixedPayoff_eq_tsum_right (G : Game S T) (p : PMF S) (q : PMF T) :
    G.mixedPayoff p q = ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_eq_tsum_right, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun t ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro t
    exact ENNReal.mul_ne_top (q.apply_ne_top t) (G.mixedPayoffENN_ne_top p (pure t))

/-- Real-valued expected payoff against a pure strategy $t \in T$. -/
theorem Game.mixedPayoff_pure_right (G : Game S T) (p : PMF S) (t : T) :
    G.mixedPayoff p (pure t) = ∑' s : S, (p s).toReal * ((G.payoff s t).val : ℝ) := by
  rw [G.mixedPayoff_eq_tsum_left p (pure t)]
  refine tsum_congr fun s ↦ ?_
  rw [G.mixedPayoff_pure_pure]

/-- Real-valued expected payoff of a pure strategy $s \in S$. -/
theorem Game.mixedPayoff_pure_left (G : Game S T) (s : S) (q : PMF T) :
    G.mixedPayoff (pure s) q = ∑' t : T, (q t).toReal * ((G.payoff s t).val : ℝ) := by
  rw [G.mixedPayoff_eq_tsum_right (pure s) q]
  refine tsum_congr fun t ↦ ?_
  rw [G.mixedPayoff_pure_pure]

/-- Monadic bind identity for extended expected payoff in player 1's strategy. -/
theorem Game.mixedPayoffENN_bind_left {α : Type*} (G : Game S T) (μ : PMF α) (f : α → PMF S)
    (q : PMF T) :
    G.mixedPayoffENN (μ.bind f) q = ∑' a : α, μ a * G.mixedPayoffENN (f a) q := by
  rw [Game.mixedPayoffENN_eq_tsum_left]
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [G.mixedPayoffENN_eq_tsum_left (f a) q, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  ring

/-- Monadic bind identity for real-valued expected payoff in player 1's strategy. -/
theorem Game.mixedPayoff_bind_left {α : Type*} (G : Game S T) (μ : PMF α) (f : α → PMF S)
    (q : PMF T) :
    G.mixedPayoff (μ.bind f) q = ∑' a : α, (μ a).toReal * G.mixedPayoff (f a) q := by
  rw [Game.mixedPayoff_def, G.mixedPayoffENN_bind_left, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun a ↦ ?_
    rw [ENNReal.toReal_mul, Game.mixedPayoff_def]
  · intro a
    exact ENNReal.mul_ne_top (μ.apply_ne_top a) (G.mixedPayoffENN_ne_top (f a) q)

/-- Functorial pushforward identity for expected payoff in player 1's strategy. -/
@[simp]
theorem Game.mixedPayoff_map_left {α : Type*} (G : Game S T) (f : α → S) (μ : PMF α)
    (q : PMF T) :
    G.mixedPayoff (μ.map f) q = ∑' a : α, (μ a).toReal * G.mixedPayoff (pure (f a)) q := by
  change G.mixedPayoff (μ.bind (pure ∘ f)) q = _
  rw [G.mixedPayoff_bind_left]
  rfl

/-- Functorial pushforward identity for expected payoff in player 2's strategy. -/
@[simp]
theorem Game.mixedPayoff_map_right {β : Type*} (G : Game S T) (p : PMF S) (g : β → T)
    (ν : PMF β) :
    G.mixedPayoff p (ν.map g) = ∑' b : β, (ν b).toReal * G.mixedPayoff p (pure (g b)) := by
  have h1 : G.mixedPayoff p (ν.map g) = 1 - G.dual.mixedPayoff (ν.map g) p := by
    rw [G.dual_mixedPayoff]
    ring
  rw [h1, G.dual.mixedPayoff_map_left]
  have hsum : Summable fun b : β ↦ (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p := by
    refine Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (G.dual.mixedPayoff_nonneg _ _))
      (fun b ↦ ?_) (pmf_summable_toReal ν)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.dual.mixedPayoff_le_one _ _)
  have hsum2 : Summable fun b : β ↦ (ν b).toReal * G.mixedPayoff p (pure (g b)) := by
    refine Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg _ _))
      (fun b ↦ ?_) (pmf_summable_toReal ν)
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one _ _)
  have htot :
      (∑' b : β, (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p) +
        (∑' b : β, (ν b).toReal * G.mixedPayoff p (pure (g b))) = 1 := by
    rw [← Summable.tsum_add hsum hsum2]
    have hpt :
        ∀ b : β,
          (ν b).toReal * G.dual.mixedPayoff (pure (g b)) p +
            (ν b).toReal * G.mixedPayoff p (pure (g b)) = (ν b).toReal := by
      intro b
      rw [G.dual_mixedPayoff]
      ring
    simp_rw [hpt, pmf_tsum_toReal]
  linarith

/-- Expected payoff in a subgame agrees with expected payoff of the pushed-forward strategies. -/
theorem Game.subgame_mixedPayoff (G : Game S T) (S' : Set S) (T' : Set T)
    (p : PMF S') (q : PMF T') :
    (G.subgame S' T').mixedPayoff p q = G.mixedPayoff (p.map Subtype.val) (q.map Subtype.val) := by
  rw [(G.subgame S' T').mixedPayoff_eq_tsum_left, G.mixedPayoff_map_left]
  refine tsum_congr fun s ↦ ?_
  congr 1
  rw [(G.subgame S' T').mixedPayoff_eq_tsum_right, G.mixedPayoff_map_right]
  refine tsum_congr fun t ↦ ?_
  simp

/-- Expected payoff is invariant under game isomorphisms. -/
theorem Game.Iso.mixedPayoff_eq {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) (p : PMF S₁) (q : PMF T₁) :
    G₂.mixedPayoff (p.map e.fstEquiv) (q.map e.sndEquiv) = G₁.mixedPayoff p q := by
  rw [G₂.mixedPayoff_map_left, G₁.mixedPayoff_eq_tsum_left]
  refine tsum_congr fun s ↦ ?_
  congr 1
  rw [G₂.mixedPayoff_map_right, G₁.mixedPayoff_eq_tsum_right]
  refine tsum_congr fun t ↦ ?_
  simp [e.map_payoff]

end MixedPayoff

/-! ### 3. Minimax property, larger number game, and total minimax -/

section MinimaxProperty

variable {S T : Type*}

/-- The maximin (lower) value $\sup_{\mathbf{p} \in \Delta(S)} \inf_{\mathbf{q} \in \Delta(T)}
\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ of a game $G$. -/
noncomputable def Game.lowerValue (G : Game S T) : ℝ :=
  sSup (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q))

/-- Definitional unfolding of `Game.lowerValue`. -/
lemma Game.lowerValue_def (G : Game S T) :
    G.lowerValue =
      sSup (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := rfl

/-- The minimax (upper) value $\inf_{\mathbf{q} \in \Delta(T)} \sup_{\mathbf{p} \in \Delta(S)}
\pi^{\mathrm{mix}}(\mathbf{p}, \mathbf{q})$ of a game $G$. -/
noncomputable def Game.upperValue (G : Game S T) : ℝ :=
  sInf (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q))

/-- Definitional unfolding of `Game.upperValue`. -/
lemma Game.upperValue_def (G : Game S T) :
    G.upperValue =
      sInf (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := rfl

/-- A game $G = (S, T, \pi)$ satisfies the *minimax property* if its lower and upper values
coincide. -/
def Game.HasMinimaxProperty (G : Game S T) : Prop :=
  G.lowerValue = G.upperValue

/-- Definitional unfolding of `Game.HasMinimaxProperty`. -/
lemma Game.hasMinimaxProperty_def (G : Game S T) :
    G.HasMinimaxProperty = (G.lowerValue = G.upperValue) := rfl

private lemma bddBelow_range_mixedPayoff_right (G : Game S T) (p : PMF S) :
    BddBelow (Set.range fun q : PMF T ↦ G.mixedPayoff p q) :=
  ⟨0, by rintro _ ⟨q, rfl⟩; exact G.mixedPayoff_nonneg p q⟩

private lemma bddAbove_range_mixedPayoff_left (G : Game S T) (q : PMF T) :
    BddAbove (Set.range fun p : PMF S ↦ G.mixedPayoff p q) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact G.mixedPayoff_le_one p q⟩

/-- Taking the infimum over mixed strategies of player 2 gives the same value as taking the
infimum over pure strategies of player 2. -/
theorem Game.sInf_mixedPayoff_eq_pure [Nonempty T] (G : Game S T) (p : PMF S) :
    sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q) =
      sInf (Set.range fun t : T ↦ G.mixedPayoff p (pure t)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨pure t, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    set m := sInf (Set.range fun t : T ↦ G.mixedPayoff p (pure t))
    have hm_bdd : BddBelow (Set.range fun t : T ↦ G.mixedPayoff p (pure t)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact G.mixedPayoff_nonneg p (pure t)⟩
    have hpt : ∀ t : T, (q t).toReal * m ≤ (q t).toReal * G.mixedPayoff p (pure t) := fun t ↦
      mul_le_mul_of_nonneg_left (csInf_le hm_bdd ⟨t, rfl⟩) ENNReal.toReal_nonneg
    have hsum1 : Summable fun t : T ↦ (q t).toReal * m :=
      (pmf_summable_toReal q).mul_right m
    have hsum2 : Summable fun t : T ↦ (q t).toReal * G.mixedPayoff p (pure t) := by
      refine Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg p (pure t)))
        (fun t ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one p (pure t)))
        (pmf_summable_toReal q)
    rw [G.mixedPayoff_eq_tsum_right p q]
    calc
      m = (∑' t : T, (q t).toReal) * m := by rw [pmf_tsum_toReal, one_mul]
      _ = ∑' t : T, (q t).toReal * m := (Summable.tsum_mul_right m (pmf_summable_toReal q)).symm
      _ ≤ ∑' t : T, (q t).toReal * G.mixedPayoff p (pure t) := Summable.tsum_le_tsum hpt hsum1 hsum2

/-- Taking the supremum over mixed strategies of player 1 gives the same value as taking the
supremum over pure strategies of player 1. -/
theorem Game.sSup_mixedPayoff_eq_pure [Nonempty S] (G : Game S T) (q : PMF T) :
    sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) =
      sSup (Set.range fun s : S ↦ G.mixedPayoff (pure s) q) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    dsimp only
    set M := sSup (Set.range fun s : S ↦ G.mixedPayoff (pure s) q)
    have hM_bdd : BddAbove (Set.range fun s : S ↦ G.mixedPayoff (pure s) q) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact G.mixedPayoff_le_one (pure s) q⟩
    have hpt : ∀ s : S, (p s).toReal * G.mixedPayoff (pure s) q ≤ (p s).toReal * M := fun s ↦
      mul_le_mul_of_nonneg_left (le_csSup hM_bdd ⟨s, rfl⟩) ENNReal.toReal_nonneg
    have hsum1 : Summable fun s : S ↦ (p s).toReal * G.mixedPayoff (pure s) q := by
      refine Summable.of_nonneg_of_le
        (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (G.mixedPayoff_nonneg (pure s) q))
        (fun s ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (G.mixedPayoff_le_one (pure s) q))
        (pmf_summable_toReal p)
    have hsum2 : Summable fun s : S ↦ (p s).toReal * M :=
      (pmf_summable_toReal p).mul_right M
    rw [G.mixedPayoff_eq_tsum_left p q]
    calc
      ∑' s : S, (p s).toReal * G.mixedPayoff (pure s) q
        ≤ ∑' s : S, (p s).toReal * M := Summable.tsum_le_tsum hpt hsum1 hsum2
      _ = (∑' s : S, (p s).toReal) * M := Summable.tsum_mul_right M (pmf_summable_toReal p)
      _ = M := by rw [pmf_tsum_toReal, one_mul]
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨pure s, rfl⟩

section NonemptyStrategies

variable [Nonempty S] [Nonempty T]

omit [Nonempty S] in
private lemma bddAbove_range_inf (G : Game S T) :
    BddAbove (Set.range fun p : PMF S ↦ sInf (Set.range fun q : PMF T ↦ G.mixedPayoff p q)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨pure (Classical.arbitrary T), rfl⟩).trans
    (G.mixedPayoff_le_one _ _)

omit [Nonempty T] in
private lemma bddBelow_range_sup (G : Game S T) :
    BddBelow (Set.range fun q : PMF T ↦ sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact (G.mixedPayoff_nonneg _ _).trans
    (le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨pure (Classical.arbitrary S), rfl⟩)

/-- Weak minimax inequality: for every game with nonempty strategy sets, the lower value is at
most the upper value. -/
theorem Game.lowerValue_le_upperValue (G : Game S T) :
    G.lowerValue ≤ G.upperValue := by
  rw [Game.lowerValue_def, Game.upperValue_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  exact (csInf_le (bddBelow_range_mixedPayoff_right G p) ⟨q, rfl⟩).trans
    (le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨p, rfl⟩)

/-- Lower value is nonnegative. -/
theorem Game.lowerValue_nonneg (G : Game S T) : 0 ≤ G.lowerValue := by
  rw [Game.lowerValue_def]
  refine le_csSup_of_le (bddAbove_range_inf G) ⟨pure (Classical.arbitrary S), rfl⟩ ?_
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  exact G.mixedPayoff_nonneg _ q

/-- Upper value is at most $1$. -/
theorem Game.upperValue_le_one (G : Game S T) : G.upperValue ≤ 1 := by
  rw [Game.upperValue_def]
  refine csInf_le_of_le (bddBelow_range_sup G) ⟨pure (Classical.arbitrary T), rfl⟩ ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact G.mixedPayoff_le_one p _

/-- Lower value is at most $1$. -/
theorem Game.lowerValue_le_one (G : Game S T) : G.lowerValue ≤ 1 :=
  G.lowerValue_le_upperValue.trans G.upperValue_le_one

/-- Upper value is nonnegative. -/
theorem Game.upperValue_nonneg (G : Game S T) : 0 ≤ G.upperValue :=
  G.lowerValue_nonneg.trans G.lowerValue_le_upperValue

/-- Lower value of the dual game equals $1$ minus the upper value of $G$. -/
theorem Game.dual_lowerValue (G : Game S T) :
    G.dual.lowerValue = 1 - G.upperValue := by
  rw [Game.lowerValue_def, Game.upperValue_def]
  have h1 : ∀ q : PMF T,
      sInf (Set.range fun p : PMF S ↦ G.dual.mixedPayoff q p) =
        1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) := by
    intro q
    refine le_antisymm ?_ ?_
    · rw [le_sub_comm]
      refine csSup_le (Set.range_nonempty (fun p : PMF S ↦ G.mixedPayoff p q)) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      have hle := csInf_le (bddBelow_range_mixedPayoff_right G.dual q) ⟨p, rfl⟩
      dsimp only at hle
      rw [G.dual_mixedPayoff] at hle
      linarith
    · refine le_csInf (Set.range_nonempty (fun p : PMF S ↦ G.dual.mixedPayoff q p)) ?_
      rintro _ ⟨p, rfl⟩
      dsimp only
      rw [G.dual_mixedPayoff]
      linarith [le_csSup (bddAbove_range_mixedPayoff_left G q) ⟨p, rfl⟩]
  simp_rw [h1]
  have hne : (Set.range fun q : PMF T ↦
      1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)).Nonempty :=
    Set.range_nonempty _
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    linarith [csInf_le (bddBelow_range_sup G) ⟨q, rfl⟩]
  · rw [sub_le_comm]
    refine le_csInf (Set.range_nonempty (fun q : PMF T ↦
      sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q))) ?_
    rintro _ ⟨q, rfl⟩
    dsimp only
    have hle : 1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q) ≤
        sSup (Set.range fun q : PMF T ↦
          1 - sSup (Set.range fun p : PMF S ↦ G.mixedPayoff p q)) := by
      refine le_csSup ?_ ⟨q, rfl⟩
      refine ⟨1, ?_⟩
      rintro _ ⟨q', rfl⟩
      have := le_csSup (bddAbove_range_mixedPayoff_left G q')
        ⟨pure (Classical.arbitrary S), rfl⟩
      have := G.mixedPayoff_nonneg (pure (Classical.arbitrary S)) q'
      linarith
    linarith

/-- Upper value of the dual game equals $1$ minus the lower value of $G$. -/
theorem Game.dual_upperValue (G : Game S T) :
    G.dual.upperValue = 1 - G.lowerValue := by
  have h := G.dual.dual_lowerValue
  rw [G.dual_dual] at h
  linarith

/-- A game satisfies the minimax property if and only if its dual game does. -/
theorem Game.hasMinimaxProperty_dual_iff (G : Game S T) :
    G.dual.HasMinimaxProperty ↔ G.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, Game.hasMinimaxProperty_def,
    G.dual_lowerValue, G.dual_upperValue]
  constructor <;> intro h <;> linarith

/-- Game isomorphism preserves lower values. -/
theorem Game.Iso.lowerValue_eq {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.lowerValue = G₁.lowerValue := by
  have hinner : ∀ p : PMF S₁,
      sInf (Set.range fun q₂ : PMF T₂ ↦ G₂.mixedPayoff (p.map e.fstEquiv) q₂) =
        sInf (Set.range fun q₁ : PMF T₁ ↦ G₁.mixedPayoff p q₁) := by
    intro p
    refine le_antisymm ?_ ?_
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q₁, rfl⟩
      dsimp only
      rw [← e.mixedPayoff_eq p q₁]
      exact csInf_le (bddBelow_range_mixedPayoff_right G₂ _) ⟨q₁.map e.sndEquiv, rfl⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨q₂, rfl⟩
      dsimp only
      have hq : (q₂.map e.sndEquiv.symm).map e.sndEquiv = q₂ := by
        rw [PMF.map_comp]
        ext t
        simp
      have heq := e.mixedPayoff_eq p (q₂.map e.sndEquiv.symm)
      rw [hq] at heq
      rw [heq]
      exact csInf_le (bddBelow_range_mixedPayoff_right G₁ p) ⟨q₂.map e.sndEquiv.symm, rfl⟩
  rw [Game.lowerValue_def, Game.lowerValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p₂, rfl⟩
    dsimp only
    have hp : (p₂.map e.fstEquiv.symm).map e.fstEquiv = p₂ := by
      rw [PMF.map_comp]
      ext s
      simp
    rw [← hp, hinner]
    exact le_csSup (bddAbove_range_inf G₁) ⟨p₂.map e.fstEquiv.symm, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p₁, rfl⟩
    dsimp only
    rw [← hinner p₁]
    exact le_csSup (bddAbove_range_inf G₂) ⟨p₁.map e.fstEquiv, rfl⟩

/-- Game isomorphism preserves upper values. -/
theorem Game.Iso.upperValue_eq {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.upperValue = G₁.upperValue := by
  have edual : Game.Iso G₁.dual G₂.dual :=
    { fstEquiv := e.sndEquiv
      sndEquiv := e.fstEquiv
      map_payoff := fun t s ↦ by simp [e.map_payoff] }
  have h := edual.lowerValue_eq
  rw [G₁.dual_lowerValue, G₂.dual_lowerValue] at h
  linarith

/-- Game isomorphism preserves the minimax property. -/
theorem Game.Iso.hasMinimaxProperty_iff {S₁ T₁ S₂ T₂ : Type*} [Nonempty S₁] [Nonempty T₁]
    [Nonempty S₂] [Nonempty T₂] {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂} (e : Game.Iso G₁ G₂) :
    G₂.HasMinimaxProperty ↔ G₁.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, Game.hasMinimaxProperty_def, e.lowerValue_eq, e.upperValue_eq]

end NonemptyStrategies

/-! ### 4. The Larger Number Game (Example 1.3), total minimax, and LNG-freeness -/

/-- The *larger number game (LNG)* on $\mathbb{N} \times \mathbb{N}$: player 1 wins if and only if
$s \ge t$. -/
def largerNumberGame : Game ℕ ℕ where
  payoff s t := if t ≤ s then 1 else 0

/-- Payoff evaluation in the larger number game. -/
@[simp]
theorem largerNumberGame_payoff (s t : ℕ) :
    largerNumberGame.payoff s t = if t ≤ s then 1 else 0 := rfl

/-- The larger number game is countable (both strategy sets have cardinality $\aleph_0$). -/
theorem largerNumberGame_isCountable : largerNumberGame.IsCountable := by
  rw [Game.isCountable_iff_equiv_nat]
  exact ⟨⟨Equiv.refl ℕ⟩, ⟨Equiv.refl ℕ⟩⟩

/-- The lower value of the larger number game is $0$. -/
theorem largerNumberGame_lowerValue : largerNumberGame.lowerValue = 0 := by
  refine le_antisymm ?_ largerNumberGame.lowerValue_nonneg
  rw [Game.lowerValue_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hsum : HasSum (fun s : ℕ ↦ (p s).toReal) 1 := by
    rw [← pmf_tsum_toReal p]
    exact (pmf_summable_toReal p).hasSum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have htail : ∑' s : ℕ, (if N ≤ s then (p s).toReal else 0) < ε := by
    have hsplit :
        (∑ i ∈ Finset.range N, (p i).toReal) +
          (∑' s : ℕ, if N ≤ s then (p s).toReal else 0) = 1 := by
      have htot := pmf_tsum_toReal p
      rw [← htot, ← Summable.sum_add_tsum_nat_add N (pmf_summable_toReal p)]
      congr 1
      have hshift :
          (∑' s : ℕ, if N ≤ s then (p s).toReal else 0) =
            ∑' k : ℕ, if N ≤ k + N then (p (k + N)).toReal else 0 := by
        refine (Summable.sum_add_tsum_nat_add N ?_).symm.trans ?_
        · exact Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> positivity)
            (fun s ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
            (pmf_summable_toReal p)
        · rw [Finset.sum_eq_zero (fun i hi ↦ by simp [Finset.mem_range.mp hi]), zero_add]
      rw [hshift]
      refine tsum_congr fun k ↦ ?_
      simp
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hpay : largerNumberGame.mixedPayoff p (pure N) ≤
      ∑' s : ℕ, (if N ≤ s then (p s).toReal else 0) := by
    rw [largerNumberGame.mixedPayoff_pure_right]
    refine Summable.tsum_le_tsum (fun s ↦ ?_) ?_ ?_
    · simp only [largerNumberGame_payoff]
      split_ifs with hNs <;> simp
    · refine Summable.of_nonneg_of_le
        (fun s ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun s ↦ ?_) (pmf_summable_toReal p)
      have hle1 : ((largerNumberGame.payoff s N).val : ℝ) ≤ 1 := by
        simp only [largerNumberGame_payoff]
        split_ifs <;> norm_num
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
    · exact Summable.of_nonneg_of_le (fun s ↦ by split_ifs <;> positivity)
        (fun s ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg])
        (pmf_summable_toReal p)
  exact (csInf_le (bddBelow_range_mixedPayoff_right largerNumberGame p) ⟨pure N, rfl⟩).trans
    (hpay.trans htail.le)

/-- The upper value of the larger number game is $1$. -/
theorem largerNumberGame_upperValue : largerNumberGame.upperValue = 1 := by
  have hdual : Game.Iso largerNumberGame.dual (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) :=
    { fstEquiv := (Equiv.Set.univ ℕ).symm
      sndEquiv :=
        { toFun := fun s ↦ ⟨s + 1, Nat.succ_pos s⟩
          invFun := fun s ↦ s.1 - 1
          left_inv := fun s ↦ Nat.add_sub_cancel s 1
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext (Nat.sub_add_cancel hs) }
      map_payoff := fun t s ↦ by
        simp only [Game.subgame_payoff, Equiv.coe_fn_mk, largerNumberGame_payoff, Game.dual_payoff]
        by_cases h1 : s + 1 ≤ t
        · have h2 : ¬ (t ≤ s) := not_le.mpr (Nat.lt_of_succ_le h1)
          simp [h1, h2]
        · have h2 : t ≤ s := Nat.le_of_lt_succ (not_le.mp h1)
          simp [h1, h2] }
  have : Nonempty (Set.univ : Set ℕ) := ⟨⟨0, trivial⟩⟩
  have : Nonempty {s : ℕ | 1 ≤ s} := ⟨⟨1, (le_rfl : 1 ≤ 1)⟩⟩
  have hsub_val : (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).lowerValue = 0 := by
    refine le_antisymm ?_ (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).lowerValue_nonneg
    have hemb : ∀ p : PMF (Set.univ : Set ℕ),
        sInf (Set.range fun q : PMF {s : ℕ | 1 ≤ s} ↦
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}).mixedPayoff p q) ≤
          sInf (Set.range fun q : PMF ℕ ↦
            largerNumberGame.mixedPayoff (p.map Subtype.val) q) := by
      intro p
      rw [largerNumberGame.sInf_mixedPayoff_eq_pure (p.map Subtype.val)]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      dsimp only
      by_cases ht : 1 ≤ t
      · have hle := csInf_le (bddBelow_range_mixedPayoff_right
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) p) ⟨pure ⟨t, ht⟩, rfl⟩
        dsimp only at hle
        rw [Game.subgame_mixedPayoff] at hle
        change _ ≤ largerNumberGame.mixedPayoff (p.map Subtype.val)
          ((PMF.pure ⟨t, ht⟩).bind (pure ∘ Subtype.val)) at hle
        rwa [PMF.pure_bind] at hle
      · have ht0 : t = 0 := Nat.eq_zero_of_not_pos ht
        subst ht0
        have h1 : largerNumberGame.mixedPayoff (p.map Subtype.val) (pure 0) = 1 := by
          rw [largerNumberGame.mixedPayoff_pure_right]
          have hpt : ∀ s : ℕ, (p.map Subtype.val s).toReal *
              ((largerNumberGame.payoff s 0).val : ℝ) = (p.map Subtype.val s).toReal := by
            intro s
            simp
          simp_rw [hpt, pmf_tsum_toReal]
        rw [h1]
        exact (csInf_le (bddBelow_range_mixedPayoff_right
          (largerNumberGame.subgame Set.univ {s | 1 ≤ s}) p)
          ⟨pure ⟨1, (le_rfl : 1 ≤ 1)⟩, rfl⟩).trans
          ((largerNumberGame.subgame _ _).mixedPayoff_le_one _ _)
    rw [Game.lowerValue_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    refine (hemb p).trans ?_
    rw [← largerNumberGame_lowerValue, Game.lowerValue_def]
    exact le_csSup (bddAbove_range_inf largerNumberGame) ⟨p.map Subtype.val, rfl⟩
  have hdl : largerNumberGame.dual.lowerValue = 0 := by
    rw [← hdual.lowerValue_eq, hsub_val]
  rw [largerNumberGame.dual_lowerValue] at hdl
  linarith

/-- The larger number game violates the minimax property. -/
theorem not_largerNumberGame_hasMinimaxProperty : ¬ largerNumberGame.HasMinimaxProperty := by
  rw [Game.hasMinimaxProperty_def, largerNumberGame_lowerValue, largerNumberGame_upperValue]
  norm_num

/-- A game $G = (S, T, \pi)$ is *totally minimax* if every nonempty subgame $G' = (S', T', \pi')$
satisfies the minimax property. -/
def Game.IsTotallyMinimax (G : Game S T) : Prop :=
  ∀ (S' : Set S) (T' : Set T), S'.Nonempty → T'.Nonempty → (G.subgame S' T').HasMinimaxProperty

/-- Definitional unfolding of `Game.IsTotallyMinimax`. -/
lemma Game.isTotallyMinimax_def (G : Game S T) :
    G.IsTotallyMinimax =
      ∀ (S' : Set S) (T' : Set T), S'.Nonempty → T'.Nonempty →
        (G.subgame S' T').HasMinimaxProperty := rfl

/-- Every totally minimax game satisfies the minimax property. -/
theorem Game.IsTotallyMinimax.hasMinimaxProperty [Nonempty S] [Nonempty T] (G : Game S T)
    (h : G.IsTotallyMinimax) : G.HasMinimaxProperty := by
  have huniv : Game.Iso (G.subgame Set.univ Set.univ) G :=
    { fstEquiv := Equiv.Set.univ S
      sndEquiv := Equiv.Set.univ T
      map_payoff := fun _ _ ↦ rfl }
  have : Nonempty (Set.univ : Set S) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  have : Nonempty (Set.univ : Set T) := ⟨⟨Classical.arbitrary T, trivial⟩⟩
  exact huniv.hasMinimaxProperty_iff.mpr (h Set.univ Set.univ Set.univ_nonempty Set.univ_nonempty)

/-- Every subgame of a totally minimax game is totally minimax. -/
theorem Game.IsTotallyMinimax.subgame (G : Game S T) (h : G.IsTotallyMinimax)
    (S' : Set S) (T' : Set T) : (G.subgame S' T').IsTotallyMinimax := by
  intro S'' T'' hS'' hT''
  have hsub : Game.Iso ((G.subgame S' T').subgame S'' T'')
      (G.subgame (Subtype.val '' S'') (Subtype.val '' T'')) :=
    { fstEquiv :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun x ↦
            ⟨⟨x.1, by obtain ⟨y, -, hyx⟩ := x.2; rw [← hyx]; exact y.2⟩,
              by
                have heq :
                    (⟨x.1, by obtain ⟨y, -, hyx⟩ := x.2; rw [← hyx]; exact y.2⟩ : S') =
                      Classical.choose x.2 :=
                  Subtype.ext (Classical.choose_spec x.2).2.symm
                rw [heq]
                exact (Classical.choose_spec x.2).1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      sndEquiv :=
        { toFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.1, by obtain ⟨z, -, hzy⟩ := y.2; rw [← hzy]; exact z.2⟩,
              by
                have heq :
                    (⟨y.1, by obtain ⟨z, -, hzy⟩ := y.2; rw [← hzy]; exact z.2⟩ : T') =
                      Classical.choose y.2 :=
                  Subtype.ext (Classical.choose_spec y.2).2.symm
                rw [heq]
                exact (Classical.choose_spec y.2).1⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      map_payoff := fun _ _ ↦ rfl }
  have : Nonempty S'' := hS''.to_subtype
  have : Nonempty T'' := hT''.to_subtype
  have : Nonempty (Subtype.val '' S'') := (hS''.image Subtype.val).to_subtype
  have : Nonempty (Subtype.val '' T'') := (hT''.image Subtype.val).to_subtype
  exact hsub.hasMinimaxProperty_iff.mp
    (h (Subtype.val '' S'') (Subtype.val '' T'') (hS''.image Subtype.val) (hT''.image Subtype.val))

/-- A game $G = (S, T, \pi)$ is *LNG-free* if no subgame of $G$ is isomorphic to the larger
number game. -/
def Game.IsLNGFree (G : Game S T) : Prop :=
  ∀ (S' : Set S) (T' : Set T), IsEmpty (Game.Iso (G.subgame S' T') largerNumberGame)

/-- Definitional unfolding of `Game.IsLNGFree`. -/
lemma Game.isLNGFree_def (G : Game S T) :
    G.IsLNGFree =
      ∀ (S' : Set S) (T' : Set T), IsEmpty (Game.Iso (G.subgame S' T') largerNumberGame) := rfl

/-- Characterization of LNG-freeness via absence of lower-triangular sequences $(s_i, t_j)$. -/
theorem Game.isLNGFree_iff_not_exists_seq (G : Game S T) :
    G.IsLNGFree ↔
      ¬ ∃ (s : ℕ → S) (t : ℕ → T),
        ∀ i j : ℕ, G.payoff (s i) (t j) = if j ≤ i then 1 else 0 := by
  constructor
  · rintro hLNG ⟨s, t, hst⟩
    have hs_inj : Function.Injective s := by
      intro i₁ i₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hst i₁ i₂
        have h2 := hst i₂ i₂
        rw [heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h1
        exact absurd h1 (by decide)
      · have h1 := hst i₂ i₁
        have h2 := hst i₁ i₁
        rw [← heq, h2] at h1
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h1
        exact absurd h1 (by decide)
    have ht_inj : Function.Injective t := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hst j₁ j₁
        have h2 := hst j₁ j₂
        rw [← heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hlt] at h2
        exact absurd h2 (by decide)
      · have h1 := hst j₂ j₂
        have h2 := hst j₂ j₁
        rw [heq, h1] at h2
        simp only [le_refl, ↓reduceIte, not_le.mpr hgt] at h2
        exact absurd h2 (by decide)
    let eS : ℕ ≃ Set.range s := Equiv.ofInjective s hs_inj
    let eT : ℕ ≃ Set.range t := Equiv.ofInjective t ht_inj
    exact (hLNG (Set.range s) (Set.range t)).false
      { fstEquiv := eS.symm
        sndEquiv := eT.symm
        map_payoff := fun x y ↦ by
          obtain ⟨i, hi⟩ := x.2
          obtain ⟨j, hj⟩ := y.2
          have hx : x = ⟨s i, ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
          have hy : y = ⟨t j, ⟨j, rfl⟩⟩ := Subtype.ext hj.symm
          subst hx hy
          have hi' : eS.symm ⟨s i, ⟨i, rfl⟩⟩ = i := eS.symm_apply_apply i
          have hj' : eT.symm ⟨t j, ⟨j, rfl⟩⟩ = j := eT.symm_apply_apply j
          rw [hi', hj', largerNumberGame_payoff, Game.subgame_payoff, hst i j] }
  · intro hno S' T'
    refine ⟨fun e ↦ hno ?_⟩
    refine ⟨fun i ↦ (e.fstEquiv.symm i).1, fun j ↦ (e.sndEquiv.symm j).1, fun i j ↦ ?_⟩
    have h := e.map_payoff (e.fstEquiv.symm i) (e.sndEquiv.symm j)
    simpa [largerNumberGame_payoff] using h.symm

/-- Every subgame of an LNG-free game is LNG-free. -/
theorem Game.IsLNGFree.subgame (G : Game S T) (h : G.IsLNGFree) (S' : Set S) (T' : Set T) :
    (G.subgame S' T').IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq] at h ⊢
  rintro ⟨s, t, hst⟩
  exact h ⟨fun i ↦ (s i).1, fun j ↦ (t j).1, hst⟩

/-- LNG-freeness is preserved under game isomorphisms. -/
theorem Game.Iso.isLNGFree_iff {S₁ T₁ S₂ T₂ : Type*} {G₁ : Game S₁ T₁} {G₂ : Game S₂ T₂}
    (e : Game.Iso G₁ G₂) : G₂.IsLNGFree ↔ G₁.IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq, Game.isLNGFree_iff_not_exists_seq]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨s, t, hst⟩
    refine ⟨fun i ↦ e.fstEquiv.symm (s i), fun j ↦ e.sndEquiv.symm (t j), fun i j ↦ ?_⟩
    have h := e.map_payoff (e.fstEquiv.symm (s i)) (e.sndEquiv.symm (t j))
    simpa [hst i j] using h.symm
  · rintro ⟨s, t, hst⟩
    exact ⟨fun i ↦ e.fstEquiv (s i), fun j ↦ e.sndEquiv (t j),
      fun i j ↦ (e.map_payoff (s i) (t j)).trans (hst i j)⟩

private lemma not_dual_isLNGFree_of_not {U V : Type*} (H : Game U V)
    (hnot : ¬ H.IsLNGFree) : ¬ H.dual.IsLNGFree := by
  rw [Game.isLNGFree_iff_not_exists_seq, not_not] at hnot ⊢
  obtain ⟨s, t, hst⟩ := hnot
  refine ⟨fun i ↦ t (i + 1), fun j ↦ s j, fun i j ↦ ?_⟩
  simp only [Game.dual_payoff, hst j (i + 1)]
  by_cases h1 : j ≤ i
  · have h2 : ¬ (i + 1 ≤ j) := by omega
    simp [h1, h2]
  · have h2 : i + 1 ≤ j := by omega
    simp [h1, h2]

/-- A game is LNG-free if and only if its dual game is LNG-free. -/
theorem Game.isLNGFree_dual_iff (G : Game S T) :
    G.dual.IsLNGFree ↔ G.IsLNGFree := by
  refine ⟨fun hd ↦ by_contra fun h ↦ not_dual_isLNGFree_of_not G h hd,
    fun h ↦ by_contra fun hd ↦ ?_⟩
  have hdd := not_dual_isLNGFree_of_not G.dual hd
  rw [G.dual_dual] at hdd
  exact hdd h

/-- Every totally minimax game is LNG-free. -/
theorem Game.IsTotallyMinimax.isLNGFree (G : Game S T) (h : G.IsTotallyMinimax) :
    G.IsLNGFree := by
  intro S' T'
  refine ⟨fun e ↦ ?_⟩
  have hS' : S'.Nonempty := ⟨e.fstEquiv.symm 0, (e.fstEquiv.symm 0).2⟩
  have hT' : T'.Nonempty := ⟨e.sndEquiv.symm 0, (e.sndEquiv.symm 0).2⟩
  have : Nonempty S' := hS'.to_subtype
  have : Nonempty T' := hT'.to_subtype
  exact not_largerNumberGame_hasMinimaxProperty
    (e.hasMinimaxProperty_iff.mpr (h S' T' hS' hT'))

/-! ### 5. Row-win and column-loss families and ascending-union closure (Section 2) -/

/-- The set $B_s = \{t \in T : \pi(s, t) = 1\}$ of player 2's strategies beaten by $s \in S$. -/
def Game.rowWinSet (G : Game S T) (s : S) : Set T :=
  {t : T | G.payoff s t = 1}

/-- Membership characterization for `Game.rowWinSet`. -/
@[simp, grind =]
theorem Game.mem_rowWinSet_iff (G : Game S T) (s : S) (t : T) :
    t ∈ G.rowWinSet s ↔ G.payoff s t = 1 := Iff.rfl

/-- The family $\mathcal{B}^1(G) = \{B_s : s \in S\}$ of winning sets of player 1's strategies. -/
def Game.rowWinFamily (G : Game S T) : Set (Set T) :=
  Set.range G.rowWinSet

/-- Membership characterization for `Game.rowWinFamily`. -/
@[simp, grind =]
theorem Game.mem_rowWinFamily_iff (G : Game S T) (A : Set T) :
    A ∈ G.rowWinFamily ↔ ∃ s : S, G.rowWinSet s = A := Iff.rfl

/-- The downward closure
$\mathcal{B}^1_{\mathrm{down}}(G) = \{A \subseteq T : \exists s \in S, A \subseteq B_s\}$. -/
def Game.rowWinDownFamily (G : Game S T) : Set (Set T) :=
  {A : Set T | ∃ s : S, A ⊆ G.rowWinSet s}

/-- Membership characterization for `Game.rowWinDownFamily`. -/
@[simp, grind =]
theorem Game.mem_rowWinDownFamily_iff (G : Game S T) (A : Set T) :
    A ∈ G.rowWinDownFamily ↔ ∃ s : S, A ⊆ G.rowWinSet s := Iff.rfl

/-- Every set in $\mathcal{B}^1(G)$ belongs to $\mathcal{B}^1_{\mathrm{down}}(G)$. -/
theorem Game.rowWinFamily_subset_rowWinDownFamily (G : Game S T) :
    G.rowWinFamily ⊆ G.rowWinDownFamily := by
  rintro _ ⟨s, rfl⟩
  exact ⟨s, Set.Subset.rfl⟩

/-- $\mathcal{B}^1_{\mathrm{down}}(G)$ is downward closed. -/
theorem Game.mem_rowWinDownFamily_of_subset (G : Game S T) {A B : Set T}
    (hAB : A ⊆ B) (hB : B ∈ G.rowWinDownFamily) : A ∈ G.rowWinDownFamily := by
  rcases hB with ⟨s, hs⟩
  exact ⟨s, hAB.trans hs⟩

/-- The set $B_t = \{s \in S : \pi(s, t) = 0\}$ of player 1's strategies beaten by $t \in T$. -/
def Game.colLoseSet (G : Game S T) (t : T) : Set S :=
  {s : S | G.payoff s t = 0}

/-- Membership characterization for `Game.colLoseSet`. -/
@[simp, grind =]
theorem Game.mem_colLoseSet_iff (G : Game S T) (t : T) (s : S) :
    s ∈ G.colLoseSet t ↔ G.payoff s t = 0 := Iff.rfl

/-- The family $\mathcal{B}^2(G) = \{B_t : t \in T\}$. -/
def Game.colLoseFamily (G : Game S T) : Set (Set S) :=
  Set.range G.colLoseSet

/-- Membership characterization for `Game.colLoseFamily`. -/
@[simp, grind =]
theorem Game.mem_colLoseFamily_iff (G : Game S T) (A : Set S) :
    A ∈ G.colLoseFamily ↔ ∃ t : T, G.colLoseSet t = A := Iff.rfl

/-- The downward closure
$\mathcal{B}^2_{\mathrm{down}}(G) = \{A \subseteq S : \exists t \in T, A \subseteq B_t\}$. -/
def Game.colLoseDownFamily (G : Game S T) : Set (Set S) :=
  {A : Set S | ∃ t : T, A ⊆ G.colLoseSet t}

/-- Membership characterization for `Game.colLoseDownFamily`. -/
@[simp, grind =]
theorem Game.mem_colLoseDownFamily_iff (G : Game S T) (A : Set S) :
    A ∈ G.colLoseDownFamily ↔ ∃ t : T, A ⊆ G.colLoseSet t := Iff.rfl

/-- The row-win sets of the dual game coincide with the column-loss sets of $G$. -/
@[simp]
theorem Game.dual_rowWinSet (G : Game S T) (t : T) :
    G.dual.rowWinSet t = G.colLoseSet t := by
  ext s
  simp only [Game.mem_rowWinSet_iff, Game.dual_payoff, Game.mem_colLoseSet_iff]
  rcases h : G.payoff s t with ⟨val, hlt⟩
  interval_cases val <;> simp

/-- $\mathcal{B}^1(G^{\mathrm{dual}}) = \mathcal{B}^2(G)$. -/
@[simp]
theorem Game.dual_rowWinFamily (G : Game S T) :
    G.dual.rowWinFamily = G.colLoseFamily := by
  ext A
  simp

/-- $\mathcal{B}^1_{\mathrm{down}}(G^{\mathrm{dual}}) = \mathcal{B}^2_{\mathrm{down}}(G)$. -/
@[simp]
theorem Game.dual_rowWinDownFamily (G : Game S T) :
    G.dual.rowWinDownFamily = G.colLoseDownFamily := by
  ext A
  simp

/-- A family $\mathcal{F}$ of subsets of $X$ is *ascending-union closed* if for every strictly
ascending chain $A_0 \subset A_1 \subset \cdots$ in $\mathcal{F}$, the union $\bigcup_{n} A_n$
also belongs to $\mathcal{F}$. -/
def IsAscendingUnionClosed {X : Type*} (F : Set (Set X)) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, A n ∈ F) → (∀ n, A n ⊂ A (n + 1)) → (⋃ n, A n) ∈ F

/-- Definitional unfolding of `IsAscendingUnionClosed`. -/
lemma isAscendingUnionClosed_def {X : Type*} (F : Set (Set X)) :
    IsAscendingUnionClosed F =
      (∀ A : ℕ → Set X, (∀ n, A n ∈ F) → (∀ n, A n ⊂ A (n + 1)) → (⋃ n, A n) ∈ F) := rfl

end MinimaxProperty

end WinLoseGame.Arxiv231019314
