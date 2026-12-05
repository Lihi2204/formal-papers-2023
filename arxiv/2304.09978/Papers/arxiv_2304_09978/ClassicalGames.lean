module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09978.EquilibriumClassification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Classical 2x2 Games, Equilibria Polytopes, and Equation (5) WSNE Counterexample

Formalizes the five classical $2\times 2$ normal-form games of Figure 1
(`\label{fig:canonical_2x2_games}`, lines 154–214) together with their $D_4$-orbit memberships in
the 15 fundamental classes and links to `GameTheory.prisonersDilemmaPayoff` and
`GameTheory.matchingPenniesPayoff`, the rank-1 factorizable NE manifold equation of Figure 6b
(lines 1433, 1457), the playerwise trivial decomposition of equilibrium polytopes in Figure 13
(line 1794), and the Equation (5) unguarded $\varepsilon$-WSNE counterexample
(`\label{eq:wsne_def}`, line 265) of `arXiv:2304.09978v1`.

## Main declarations

- `Papers.«arxiv-2304.09978».gameOfEntries2x2`: $2\times 2$ payoff constructor from four joint
  payoff pairs.
- `Papers.«arxiv-2304.09978».chickenPayoff`, `Papers.«arxiv-2304.09978».prisonersDilemmaFigPayoff`,
  `Papers.«arxiv-2304.09978».stagHuntPayoff`,
  `Papers.«arxiv-2304.09978».bachStravinskyPayoff`,
  `Papers.«arxiv-2304.09978».matchingPenniesFigPayoff`: Figure 1 games and orbit memberships.
- `Papers.«arxiv-2304.09978».isProductStdSimplex_2x2_iff`: $2\times 2$ rank-1 NE manifold
  determinant identity $\sigma(00)\sigma(11) = \sigma(01)\sigma(10)$.
- `Papers.«arxiv-2304.09978».onlyPlayerPayoff`,
  `Papers.«arxiv-2304.09978».isCorrelatedEquilibrium_iff_forall_onlyPlayerPayoff`,
  `Papers.«arxiv-2304.09978».isMixedNashEquilibrium_iff_forall_onlyPlayerPayoff`: playerwise
  decomposition of correlated and mixed Nash equilibrium sets (Figure 13).
- `Papers.«arxiv-2304.09978».literalUnguardedWSNE`,
  `Papers.«arxiv-2304.09978».not_literalUnguardedWSNE_dominant_pure`: counterexample showing
  Equation (5) fails on `fundamentalGame .dominant` pure equilibrium `![0, 0]` without the support
  guard `0 < (μ p).weights a''`.
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

open Convexity GameTheory

private theorem vec_eta' (a : Fin 2 → Fin 2) : ![a 0, a 1] = a := by ext k; fin_cases k <;> rfl
private theorem sum_profiles2x2_vec' (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ a, f a) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (Equiv.mk (fun p : Fin 2 × Fin 2 ↦ ![p.1, p.2]) (fun a ↦ (a 0, a 1))
    (fun ⟨_, _⟩ ↦ rfl) vec_eta').sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.coe_fn_mk, Fin.sum_univ_two]; ring
private theorem diff_vals' (G : Game2x2) :
    diff1A G = G 0 ![0, 0] - G 0 ![1, 0] ∧ diff1B G = G 0 ![0, 1] - G 0 ![1, 1] ∧
    diff2A G = G 1 ![0, 0] - G 1 ![0, 1] ∧ diff2B G = G 1 ![1, 0] - G 1 ![1, 1] :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem ternaryOfGame_eq' (G : Game2x2) :
    ternaryOfGame G = (SignType.sign (diff1A G), SignType.sign (diff1B G),
      SignType.sign (diff2A G), SignType.sign (diff2B G)) := rfl

/-- Construct a `Game2x2` from joint payoff pairs `p00, p01, p10, p11 : ℝ × ℝ`. -/
def gameOfEntries2x2 (p00 p01 p10 p11 : ℝ × ℝ) : Game2x2
  | 0, a => if a 0 = 0 then (if a 1 = 0 then p00.1 else p01.1)
      else (if a 1 = 0 then p10.1 else p11.1)
  | 1, a => if a 0 = 0 then (if a 1 = 0 then p00.2 else p01.2)
      else (if a 1 = 0 then p10.2 else p11.2)

/-- Chicken game from Figure 1a (`\label{fig:chicken}`, line 161). -/
def chickenPayoff : Game2x2 := gameOfEntries2x2 (-9, -9) (1, -1) (-1, 1) (0, 0)
/-- Prisoner's Dilemma game from Figure 1b (`\label{fig:prisoners_dilemma}`, line 172). -/
def prisonersDilemmaFigPayoff : Game2x2 := gameOfEntries2x2 (-2, -2) (-9, 0) (0, -9) (-5, -5)
/-- Stag Hunt game from Figure 1c (`\label{fig:stag_hunt}`, line 183). -/
def stagHuntPayoff : Game2x2 := gameOfEntries2x2 (4, 4) (1, 3) (3, 1) (2, 2)
/-- Bach or Stravinsky game from Figure 1d (`\label{fig:battle_of_the_sexes}`, line 194). -/
def bachStravinskyPayoff : Game2x2 := gameOfEntries2x2 (3, 2) (0, 0) (0, 0) (2, 3)
/-- Matching Pennies game from Figure 1e (`\label{fig:game_matching_pennies}`, line 205). -/
def matchingPenniesFigPayoff : Game2x2 := gameOfEntries2x2 (1, -1) (-1, 1) (-1, 1) (1, -1)

private theorem fin2_eq' (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private theorem ternaryOfGame_gameOfEntries2x2 (p00 p01 p10 p11 : ℝ × ℝ) :
    ternaryOfGame (gameOfEntries2x2 p00 p01 p10 p11) =
      (SignType.sign (p00.1 - p10.1), SignType.sign (p01.1 - p11.1),
       SignType.sign (p00.2 - p01.2), SignType.sign (p10.2 - p11.2)) := by
  rw [ternaryOfGame_eq', (diff_vals' _).1, (diff_vals' _).2.1, (diff_vals' _).2.2.1,
    (diff_vals' _).2.2.2]
  rfl
private theorem perm_entries_eq {p00 p01 p10 p11 : ℝ × ℝ} {k : Fin 8} {c : FundamentalClass}
    {s1 s2 s3 s4 : SignType} (h1 : SignType.sign (p00.1 - p10.1) = s1)
    (h2 : SignType.sign (p01.1 - p11.1) = s2) (h3 : SignType.sign (p00.2 - p01.2) = s3)
    (h4 : SignType.sign (p10.2 - p11.2) = s4)
    (hk : permTernary k (s1, s2, s3, s4) = canonicalTernary c) :
    permTernary k (ternaryOfGame (gameOfEntries2x2 p00 p01 p10 p11)) = canonicalTernary c := by
  rw [ternaryOfGame_gameOfEntries2x2, h1, h2, h3, h4, hk]

/-- Chicken lies in the `coordination` $D_4$ orbit (`k = 1`). -/
theorem chickenPayoff_in_coordination :
    ∃ k : Fin 8, permTernary k (ternaryOfGame chickenPayoff) = canonicalTernary .coordination :=
  ⟨1, perm_entries_eq (sign_neg (by norm_num)) (sign_pos (by norm_num))
    (sign_neg (by norm_num)) (sign_pos (by norm_num)) rfl⟩

/-- Stag Hunt lies in the `coordination` $D_4$ orbit (`k = 0`). -/
theorem stagHuntPayoff_in_coordination :
    ∃ k : Fin 8, permTernary k (ternaryOfGame stagHuntPayoff) = canonicalTernary .coordination :=
  ⟨0, perm_entries_eq (sign_pos (by norm_num)) (sign_neg (by norm_num))
    (sign_pos (by norm_num)) (sign_neg (by norm_num)) rfl⟩

/-- Bach or Stravinsky lies in the `coordination` $D_4$ orbit (`k = 0`). -/
theorem bachStravinskyPayoff_in_coordination : ∃ k : Fin 8,
    permTernary k (ternaryOfGame bachStravinskyPayoff) = canonicalTernary .coordination :=
  ⟨0, perm_entries_eq (sign_pos (by norm_num)) (sign_neg (by norm_num))
    (sign_pos (by norm_num)) (sign_neg (by norm_num)) rfl⟩

/-- Figure 1b Prisoner's Dilemma lies in the `dominant` $D_4$ orbit (`k = 3`). -/
theorem prisonersDilemmaFigPayoff_in_dominant : ∃ k : Fin 8,
    permTernary k (ternaryOfGame prisonersDilemmaFigPayoff) = canonicalTernary .dominant :=
  ⟨3, perm_entries_eq (sign_neg (by norm_num)) (sign_neg (by norm_num))
    (sign_neg (by norm_num)) (sign_neg (by norm_num)) rfl⟩

/-- `GameTheory.prisonersDilemmaPayoff` lies in the `dominant` $D_4$ orbit (`k = 3`). -/
theorem prisonersDilemmaPayoff_in_dominant : ∃ k : Fin 8, permTernary k
    (ternaryOfGame GameTheory.prisonersDilemmaPayoff) = canonicalTernary .dominant := by
  refine ⟨3, ?_⟩
  have h00 : GameTheory.prisonersDilemmaPayoff 0 ![0, 0] = 2 := by
    rw [GameTheory.prisonersDilemmaPayoff_zero]; norm_num
  have h10 : GameTheory.prisonersDilemmaPayoff 0 ![1, 0] = 3 := by
    rw [GameTheory.prisonersDilemmaPayoff_zero]; norm_num
  have h01 : GameTheory.prisonersDilemmaPayoff 0 ![0, 1] = 0 := by
    rw [GameTheory.prisonersDilemmaPayoff_zero]; norm_num
  have h11 : GameTheory.prisonersDilemmaPayoff 0 ![1, 1] = 1 := by
    rw [GameTheory.prisonersDilemmaPayoff_zero]; norm_num
  have g00 : GameTheory.prisonersDilemmaPayoff 1 ![0, 0] = 2 := by
    rw [GameTheory.prisonersDilemmaPayoff_one]; norm_num
  have g01 : GameTheory.prisonersDilemmaPayoff 1 ![0, 1] = 3 := by
    rw [GameTheory.prisonersDilemmaPayoff_one]; norm_num
  have g10 : GameTheory.prisonersDilemmaPayoff 1 ![1, 0] = 0 := by
    rw [GameTheory.prisonersDilemmaPayoff_one]; norm_num
  have g11 : GameTheory.prisonersDilemmaPayoff 1 ![1, 1] = 1 := by
    rw [GameTheory.prisonersDilemmaPayoff_one]; norm_num
  have hs1 : SignType.sign ((2 : ℝ) - 3) = -1 := sign_neg (by norm_num)
  have hs2 : SignType.sign ((0 : ℝ) - 1) = -1 := sign_neg (by norm_num)
  rw [ternaryOfGame_eq', (diff_vals' _).1, (diff_vals' _).2.1, (diff_vals' _).2.2.1,
    (diff_vals' _).2.2.2, h00, h10, h01, h11, g00, g01, g10, g11, hs1, hs2]
  rfl

private theorem ternaryPayoff_cycle_val :
    fundamentalGame .cycle 0 ![0, 0] = 1 ∧ fundamentalGame .cycle 0 ![0, 1] = -1 ∧
    fundamentalGame .cycle 0 ![1, 0] = -1 ∧ fundamentalGame .cycle 0 ![1, 1] = 1 ∧
    fundamentalGame .cycle 1 ![0, 0] = -1 ∧ fundamentalGame .cycle 1 ![0, 1] = 1 ∧
    fundamentalGame .cycle 1 ![1, 0] = 1 ∧ fundamentalGame .cycle 1 ![1, 1] = -1 :=
  ⟨rfl, by change ((-1 : SignType) : ℝ) = -1; norm_num,
    by change -((1 : SignType) : ℝ) = -1; norm_num,
    by change -((-1 : SignType) : ℝ) = 1; norm_num,
    by change ((-1 : SignType) : ℝ) = -1; norm_num,
    by change -((-1 : SignType) : ℝ) = 1; norm_num, rfl,
    by change -((1 : SignType) : ℝ) = -1; norm_num⟩

/-- Figure 1e Matching Pennies equals `fundamentalGame .cycle`. -/
theorem matchingPenniesFigPayoff_eq_cycle : matchingPenniesFigPayoff = fundamentalGame .cycle := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := ternaryPayoff_cycle_val
  ext p a; rw [← vec_eta' a]; generalize a 0 = i, a 1 = j
  rcases fin2_eq' p with rfl | rfl <;> rcases fin2_eq' i with rfl | rfl <;>
    rcases fin2_eq' j with rfl | rfl <;> simp [matchingPenniesFigPayoff, gameOfEntries2x2] <;>
    linarith

/-- `GameTheory.matchingPenniesPayoff` equals `fundamentalGame .cycle`. -/
theorem matchingPenniesPayoff_eq_cycle :
    GameTheory.matchingPenniesPayoff = fundamentalGame .cycle := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := ternaryPayoff_cycle_val
  ext p a; rw [← vec_eta' a]; generalize a 0 = i, a 1 = j
  rcases fin2_eq' p with rfl | rfl <;>
    [rw [GameTheory.matchingPenniesPayoff_zero]; rw [GameTheory.matchingPenniesPayoff_one]] <;>
    (rcases fin2_eq' i with rfl | rfl <;> rcases fin2_eq' j with rfl | rfl <;> simp <;> linarith)

/-- `GameTheory.matchingPenniesPayoff` lies in the `cycle` $D_4$ orbit (`k = 0`). -/
theorem matchingPenniesPayoff_in_cycle : ∃ k : Fin 8,
    permTernary k (ternaryOfGame GameTheory.matchingPenniesPayoff) = canonicalTernary .cycle := by
  refine ⟨0, ?_⟩
  obtain ⟨c00, c01, c10, c11, d00, d01, d10, d11⟩ := ternaryPayoff_cycle_val
  have hsp : SignType.sign ((1 : ℝ) - -1) = 1 := sign_pos (by norm_num)
  have hsn : SignType.sign ((-1 : ℝ) - 1) = -1 := sign_neg (by norm_num)
  rw [matchingPenniesPayoff_eq_cycle, ternaryOfGame_eq', (diff_vals' _).1, (diff_vals' _).2.1,
    (diff_vals' _).2.2.1, (diff_vals' _).2.2.2, c00, c10, c01, c11, d00, d01, d10, d11, hsp, hsn]
  rfl

/-- A $2\times 2$ joint simplex distribution factorizes as `productStdSimplex μ` iff its
cross-diagonal products coincide: $\sigma(00)\sigma(11) = \sigma(01)\sigma(10)$ (Figure 6b). -/
theorem isProductStdSimplex_2x2_iff (σ : StdSimplex ℝ (Fin 2 → Fin 2)) :
    (∃ μ : Fin 2 → StdSimplex ℝ (Fin 2), σ = productStdSimplex μ) ↔
      σ.weights ![0, 0] * σ.weights ![1, 1] = σ.weights ![0, 1] * σ.weights ![1, 0] := by
  constructor
  · rintro ⟨μ, rfl⟩
    simp only [weights_productStdSimplex_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · intro hdet
    have hw := σ.weights_nonneg
    have hsum : σ.weights ![0, 0] + σ.weights ![0, 1] + σ.weights ![1, 0] +
        σ.weights ![1, 1] = 1 := by
      rw [← sum_profiles2x2_vec', σ.total_of_fintype]
    have hp0 : 0 ≤ σ.weights ![0, 0] + σ.weights ![0, 1] := add_nonneg (hw _) (hw _)
    have hp1 : σ.weights ![0, 0] + σ.weights ![0, 1] ≤ 1 := by linarith [hw ![1, 0], hw ![1, 1]]
    have hq0 : 0 ≤ σ.weights ![0, 0] + σ.weights ![1, 0] := add_nonneg (hw _) (hw _)
    have hq1 : σ.weights ![0, 0] + σ.weights ![1, 0] ≤ 1 := by linarith [hw ![0, 1], hw ![1, 1]]
    refine ⟨![mkMarginal2 _ hp0 hp1, mkMarginal2 _ hq0 hq1], ?_⟩
    have h1p : 1 - (σ.weights ![0, 0] + σ.weights ![0, 1]) =
        σ.weights ![1, 0] + σ.weights ![1, 1] := by linarith
    have h1q : 1 - (σ.weights ![0, 0] + σ.weights ![1, 0]) =
        σ.weights ![0, 1] + σ.weights ![1, 1] := by linarith
    ext a; rw [← vec_eta' a, weights_productStdSimplex_apply, Fin.prod_univ_two]
    generalize a 0 = i, a 1 = j
    rcases fin2_eq' i with rfl | rfl <;> rcases fin2_eq' j with rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mkMarginal2_weights_zero,
        mkMarginal2_weights_one, h1p, h1q]
    · linear_combination -σ.weights ![0, 0] * hsum + hdet
    · linear_combination -σ.weights ![0, 1] * hsum - hdet
    · linear_combination -σ.weights ![1, 0] * hsum - hdet
    · linear_combination -σ.weights ![1, 1] * hsum + hdet

/-- Retain only player `q`'s payoff from `G` and zero out all other players' payoffs (Figure 13).
-/
def onlyPlayerPayoff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : ι → (∀ j, A j) → ℝ) (q : ι) : ι → (∀ j, A j) → ℝ :=
  fun p a ↦ if p = q then G q a else 0

/-- Every player `p ≠ q` has a trivial payoff in `onlyPlayerPayoff G q`. -/
theorem isTrivialPayoff_onlyPlayerPayoff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : ι → (∀ j, A j) → ℝ) {p q : ι} (hpq : p ≠ q) :
    IsTrivialPayoff (onlyPlayerPayoff G q) p :=
  ⟨fun _ ↦ 0, fun _ ↦ ite_eq_right hpq⟩

/-- The correlated equilibria of an $N$-player game `G` equal the intersection over all players
`q` of the correlated equilibria of `onlyPlayerPayoff G q` (Figure 13). -/
theorem isCorrelatedEquilibrium_iff_forall_onlyPlayerPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (G : ι → (∀ j, A j) → ℝ) (σ : StdSimplex ℝ (∀ j, A j)) :
    IsCorrelatedEquilibrium G σ ↔ ∀ q : ι, IsCorrelatedEquilibrium (onlyPlayerPayoff G q) σ := by
  classical
  simp only [← isEpsCE_zero_iff_isCorrelatedEquilibrium, isEpsCE_iff, ceGain_apply,
    onlyPlayerPayoff]
  constructor
  · intro h q p a' a'' hne
    by_cases hpq : p = q
    · subst hpq; simpa using h p a' a'' hne
    · simp [hpq]
  · intro h p a' a'' hne
    simpa using h p p a' a'' hne

/-- The mixed Nash equilibria of an $N$-player game `G` equal the intersection over all players
`q` of the mixed Nash equilibria of `onlyPlayerPayoff G q` (Figure 13). -/
theorem isMixedNashEquilibrium_iff_forall_onlyPlayerPayoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, StdSimplex ℝ (A i)) :
    IsMixedNashEquilibrium G μ ↔
      ∀ q : ι, IsMixedNashEquilibrium (onlyPlayerPayoff G q) μ := by
  classical
  simp only [← isEpsNE_zero_iff_isMixedNashEquilibrium, isEpsNE_iff_isEpsCE,
    isEpsCE_zero_iff_isCorrelatedEquilibrium]
  exact isCorrelatedEquilibrium_iff_forall_onlyPlayerPayoff G (productStdSimplex μ)

/-- Literal unguarded $\varepsilon$-WSNE condition from Equation (5) (`\label{eq:wsne_def}`, line
265), omitting the support condition `0 < (μ p).weights a''`. -/
def literalUnguardedWSNE {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (G : ι → (∀ j, A j) → ℝ) (μ : ∀ i, StdSimplex ℝ (A i))
    (ε : ι → ℝ) : Prop :=
  ∀ p (a' a'' : A p), a'' ≠ a' →
    mixedPayoff G p (Function.update μ p (.single a')) -
      mixedPayoff G p (Function.update μ p (.single a'')) ≤ ε p

/-- Counterexample to Equation (5) without the support guard: the pure equilibrium `![0, 0]` of
`fundamentalGame .dominant` is an exact `0`-WSNE yet violates `literalUnguardedWSNE`. -/
theorem not_literalUnguardedWSNE_dominant_pure :
    let μ : Fin 2 → StdSimplex ℝ (Fin 2) := fun _ ↦ StdSimplex.single 0
    IsEpsWSNE (fundamentalGame .dominant) μ (fun _ _ ↦ 0) ∧
      ¬ literalUnguardedWSNE (fundamentalGame .dominant) μ (fun _ ↦ 0) := by
  intro μ
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [isEpsWSNE_zero_iff_isEpsNE, isEpsNE_zero_iff_isMixedNashEquilibrium,
      isMixedNashEquilibrium_dominant_iff]
    exact ⟨rfl, rfl⟩
  · have h' := h 0 0 1 (by decide)
    have h00 : fundamentalGame .dominant 0 ![0, 0] = 1 := rfl
    have h10 : fundamentalGame .dominant 0 ![1, 0] = -1 := by
      change -((1 : SignType) : ℝ) = -1; norm_num
    simp [μ, mixedPayoff_apply, sum_profiles2x2_vec', Fin.prod_univ_two,
      StdSimplex.weights_single, h00, h10] at h'
    norm_num at h'

end Papers.arxiv_2304_09978

end
