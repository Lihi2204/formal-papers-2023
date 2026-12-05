module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Defs

/-!
# Site Percolation Games on Rooted Ulam–Harris Trees: Definitions and Compactness

This module formalizes the perfect-information strategy semantics, one-step finite-horizon
recurrences, compactness, determinacy, subtree shift invariance, and deterministic reductions to
the bond percolation game for two-player site percolation games on rooted Ulam–Harris trees, in
Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.sitePlayStep`, `Papers.arxiv_2303_11402.siteStateAfter`,
  `Papers.arxiv_2303_11402.sitePlayOutcome`, `Papers.arxiv_2303_11402.sitePlayDuration`:
  step-by-step perfect-information play of the site percolation game on an Ulam–Harris tree, where
  trap/target vertices and safe leaves end with $0$ remaining moves.
- `Papers.arxiv_2303_11402.siteWin`, `Papers.arxiv_2303_11402.siteLose`,
  `Papers.arxiv_2303_11402.siteDraw`, `Papers.arxiv_2303_11402.siteWinBy`,
  `Papers.arxiv_2303_11402.siteLoseBy`, `Papers.arxiv_2303_11402.siteDuration`,
  `Papers.arxiv_2303_11402.siteDrawBy`: infinite-horizon and $n$-round outcome vertex sets,
  minimax game duration, one-step recurrences (`mem_siteWinBy_succ_iff`,
  `mem_siteLoseBy_succ_iff`), bond-game outcome reductions (`sitePlayOutcome_eq_bondPlayOutcome`,
  `mem_siteWin_iff_bondWin`, `mem_siteLose_iff_bondLose`, `mem_siteDraw_iff_bondDraw`),
  compactness (`iUnion_siteWinBy_eq_siteWin`, `iUnion_siteLoseBy_eq_siteLose`), determinacy
  (`siteDraw_eq_compl`, `iInter_siteDrawBy_eq_siteDraw`), and subtree shift invariance.

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.2: `sitePlayStep`, `siteStateAfter`.
  - §3: `siteWin`, `siteLose`, `siteDraw`, `siteWinBy`, `siteLoseBy`,
    `siteDuration`, `siteDrawBy`, `mem_siteWinBy_succ_iff`, `mem_siteLoseBy_succ_iff`,
    `iUnion_siteWinBy_eq_siteWin`, `iUnion_siteLoseBy_eq_siteLose`, `siteDraw_eq_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 3. Site percolation games on Ulam–Harris trees -/

/-- One-round transition of the site percolation game after the initial vertex-label check, under
reproduction configuration $\tau$, vertex labels $\widetilde{\omega}$, and strategies $\sigma_A,
\sigma_B$, advancing from step $k$ to step $k + 1$. Moving onto a `.target` vertex or a `.safe`
leaf wins immediately for the moving player after the $(k + 1)$-st move, whereas moving onto a
`.trap` vertex loses immediately. -/
def sitePlayStep (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (σA σB : GameStrategy τ) (k : ℕ) : PlayState → PlayState
  | .terminated won r => .terminated won r
  | .active u turn =>
      if h : 0 < τ u then
        let i := if turn then σA u h else σB u h
        let w := u ++ [i.val]
        match ω w with
        | .target => .terminated turn (k + 1)
        | .trap => .terminated (!turn) (k + 1)
        | .safe => if 0 < τ w then .active w (!turn) else .terminated turn (k + 1)
      else
        .terminated (!turn) (k + 1)

/-- Play state of the site percolation game starting at vertex $v$ after $k$ rounds. Under the
unseen-pre-round convention, if $v$ is `.trap` then play ends in $0$ moves with a win for $A$
(`terminated true 0`), and if $v$ is `.target` or a `.safe` leaf ($\tau(v) = 0$) then play ends in
$0$ moves with a loss for $A$ (`terminated false 0`). -/
def siteStateAfter (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : ℕ → PlayState
  | 0 =>
      match ω v with
      | .trap => .terminated true 0
      | .target => .terminated false 0
      | .safe => if 0 < τ v then .active v true else .terminated false 0
  | k + 1 => sitePlayStep τ ω σA σB k (siteStateAfter τ ω v σA σB k)

/-- Initial state of `siteStateAfter` at round $0$. -/
@[simp, grind =]
theorem siteStateAfter_zero (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    siteStateAfter τ ω v σA σB 0 =
      match ω v with
      | .trap => .terminated true 0
      | .target => .terminated false 0
      | .safe => if 0 < τ v then .active v true else .terminated false 0 := by rfl

/-- Step equation for `siteStateAfter` at round $k + 1$. -/
@[simp, grind =]
theorem siteStateAfter_succ (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) (k : ℕ) :
    siteStateAfter τ ω v σA σB (k + 1) =
      sitePlayStep τ ω σA σB k (siteStateAfter τ ω v σA σB k) := by rfl

/-- Duration in $\mathbb{N}_\infty$ of the site percolation game play under $(\sigma_A, \sigma_B)$,
equal to $(r : \mathbb{N}_\infty)$ if the play terminates in $r$ rounds and $\top$ otherwise. -/
noncomputable def sitePlayDuration (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : ℕ∞ :=
  ⨅ k : ℕ, match siteStateAfter τ ω v σA σB k with
    | .active _ _ => ⊤
    | .terminated _ r => (r : ℕ∞)

/-- Definitional unfolding of `sitePlayDuration`. -/
theorem sitePlayDuration_def (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    sitePlayDuration τ ω v σA σB =
      ⨅ k : ℕ, match siteStateAfter τ ω v σA σB k with
        | .active _ _ => ⊤
        | .terminated _ r => (r : ℕ∞) := by rfl

/-- Outcome of the site percolation game play under strategies $(\sigma_A, \sigma_B)$ starting at
vertex $v$. -/
noncomputable def sitePlayOutcome (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) : GameOutcome := by
  classical
  exact if ∃ k r, siteStateAfter τ ω v σA σB k = .terminated true r then .win
    else if ∃ k r, siteStateAfter τ ω v σA σB k = .terminated false r then .lose
    else .draw

/-- Definitional unfolding of `sitePlayOutcome`. -/
theorem sitePlayOutcome_def (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) :
    sitePlayOutcome τ ω v σA σB = by
      classical
      exact if ∃ k r, siteStateAfter τ ω v σA σB k = .terminated true r then .win
        else if ∃ k r, siteStateAfter τ ω v σA σB k = .terminated false r then .lose
        else .draw := by
  classical rfl

/-- Infinite-horizon winning set $\widetilde{W}$ for first player $A$ in the site percolation
game. -/
def siteWin (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | ∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB = .win}

/-- Membership characterization for `siteWin`. -/
theorem mem_siteWin_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ siteWin τ ω ↔ ∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB = .win := by rfl

/-- Infinite-horizon losing set $\widetilde{L}$ for first player $A$ (winning set for $B$) in the
site percolation game. -/
def siteLose (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | ∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB = .lose}

/-- Membership characterization for `siteLose`. -/
theorem mem_siteLose_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ siteLose τ ω ↔ ∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB = .lose := by rfl

/-- Infinite-horizon draw set $\widetilde{D}$ in the site percolation game. -/
def siteDraw (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) : Set (List ℕ) :=
  {v | (∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB ≠ .lose) ∧
    (∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB ≠ .win)}

/-- Membership characterization for `siteDraw`. -/
theorem mem_siteDraw_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ siteDraw τ ω ↔ (∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB ≠ .lose) ∧
      (∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB ≠ .win) := by rfl

/-- Finite-horizon winning set $\widetilde{W}_n$ of vertices from which the site percolation game
is won by $A$ in strictly fewer than $n$ rounds (`sitePlayDuration < n`). -/
def siteWinBy (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | ∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB = .win ∧ sitePlayDuration τ ω v σA σB < n}

/-- Membership characterization for `siteWinBy`. -/
theorem mem_siteWinBy_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {n : ℕ}
    {v : List ℕ} :
    v ∈ siteWinBy τ ω n ↔
      ∃ σA, ∀ σB, sitePlayOutcome τ ω v σA σB = .win ∧ sitePlayDuration τ ω v σA σB < n := by
  rfl

/-- Finite-horizon losing set $\widetilde{L}_n$ of vertices from which the site percolation game
is won by $B$ in strictly fewer than $n$ rounds (`sitePlayDuration < n`). -/
def siteLoseBy (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | ∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB = .lose ∧ sitePlayDuration τ ω v σA σB < n}

/-- Membership characterization for `siteLoseBy`. -/
theorem mem_siteLoseBy_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {n : ℕ}
    {v : List ℕ} :
    v ∈ siteLoseBy τ ω n ↔
      ∃ σB, ∀ σA, sitePlayOutcome τ ω v σA σB = .lose ∧ sitePlayDuration τ ω v σA σB < n := by
  rfl

/-- Optimal minimax duration $\widetilde{\mathcal{T}}(v) \in \mathbb{N}_\infty$ of the site
percolation game starting at $v$. -/
noncomputable def siteDuration (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) : ℕ∞ := by
  classical
  exact if v ∈ siteWin τ ω then
      ⨅ (σA : GameStrategy τ) (_ : ∀ σB, sitePlayOutcome τ ω v σA σB = .win),
        ⨆ σB, sitePlayDuration τ ω v σA σB
    else if v ∈ siteLose τ ω then
      ⨅ (σB : GameStrategy τ) (_ : ∀ σA, sitePlayOutcome τ ω v σA σB = .lose),
        ⨆ σA, sitePlayDuration τ ω v σA σB
    else ⊤

/-- Definitional unfolding of `siteDuration`. -/
theorem siteDuration_def (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (v : List ℕ) :
    siteDuration τ ω v = by
      classical
      exact if v ∈ siteWin τ ω then
          ⨅ (σA : GameStrategy τ) (_ : ∀ σB, sitePlayOutcome τ ω v σA σB = .win),
            ⨆ σB, sitePlayDuration τ ω v σA σB
        else if v ∈ siteLose τ ω then
          ⨅ (σB : GameStrategy τ) (_ : ∀ σA, sitePlayOutcome τ ω v σA σB = .lose),
            ⨆ σA, sitePlayDuration τ ω v σA σB
        else ⊤ := by
  classical rfl

/-- Finite-horizon continuation set
$\widetilde{D}_n = \{v \mid n \le \widetilde{\mathcal{T}}(v)\}$ of vertices from which the site
percolation game lasts at least $n$ rounds. -/
def siteDrawBy (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) : Set (List ℕ) :=
  {v | (n : ℕ∞) ≤ siteDuration τ ω v}

/-- Definitional unfolding of `siteDrawBy`. -/
theorem siteDrawBy_def (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) :
    siteDrawBy τ ω n = {v | (n : ℕ∞) ≤ siteDuration τ ω v} := by rfl

/-! #### 3.1 Simulation invariant with the bond game on pulled-back edge labels -/

private lemma siteStateAfter_sim_bondStateAfter {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} (hsafe : ω v = .safe)
    (σA σB : GameStrategy τ) (k : ℕ) :
    match bondStateAfter τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB k with
    | .active u turn =>
        siteStateAfter τ ω v σA σB k =
          if 0 < τ u then .active u turn else .terminated (!turn) k
    | .terminated won r =>
        ∃ r' ≤ r, siteStateAfter τ ω v σA σB k = .terminated won r' := by
  induction k with
  | zero =>
    simp [siteStateAfter_zero, hsafe]
  | succ k ih =>
    rw [bondStateAfter_succ, siteStateAfter_succ]
    cases hb : bondStateAfter τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB k with
    | terminated won r =>
      rw [hb] at ih
      obtain ⟨r', hr', hs⟩ := ih
      have hstep : bondPlayStep τ (fun p ↦ ω (p.1 ++ [p.2])) σA σB k (.terminated won r) =
          .terminated won r := rfl
      rw [hstep, hs]
      exact ⟨r', hr', by rw [sitePlayStep]⟩
    | active u turn =>
      rw [hb] at ih
      dsimp only at ih
      by_cases hu : 0 < τ u
      · have hs : siteStateAfter τ ω v σA σB k = .active u turn := by
          rw [ih, ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
        rw [hs]
        dsimp only [sitePlayStep]
        simp only [hu, ↓reduceDIte]
        have hstep : bondPlayStep τ (fun p ↦ ω (p.1 ++ [p.2])) σA σB k (.active u turn) =
            match ω (u ++ [(if turn then σA u hu else σB u hu).val]) with
            | .target => .terminated turn (k + 1)
            | .trap => .terminated (!turn) (k + 1)
            | .safe => .active (u ++ [(if turn then σA u hu else σB u hu).val]) (!turn) := by
          change (if h : 0 < τ u then _ else _) = _
          simp only [hu, ↓reduceDIte]
          rfl
        rw [hstep]
        cases hlbl : ω (u ++ [(if turn then σA u hu else σB u hu).val]) with
        | target => exact ⟨k + 1, le_rfl, rfl⟩
        | trap => exact ⟨k + 1, le_rfl, rfl⟩
        | safe => simp only [Bool.not_not]
      · have hs : siteStateAfter τ ω v σA σB k = .terminated (!turn) k := by
          rw [ih, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
        have hstep : bondPlayStep τ (fun p ↦ ω (p.1 ++ [p.2])) σA σB k (.active u turn) =
            .terminated (!turn) (k + 1) := by
          change (if h : 0 < τ u then _ else _) = _
          simp only [hu, ↓reduceDIte]
        rw [hstep, hs, sitePlayStep]
        exact ⟨k, Nat.le_succ k, rfl⟩

/-- When the starting vertex $v$ is `.safe`, `sitePlayOutcome` coincides with `bondPlayOutcome`
for the pulled-back edge coloring $(u, i) \mapsto \widetilde{\omega}(u \mathbin{++} [i])$. -/
theorem sitePlayOutcome_eq_bondPlayOutcome {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (hsafe : ω v = .safe) (σA σB : GameStrategy τ) :
    sitePlayOutcome τ ω v σA σB =
      bondPlayOutcome τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB := by
  have hterm : ∀ won : Bool,
      (∃ k r, siteStateAfter τ ω v σA σB k = .terminated won r) ↔
        (∃ k r, bondStateAfter τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB k = .terminated won r) := by
    intro won
    constructor
    · rintro ⟨k, r', hk⟩
      have hsim := siteStateAfter_sim_bondStateAfter hsafe σA σB k
      cases hb : bondStateAfter τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB k with
      | terminated w r =>
        rw [hb] at hsim
        obtain ⟨r'', _, hs⟩ := hsim
        rw [hk] at hs
        injection hs with hw _
        exact ⟨k, r, hw ▸ hb⟩
      | active u turn =>
        rw [hb] at hsim
        dsimp only at hsim
        by_cases hu : 0 < τ u
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim] at hsim
          rw [hk] at hsim; cases hsim
        · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim] at hsim
          rw [hk] at hsim
          injection hsim with hw _
          refine ⟨k + 1, k + 1, ?_⟩
          rw [bondStateAfter_succ, hb]
          change (if h : 0 < τ u then _ else _) = _
          simp only [hu, ↓reduceDIte, ← hw]
    · rintro ⟨k, r, hk⟩
      have hsim := siteStateAfter_sim_bondStateAfter hsafe σA σB k
      rw [hk] at hsim
      obtain ⟨r', _, hs⟩ := hsim
      exact ⟨k, r', hs⟩
  classical
  rw [sitePlayOutcome_def, bondPlayOutcome_def]
  by_cases h1 : ∃ k r, siteStateAfter τ ω v σA σB k = .terminated true r
  · have h1' := (hterm true).mp h1
    simp [h1, h1']
  · by_cases h2 : ∃ k r, siteStateAfter τ ω v σA σB k = .terminated false r
    · have h1' := mt (hterm true).mpr h1
      have h2' := (hterm false).mp h2
      simp [h1, h1', h2, h2']
    · have h1' := mt (hterm true).mpr h1
      have h2' := mt (hterm false).mpr h2
      simp [h1, h1', h2, h2']

private lemma sitePlayDuration_le_bondPlayDuration {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} (hsafe : ω v = .safe)
    (σA σB : GameStrategy τ) :
    sitePlayDuration τ ω v σA σB ≤
      bondPlayDuration τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB := by
  rw [bondPlayDuration_def]
  refine le_iInf fun k ↦ ?_
  have hsim := siteStateAfter_sim_bondStateAfter hsafe σA σB k
  cases hb : bondStateAfter τ (fun p ↦ ω (p.1 ++ [p.2])) v σA σB k with
  | active _ _ => exact le_top
  | terminated won r =>
    rw [hb] at hsim
    obtain ⟨r', hr', hs⟩ := hsim
    rw [sitePlayDuration_def]
    exact iInf_le_of_le k (by simp [hs, hr'])

/-! #### 3.2 Step-shift and strategy-grafting lemmas for finite-horizon site play -/

private lemma siteStateAfter_trap {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (htrap : ω v = .trap) (σA σB : GameStrategy τ) (k : ℕ) :
    siteStateAfter τ ω v σA σB k = .terminated true 0 := by
  induction k with
  | zero => simp [siteStateAfter_zero, htrap]
  | succ k ih => rw [siteStateAfter_succ, ih, sitePlayStep]

private lemma siteStateAfter_target {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (htarget : ω v = .target) (σA σB : GameStrategy τ) (k : ℕ) :
    siteStateAfter τ ω v σA σB k = .terminated false 0 := by
  induction k with
  | zero => simp [siteStateAfter_zero, htarget]
  | succ k ih => rw [siteStateAfter_succ, ih, sitePlayStep]

private lemma siteStateAfter_safe_leaf {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (hsafe : ω v = .safe) (hleaf : ¬ 0 < τ v) (σA σB : GameStrategy τ) (k : ℕ) :
    siteStateAfter τ ω v σA σB k = .terminated false 0 := by
  induction k with
  | zero => simp [siteStateAfter_zero, hsafe, hleaf]
  | succ k ih => rw [siteStateAfter_succ, ih, sitePlayStep]

private lemma siteStateAfter_terminated_mono {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k k' r : ℕ} {won : Bool} (hkk' : k ≤ k')
    (hk : siteStateAfter τ ω v σA σB k = .terminated won r) :
    siteStateAfter τ ω v σA σB k' = .terminated won r := by
  induction hkk' with
  | refl => exact hk
  | @step m _ ih => rw [siteStateAfter_succ, ih, sitePlayStep]

private lemma siteStateAfter_terminated_unique {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k₁ k₂ r₁ r₂ : ℕ} {w₁ w₂ : Bool}
    (h₁ : siteStateAfter τ ω v σA σB k₁ = .terminated w₁ r₁)
    (h₂ : siteStateAfter τ ω v σA σB k₂ = .terminated w₂ r₂) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  have hm₁ := siteStateAfter_terminated_mono (Nat.le_max_left k₁ k₂) h₁
  have hm₂ := siteStateAfter_terminated_mono (Nat.le_max_right k₁ k₂) h₂
  rw [hm₁] at hm₂
  injection hm₂ with hw hr
  exact ⟨hw, hr⟩

private lemma sitePlayDuration_eq_of_terminated {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ}
    {k r : ℕ} {won : Bool}
    (hk : siteStateAfter τ ω v σA σB k = .terminated won r) :
    sitePlayDuration τ ω v σA σB = (r : ℕ∞) := by
  refine le_antisymm (iInf_le_of_le k (by simp [hk])) (le_iInf fun m ↦ ?_)
  cases hm : siteStateAfter τ ω v σA σB m with
  | active _ _ => exact le_top
  | terminated w' r' =>
    obtain ⟨_, rfl⟩ := siteStateAfter_terminated_unique hk hm
    exact le_rfl

private lemma sitePlayOutcome_eq_win_iff {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} :
    sitePlayOutcome τ ω v σA σB = .win ↔
      ∃ k r, siteStateAfter τ ω v σA σB k = .terminated true r := by
  classical
  simp only [sitePlayOutcome]
  split_ifs with h₁ <;> simp [h₁]

private lemma sitePlayOutcome_eq_lose_iff {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v : List ℕ} {σA σB : GameStrategy τ} :
    sitePlayOutcome τ ω v σA σB = .lose ↔
      ∃ k r, siteStateAfter τ ω v σA σB k = .terminated false r := by
  classical
  simp only [sitePlayOutcome]
  split_ifs with h₁ h₂
  · constructor
    · intro h; cases h
    · rintro ⟨k₂, r₂, hk₂⟩
      obtain ⟨k₁, r₁, hk₁⟩ := h₁
      obtain ⟨hw, _⟩ := siteStateAfter_terminated_unique hk₁ hk₂
      cases hw
  · simp [h₂]
  · simp [h₂]

private lemma sitePlay_trap {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (htrap : ω v = .trap) (σA σB : GameStrategy τ) :
    sitePlayOutcome τ ω v σA σB = .win ∧ sitePlayDuration τ ω v σA σB = 0 :=
  ⟨sitePlayOutcome_eq_win_iff.mpr ⟨0, 0, siteStateAfter_trap htrap σA σB 0⟩,
    sitePlayDuration_eq_of_terminated (siteStateAfter_trap htrap σA σB 0)⟩

private lemma sitePlay_target {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (htarget : ω v = .target) (σA σB : GameStrategy τ) :
    sitePlayOutcome τ ω v σA σB = .lose ∧ sitePlayDuration τ ω v σA σB = 0 :=
  ⟨sitePlayOutcome_eq_lose_iff.mpr ⟨0, 0, siteStateAfter_target htarget σA σB 0⟩,
    sitePlayDuration_eq_of_terminated (siteStateAfter_target htarget σA σB 0)⟩

private lemma sitePlay_safe_leaf {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} (hsafe : ω v = .safe) (hleaf : ¬ 0 < τ v) (σA σB : GameStrategy τ) :
    sitePlayOutcome τ ω v σA σB = .lose ∧ sitePlayDuration τ ω v σA σB = 0 :=
  ⟨sitePlayOutcome_eq_lose_iff.mpr ⟨0, 0, siteStateAfter_safe_leaf hsafe hleaf σA σB 0⟩,
    sitePlayDuration_eq_of_terminated (siteStateAfter_safe_leaf hsafe hleaf σA σB 0)⟩

private def siteShiftRound : PlayState → PlayState
  | .active u turn => .active u (!turn)
  | .terminated won r => .terminated (!won) (r + 1)

private def siteSwapOutcome : GameOutcome → GameOutcome
  | .win => .lose
  | .lose => .win
  | .draw => .draw

private lemma sitePlayStep_shiftRound (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (σA σB : GameStrategy τ) (k : ℕ) (st : PlayState) :
    sitePlayStep τ ω σA σB (k + 1) (siteShiftRound st) =
      siteShiftRound (sitePlayStep τ ω σB σA k st) := by
  cases st with
  | terminated won r => rfl
  | active u turn =>
    dsimp only [siteShiftRound, sitePlayStep]
    by_cases hu : 0 < τ u
    · simp only [hu, ↓reduceDIte]
      have hturn : (if !turn then σA u hu else σB u hu) =
          (if turn then σB u hu else σA u hu) := by cases turn <;> rfl
      rw [hturn]
      let w := u ++ [(if turn then σB u hu else σA u hu).val]
      cases ω w with
      | target => rfl
      | trap => rfl
      | safe =>
        by_cases hw : 0 < τ w <;> simp only [w, hw, ↓reduceIte]
    · simp only [hu, ↓reduceDIte]

private lemma siteStateAfter_safe_pos_succ (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (σA σB : GameStrategy τ) (hsafe : ω v = .safe) (hv : 0 < τ v) (m : ℕ) :
    siteStateAfter τ ω v σA σB (m + 1) =
      siteShiftRound (siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m) := by
  induction m with
  | zero =>
    simp only [siteStateAfter_succ, siteStateAfter_zero, hsafe, hv, ↓reduceIte, sitePlayStep,
      ↓reduceDIte]
    let w := v ++ [(σA v hv).val]
    cases ω w with
    | trap => rfl
    | target => rfl
    | safe =>
      by_cases hw : 0 < τ w
      · simp only [w, hw, ↓reduceIte]; rfl
      · simp only [w, hw, ↓reduceIte]; rfl
  | succ m ih =>
    rw [siteStateAfter_succ, ih, sitePlayStep_shiftRound, ← siteStateAfter_succ]

private lemma sitePlayOutcome_safe_pos {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {σA σB : GameStrategy τ} (hsafe : ω v = .safe) (hv : 0 < τ v) :
    sitePlayOutcome τ ω v σA σB =
      siteSwapOutcome (sitePlayOutcome τ ω (v ++ [(σA v hv).val]) σB σA) ∧
      sitePlayDuration τ ω v σA σB =
        sitePlayDuration τ ω (v ++ [(σA v hv).val]) σB σA + 1 := by
  have hterm_iff : ∀ won, (∃ k r, siteStateAfter τ ω v σA σB k = .terminated won r) ↔
      ∃ m s, siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated (!won) s := by
    intro won
    constructor
    · rintro ⟨k, r, hk⟩
      cases k with
      | zero =>
        simp only [siteStateAfter_zero, hsafe, hv, ↓reduceIte] at hk
        cases hk
      | succ m =>
        rw [siteStateAfter_safe_pos_succ τ ω v σA σB hsafe hv m] at hk
        cases hm : siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
        | active _ _ => rw [hm, siteShiftRound] at hk; cases hk
        | terminated w' s =>
          rw [hm, siteShiftRound] at hk
          injection hk with hw _
          exact ⟨m, s, by rw [← hw, Bool.not_not]; exact hm⟩
    · rintro ⟨m, s, hm⟩
      refine ⟨m + 1, s + 1, ?_⟩
      rw [siteStateAfter_safe_pos_succ τ ω v σA σB hsafe hv m, hm, siteShiftRound, Bool.not_not]
  constructor
  · classical
    by_cases hw : ∃ m s, siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated false s
    · rw [sitePlayOutcome_eq_win_iff.mpr ((hterm_iff true).mpr hw),
        sitePlayOutcome_eq_lose_iff.mpr hw]; rfl
    · by_cases hl : ∃ m s, siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated true s
      · rw [sitePlayOutcome_eq_lose_iff.mpr ((hterm_iff false).mpr hl),
          sitePlayOutcome_eq_win_iff.mpr hl]; rfl
      · have hnw : ¬ ∃ k r, siteStateAfter τ ω v σA σB k = .terminated true r :=
          mt (hterm_iff true).mp hw
        have hnl : ¬ ∃ k r, siteStateAfter τ ω v σA σB k = .terminated false r :=
          mt (hterm_iff false).mp hl
        simp [sitePlayOutcome, hw, hl, hnw, hnl, siteSwapOutcome]
  · classical
    by_cases hex : ∃ m w s, siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m = .terminated w s
    · obtain ⟨m, w, s, hm⟩ := hex
      have hk : siteStateAfter τ ω v σA σB (m + 1) = .terminated (!w) (s + 1) := by
        rw [siteStateAfter_safe_pos_succ τ ω v σA σB hsafe hv m, hm, siteShiftRound]
      rw [sitePlayDuration_eq_of_terminated hk, sitePlayDuration_eq_of_terminated hm, Nat.cast_add,
        Nat.cast_one]
    · push Not at hex
      have hd1 : sitePlayDuration τ ω (v ++ [(σA v hv).val]) σB σA = ⊤ := by
        refine top_unique (le_iInf fun m ↦ ?_)
        cases hm : siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
        | active _ _ => exact le_rfl
        | terminated w s => exact (hex m w s hm).elim
      have hd2 : sitePlayDuration τ ω v σA σB = ⊤ := by
        refine top_unique (le_iInf fun k ↦ ?_)
        cases k with
        | zero => simp [siteStateAfter_zero, hsafe, hv]
        | succ m =>
          rw [siteStateAfter_safe_pos_succ τ ω v σA σB hsafe hv m]
          cases hm : siteStateAfter τ ω (v ++ [(σA v hv).val]) σB σA m with
          | active _ _ => simp [siteShiftRound]
          | terminated w s => exact (hex m w s hm).elim
      rw [hd1, hd2, top_add]

private lemma siteStateAfter_active_prefix {τ : List ℕ → ℕ}
    {ω : List ℕ → PercolationLabel} {v u : List ℕ} {turn : Bool}
    {σA σB : GameStrategy τ} {k : ℕ}
    (hstate : siteStateAfter τ ω v σA σB k = .active u turn) :
    v <+: u := by
  induction k generalizing u turn with
  | zero =>
    rw [siteStateAfter_zero] at hstate
    cases hlbl : ω v <;> rw [hlbl] at hstate
    · cases hstate
    · cases hstate
    · split_ifs at hstate with hv
      · injection hstate with hu _
        exact hu ▸ List.prefix_refl v
  | succ k ih =>
    rw [siteStateAfter_succ] at hstate
    cases hs : siteStateAfter τ ω v σA σB k with
    | terminated _ _ => rw [hs, sitePlayStep] at hstate; cases hstate
    | active w t =>
      have hpref := ih hs
      rw [hs, sitePlayStep] at hstate
      by_cases hw : 0 < τ w
      · simp only [hw, ↓reduceDIte] at hstate
        cases hlbl : ω (w ++ [(if t then σA w hw else σB w hw).val]) <;>
          simp only [hlbl] at hstate
        · cases hstate
        · cases hstate
        · by_cases hnext : 0 < τ (w ++ [(if t then σA w hw else σB w hw).val]) <;>
            simp only [hnext, ↓reduceIte] at hstate
          · injection hstate with hu _
            exact hu ▸ hpref.trans (List.prefix_append w _)
          · cases hstate
      · simp only [hw, ↓reduceDIte] at hstate; cases hstate

private lemma siteStateAfter_congr {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {σA σA' σB σB' : GameStrategy τ}
    (hA : ∀ u h, v <+: u → σA u h = σA' u h)
    (hB : ∀ u h, v <+: u → σB u h = σB' u h) (k : ℕ) :
    siteStateAfter τ ω v σA σB k = siteStateAfter τ ω v σA' σB' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [siteStateAfter_succ, siteStateAfter_succ, ← ih]
    cases hs : siteStateAfter τ ω v σA σB k with
    | terminated _ _ => rfl
    | active u turn =>
      have hpref := siteStateAfter_active_prefix hs
      dsimp only [sitePlayStep]
      by_cases hu : 0 < τ u
      · simp only [hu, ↓reduceDIte, hA u hu hpref, hB u hu hpref]
      · simp only [hu, ↓reduceDIte]

private lemma sitePlayOutcome_congr {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {σA σA' σB σB' : GameStrategy τ}
    (hA : ∀ u h, v <+: u → σA u h = σA' u h)
    (hB : ∀ u h, v <+: u → σB u h = σB' u h) :
    sitePlayOutcome τ ω v σA σB = sitePlayOutcome τ ω v σA' σB' ∧
      sitePlayDuration τ ω v σA σB = sitePlayDuration τ ω v σA' σB' := by
  have hst : siteStateAfter τ ω v σA σB = siteStateAfter τ ω v σA' σB' :=
    funext (siteStateAfter_congr hA hB)
  exact ⟨by dsimp only [sitePlayOutcome]; rw [hst], by dsimp only [sitePlayDuration]; rw [hst]⟩

private def siteGraftStrategy (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ) : GameStrategy τ :=
  fun u hu ↦
    if huv : u = v then (rootChoice (huv ▸ hu)).cast (by rw [huv])
    else match u.drop v.length with
      | i :: _ => sub i u hu
      | [] => ⟨0, hu⟩

private lemma siteGraftStrategy_root (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ) (hv : 0 < τ v) :
    siteGraftStrategy τ v rootChoice sub v hv = rootChoice hv := by
  simp [siteGraftStrategy]

private lemma siteGraftStrategy_child_prefix (τ : List ℕ → ℕ) (v : List ℕ)
    (rootChoice : 0 < τ v → Fin (τ v)) (sub : ℕ → GameStrategy τ)
    (i : ℕ) {u : List ℕ} (hu : 0 < τ u) (hpref : v ++ [i] <+: u) :
    siteGraftStrategy τ v rootChoice sub u hu = sub i u hu := by
  obtain ⟨w, rfl⟩ := hpref
  have hne : v ++ [i] ++ w ≠ v := fun h ↦ by
    have hlen := congrArg List.length h; simp at hlen
  have hdrop : (v ++ [i] ++ w).drop v.length = i :: w := by
    rw [List.append_assoc, List.drop_left]; rfl
  dsimp only [siteGraftStrategy]
  split_ifs with huv
  · exact (hne huv).elim
  · rw [hdrop]

private lemma enat_add_one_lt_succ_iff {x : ℕ∞} {n : ℕ} :
    x + 1 < ((n + 1 : ℕ) : ℕ∞) ↔ x < (n : ℕ∞) := by
  cases x with
  | top => simp
  | coe m => norm_cast; omega

/-! #### 3.3 Monotonicity, one-step recurrences, compactness, determinacy, and shift invariance -/

/-- At $n = 0$, no vertex belongs to $\widetilde{W}_0$ (`siteWinBy τ ω 0 = ∅`). -/
@[simp, grind =]
theorem siteWinBy_zero (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    siteWinBy τ ω 0 = ∅ := by
  ext v; simp [siteWinBy]

/-- At $n = 0$, no vertex belongs to $\widetilde{L}_0$ (`siteLoseBy τ ω 0 = ∅`). -/
@[simp, grind =]
theorem siteLoseBy_zero (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    siteLoseBy τ ω 0 = ∅ := by
  ext v; simp [siteLoseBy]

/-- Monotonicity of $\widetilde{W}_n$ in the round bound $n$. -/
theorem siteWinBy_mono {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {m n : ℕ}
    (hmn : m ≤ n) : siteWinBy τ ω m ⊆ siteWinBy τ ω n :=
  fun _ ⟨σA, hσA⟩ ↦ ⟨σA, fun σB ↦ ⟨(hσA σB).1, (hσA σB).2.trans_le (Nat.cast_le.mpr hmn)⟩⟩

/-- Monotonicity of $\widetilde{L}_n$ in the round bound $n$. -/
theorem siteLoseBy_mono {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {m n : ℕ}
    (hmn : m ≤ n) : siteLoseBy τ ω m ⊆ siteLoseBy τ ω n :=
  fun _ ⟨σB, hσB⟩ ↦ ⟨σB, fun σA ↦ ⟨(hσB σA).1, (hσB σA).2.trans_le (Nat.cast_le.mpr hmn)⟩⟩

/-- Every $\widetilde{W}_n$ vertex belongs to the infinite-horizon winning set $\widetilde{W}$. -/
theorem siteWinBy_subset_siteWin (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) :
    siteWinBy τ ω n ⊆ siteWin τ ω :=
  fun _ ⟨σA, hσA⟩ ↦ ⟨σA, fun σB ↦ (hσA σB).1⟩

/-- Every $\widetilde{L}_n$ vertex belongs to the infinite-horizon losing set $\widetilde{L}$. -/
theorem siteLoseBy_subset_siteLose (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) (n : ℕ) :
    siteLoseBy τ ω n ⊆ siteLose τ ω :=
  fun _ ⟨σB, hσB⟩ ↦ ⟨σB, fun σA ↦ (hσB σA).1⟩

/-- Disjointness of $\widetilde{W}$ and $\widetilde{L}$ in the site percolation game. -/
theorem disjoint_siteWin_siteLose (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    Disjoint (siteWin τ ω) (siteLose τ ω) := by
  rw [Set.disjoint_left]; rintro v ⟨σA, hA⟩ ⟨σB, hB⟩; cases (hA σB).symm.trans (hB σA)

/-- One-step recursive characterization of $\widetilde{W}_{n+1}$ in the site percolation game for
all $n \in \mathbb{N}$: $v \in \widetilde{W}_{n+1}$ iff $v$ is `.trap`, or $v$ is `.safe` and has a
child in $\widetilde{L}_n$. -/
theorem mem_siteWinBy_succ_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ siteWinBy τ ω (n + 1) ↔
      ω v = .trap ∨ (ω v = .safe ∧ ∃ i : Fin (τ v), v ++ [i.val] ∈ siteLoseBy τ ω n) := by
  cases hlbl : ω v with
  | trap =>
    simp only [siteWinBy, mem_ofPred_eq, true_or, iff_true]
    exact ⟨default, fun σB ↦ ⟨(sitePlay_trap hlbl default σB).1,
      by simp [(sitePlay_trap hlbl default σB).2]⟩⟩
  | target =>
    simp only [siteWinBy, mem_ofPred_eq]
    constructor
    · rintro ⟨σA, h⟩
      have ht := (sitePlay_target hlbl σA default).1
      rw [(h default).1] at ht; cases ht
    · rintro (h | ⟨h, _⟩) <;> cases h
  | safe =>
    simp only [siteWinBy, siteLoseBy, mem_ofPred_eq, reduceCtorEq, true_and, false_or]
    by_cases hv : 0 < τ v
    · constructor
      · rintro ⟨σA, hσA⟩
        let i := σA v hv
        refine ⟨i, σA, fun σA_sub ↦ ?_⟩
        let σB' := siteGraftStrategy τ v (fun h ↦ ⟨0, h⟩) (fun _ ↦ σA_sub)
        obtain ⟨hout, hdur⟩ := hσA σB'
        obtain ⟨hswap, hd⟩ := sitePlayOutcome_safe_pos (σA := σA) (σB := σB') hlbl hv
        have hcong := sitePlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB') (σA' := σA_sub) (σB := σA) (σB' := σA)
          (fun u hu hp ↦ siteGraftStrategy_child_prefix τ v _ _ i.val hu hp) (fun _ _ _ ↦ rfl)
        rw [hout, hcong.1] at hswap
        rw [hd, hcong.2, enat_add_one_lt_succ_iff] at hdur
        refine ⟨?_, hdur⟩
        cases hsub : sitePlayOutcome τ ω (v ++ [i.val]) σA_sub σA <;>
          rw [hsub] at hswap <;> cases hswap
      · rintro ⟨i, σB_sub, hsub⟩
        let σA := siteGraftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub)
        have hroot : σA v hv = i := siteGraftStrategy_root _ _ _ _ hv
        refine ⟨σA, fun σB ↦ ?_⟩
        obtain ⟨hswap, hd⟩ := sitePlayOutcome_safe_pos (σA := σA) (σB := σB) hlbl hv
        rw [hroot] at hswap hd
        have hcong := sitePlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB) (σA' := σB) (σB := σA) (σB' := σB_sub)
          (fun _ _ _ ↦ rfl) (fun u hu hp ↦ siteGraftStrategy_child_prefix τ v _ _ i.val hu hp)
        obtain ⟨hlose, hdur⟩ := hsub σB
        rw [hcong.1, hlose] at hswap
        rw [hcong.2] at hd
        exact ⟨hswap, hd ▸ enat_add_one_lt_succ_iff.mpr hdur⟩
    · constructor
      · rintro ⟨σA, hσA⟩
        have hl := (sitePlay_safe_leaf hlbl hv σA default).1
        rw [(hσA default).1] at hl; cases hl
      · rintro ⟨i, _⟩
        exact (hv i.pos).elim

/-- One-step recursive characterization of $\widetilde{L}_{n+1}$ in the site percolation game for
all $n \in \mathbb{N}$: $v \in \widetilde{L}_{n+1}$ iff $v$ is `.target`, or $v$ is `.safe` and
every child of $v$ belongs to $\widetilde{W}_n$. -/
theorem mem_siteLoseBy_succ_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ siteLoseBy τ ω (n + 1) ↔
      ω v = .target ∨ (ω v = .safe ∧ ∀ i : Fin (τ v), v ++ [i.val] ∈ siteWinBy τ ω n) := by
  cases hlbl : ω v with
  | target =>
    simp only [siteLoseBy, mem_ofPred_eq, true_or, iff_true]
    exact ⟨default, fun σA ↦ ⟨(sitePlay_target hlbl σA default).1,
      by simp [(sitePlay_target hlbl σA default).2]⟩⟩
  | trap =>
    simp only [siteLoseBy, mem_ofPred_eq]
    constructor
    · rintro ⟨σB, h⟩
      have ht := (sitePlay_trap hlbl default σB).1
      rw [(h default).1] at ht; cases ht
    · rintro (h | ⟨h, _⟩) <;> cases h
  | safe =>
    simp only [siteLoseBy, siteWinBy, mem_ofPred_eq, reduceCtorEq, true_and, false_or]
    by_cases hv : 0 < τ v
    · constructor
      · rintro ⟨σB, hσB⟩ i
        refine ⟨σB, fun σB_sub ↦ ?_⟩
        let σA := siteGraftStrategy τ v (fun _ ↦ i) (fun _ ↦ σB_sub)
        have hroot : σA v hv = i := siteGraftStrategy_root _ _ _ _ hv
        obtain ⟨hout, hdur⟩ := hσB σA
        obtain ⟨hswap, hd⟩ := sitePlayOutcome_safe_pos (σA := σA) (σB := σB) hlbl hv
        rw [hroot] at hswap hd
        have hcong := sitePlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB) (σA' := σB) (σB := σA) (σB' := σB_sub)
          (fun _ _ _ ↦ rfl) (fun u hu hp ↦ siteGraftStrategy_child_prefix τ v _ _ i.val hu hp)
        rw [hout, hcong.1] at hswap
        rw [hd, hcong.2, enat_add_one_lt_succ_iff] at hdur
        refine ⟨?_, hdur⟩
        cases hsub : sitePlayOutcome τ ω (v ++ [i.val]) σB σB_sub <;>
          rw [hsub] at hswap <;> cases hswap
      · intro hall
        classical
        let sub : ℕ → GameStrategy τ := fun k ↦
          if hk : k < τ v then (hall ⟨k, hk⟩).choose else default
        let σB := siteGraftStrategy τ v (fun h ↦ ⟨0, h⟩) sub
        refine ⟨σB, fun σA ↦ ?_⟩
        let i := σA v hv
        have hsub_eq : sub i.val = (hall i).choose := by simp [sub, i.isLt]
        have hspec := (hall i).choose_spec σA
        obtain ⟨hswap, hd⟩ := sitePlayOutcome_safe_pos (σA := σA) (σB := σB) hlbl hv
        have hcong := sitePlayOutcome_congr (τ := τ) (ω := ω) (v := v ++ [i.val])
          (σA := σB) (σA' := (hall i).choose) (σB := σA) (σB' := σA)
          (fun u hu hp ↦ (siteGraftStrategy_child_prefix τ v _ _ i.val hu hp).trans
            (by rw [hsub_eq])) (fun _ _ _ ↦ rfl)
        rw [hcong.1, hspec.1] at hswap
        rw [hcong.2] at hd
        exact ⟨hswap, hd ▸ enat_add_one_lt_succ_iff.mpr hspec.2⟩
    · constructor
      · intro _ i
        exact (hv i.pos).elim
      · intro _
        exact ⟨default, fun σA ↦ ⟨(sitePlay_safe_leaf hlbl hv σA default).1,
          by simp [(sitePlay_safe_leaf hlbl hv σA default).2]⟩⟩

/-- Characterization of `siteWinBy τ ω 1`: in $0$ moves (`< 1`), $v \in \widetilde{W}_1$ iff
$v$ is `.trap`. -/
@[simp, grind =]
theorem mem_siteWinBy_one_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ siteWinBy τ ω 1 ↔ ω v = .trap := by
  rw [mem_siteWinBy_succ_iff]
  simp

/-- Characterization of `siteLoseBy τ ω 1`: in $0$ moves (`< 1`), $v \in \widetilde{L}_1$ iff
$v$ is `.target` or $v$ is a `.safe` leaf ($\tau(v) = 0$). -/
@[simp, grind =]
theorem mem_siteLoseBy_one_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel} {v : List ℕ} :
    v ∈ siteLoseBy τ ω 1 ↔ ω v = .target ∨ (ω v = .safe ∧ τ v = 0) := by
  rw [mem_siteLoseBy_succ_iff]
  simp only [siteWinBy_zero, mem_empty_iff_false]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  constructor
  · intro h
    by_contra hne
    exact h ⟨0, Nat.pos_of_ne_zero hne⟩
  · rintro h ⟨_, hi⟩
    omega

/-- Exact link between `siteWin` and `bondWin` for the pulled-back edge coloring
$(u, i) \mapsto \widetilde{\omega}(u \mathbin{++} [i])$. -/
theorem mem_siteWin_iff_bondWin {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} :
    v ∈ siteWin τ ω ↔
      ω v = .trap ∨ (ω v = .safe ∧ v ∈ bondWin τ (fun p ↦ ω (p.1 ++ [p.2]))) := by
  cases hlbl : ω v with
  | trap =>
    simp only [siteWin, mem_ofPred_eq, true_or, iff_true]
    exact ⟨default, fun σB ↦ (sitePlay_trap hlbl default σB).1⟩
  | target =>
    simp only [siteWin, mem_ofPred_eq]
    constructor
    · rintro ⟨σA, h⟩
      have ht := (sitePlay_target hlbl σA default).1
      rw [h default] at ht; cases ht
    · rintro (h | ⟨h, _⟩) <;> cases h
  | safe =>
    simp only [siteWin, mem_bondWin_iff, mem_ofPred_eq, true_and]
    constructor
    · rintro ⟨σA, hσA⟩
      exact Or.inr ⟨σA, fun σB ↦ by
        rw [← sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]; exact hσA σB⟩
    · rintro (h | ⟨σA, hσA⟩)
      · cases h
      · exact ⟨σA, fun σB ↦ by
          rw [sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]; exact hσA σB⟩

/-- Exact link between `siteLose` and `bondLose` for the pulled-back edge coloring
$(u, i) \mapsto \widetilde{\omega}(u \mathbin{++} [i])$. -/
theorem mem_siteLose_iff_bondLose {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} :
    v ∈ siteLose τ ω ↔
      ω v = .target ∨ (ω v = .safe ∧ v ∈ bondLose τ (fun p ↦ ω (p.1 ++ [p.2]))) := by
  cases hlbl : ω v with
  | target =>
    simp only [siteLose, mem_ofPred_eq, true_or, iff_true]
    exact ⟨default, fun σA ↦ (sitePlay_target hlbl σA default).1⟩
  | trap =>
    simp only [siteLose, mem_ofPred_eq]
    constructor
    · rintro ⟨σB, h⟩
      have ht := (sitePlay_trap hlbl default σB).1
      rw [h default] at ht; cases ht
    · rintro (h | ⟨h, _⟩) <;> cases h
  | safe =>
    simp only [siteLose, mem_bondLose_iff, mem_ofPred_eq, true_and]
    constructor
    · rintro ⟨σB, hσB⟩
      exact Or.inr ⟨σB, fun σA ↦ by
        rw [← sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]; exact hσB σA⟩
    · rintro (h | ⟨σB, hσB⟩)
      · cases h
      · exact ⟨σB, fun σA ↦ by
          rw [sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]; exact hσB σA⟩

/-- Compactness of finite-horizon winning sets in the site percolation game:
$\bigcup_{n=0}^\infty \widetilde{W}_n = \widetilde{W}$. -/
theorem iUnion_siteWinBy_eq_siteWin (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    (⋃ n : ℕ, siteWinBy τ ω n) = siteWin τ ω := by
  refine Subset.antisymm (iUnion_subset (siteWinBy_subset_siteWin τ ω)) fun v hv ↦ ?_
  rw [mem_siteWin_iff_bondWin] at hv
  rcases hv with htrap | ⟨hsafe, hbond⟩
  · exact mem_iUnion.mpr ⟨1, mem_siteWinBy_one_iff.mpr htrap⟩
  · rw [← iUnion_bondWinBy_eq_bondWin, mem_iUnion] at hbond
    obtain ⟨n, σA, hσA⟩ := hbond
    refine mem_iUnion.mpr ⟨n + 1, σA, fun σB ↦ ?_⟩
    obtain ⟨hout, hdur⟩ := hσA σB
    refine ⟨by rw [sitePlayOutcome_eq_bondPlayOutcome hsafe σA σB]; exact hout, ?_⟩
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
    exact ((sitePlayDuration_le_bondPlayDuration hsafe σA σB).trans hdur).trans_lt hlt

/-- Compactness of finite-horizon losing sets in the site percolation game:
$\bigcup_{n=0}^\infty \widetilde{L}_n = \widetilde{L}$. -/
theorem iUnion_siteLoseBy_eq_siteLose (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    (⋃ n : ℕ, siteLoseBy τ ω n) = siteLose τ ω := by
  refine Subset.antisymm (iUnion_subset (siteLoseBy_subset_siteLose τ ω)) fun v hv ↦ ?_
  rw [mem_siteLose_iff_bondLose] at hv
  rcases hv with htarget | ⟨hsafe, hbond⟩
  · exact mem_iUnion.mpr ⟨1, mem_siteLoseBy_one_iff.mpr (Or.inl htarget)⟩
  · rw [← iUnion_bondLoseBy_eq_bondLose, mem_iUnion] at hbond
    obtain ⟨n, σB, hσB⟩ := hbond
    refine mem_iUnion.mpr ⟨n + 1, σB, fun σA ↦ ?_⟩
    obtain ⟨hout, hdur⟩ := hσB σA
    refine ⟨by rw [sitePlayOutcome_eq_bondPlayOutcome hsafe σA σB]; exact hout, ?_⟩
    have hlt : (n : ℕ∞) < ((n + 1 : ℕ) : ℕ∞) := by norm_cast; omega
    exact ((sitePlayDuration_le_bondPlayDuration hsafe σA σB).trans hdur).trans_lt hlt

/-- Exact link between `siteDraw` and `bondDraw` for the pulled-back edge coloring. -/
theorem mem_siteDraw_iff_bondDraw {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} :
    v ∈ siteDraw τ ω ↔
      ω v = .safe ∧ v ∈ bondDraw τ (fun p ↦ ω (p.1 ++ [p.2])) := by
  cases hlbl : ω v with
  | trap =>
    simp only [siteDraw, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨σB, hB⟩⟩
      exact (hB default (sitePlay_trap hlbl default σB).1).elim
    · rintro ⟨h, _⟩; cases h
  | target =>
    simp only [siteDraw, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨σA, hA⟩, _⟩
      exact (hA default (sitePlay_target hlbl σA default).1).elim
    · rintro ⟨h, _⟩; cases h
  | safe =>
    simp only [siteDraw, mem_bondDraw_iff, mem_ofPred_eq, true_and]
    refine and_congr (exists_congr fun σA ↦ forall_congr' fun σB ↦ ?_)
      (exists_congr fun σB ↦ forall_congr' fun σA ↦ ?_)
    · rw [sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]
    · rw [sitePlayOutcome_eq_bondPlayOutcome hlbl σA σB]

/-- Determinacy of the site percolation game:
$\widetilde{D} = (\widetilde{W} \cup \widetilde{L})^c$. -/
theorem siteDraw_eq_compl (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    siteDraw τ ω = (siteWin τ ω ∪ siteLose τ ω)ᶜ := by
  ext v
  rw [mem_siteDraw_iff_bondDraw, mem_compl_iff, mem_union, mem_siteWin_iff_bondWin,
    mem_siteLose_iff_bondLose]
  have hbd : v ∈ bondDraw τ (fun p ↦ ω (p.1 ++ [p.2])) ↔
      v ∉ bondWin τ (fun p ↦ ω (p.1 ++ [p.2])) ∧
        v ∉ bondLose τ (fun p ↦ ω (p.1 ++ [p.2])) := by
    rw [bondDraw_eq_compl, mem_compl_iff, mem_union, not_or]
  rw [hbd]
  cases ω v <;> simp

/-- Characterization of `siteDuration τ ω v < n` in terms of $\widetilde{W}_n$ and
$\widetilde{L}_n$. -/
theorem siteDuration_lt_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    siteDuration τ ω v < n ↔ v ∈ siteWinBy τ ω n ∨ v ∈ siteLoseBy τ ω n := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    have hlt_eq : ∀ x : ℕ∞, x < ((m + 1 : ℕ) : ℕ∞) ↔ x ≤ (m : ℕ∞) := fun x ↦ by
      cases x with
      | top => simp
      | coe r => norm_cast; omega
    constructor
    · intro hlt
      simp only [siteDuration] at hlt
      split_ifs at hlt with hw hl
      · rw [iInf_lt_iff] at hlt
        obtain ⟨σA, hlt⟩ := hlt
        rw [iInf_lt_iff] at hlt
        obtain ⟨hwin, hsup⟩ := hlt
        exact Or.inl ⟨σA, fun σB ↦ ⟨hwin σB,
          (le_iSup (fun σB' ↦ sitePlayDuration τ ω v σA σB') σB).trans_lt hsup⟩⟩
      · rw [iInf_lt_iff] at hlt
        obtain ⟨σB, hlt⟩ := hlt
        rw [iInf_lt_iff] at hlt
        obtain ⟨hlose, hsup⟩ := hlt
        exact Or.inr ⟨σB, fun σA ↦ ⟨hlose σA,
          (le_iSup (fun σA' ↦ sitePlayDuration τ ω v σA' σB) σA).trans_lt hsup⟩⟩
      · simp at hlt
    · rintro (hW | hL)
      · have hw : v ∈ siteWin τ ω := siteWinBy_subset_siteWin τ ω (m + 1) hW
        obtain ⟨σA, hσA⟩ := hW
        simp only [siteDuration, hw, ↓reduceIte, hlt_eq]
        exact iInf₂_le_of_le σA (fun σB ↦ (hσA σB).1)
          (iSup_le fun σB ↦ (hlt_eq _).mp (hσA σB).2)
      · have hl : v ∈ siteLose τ ω := siteLoseBy_subset_siteLose τ ω (m + 1) hL
        have hnw : v ∉ siteWin τ ω :=
          Disjoint.notMem_of_mem_right (disjoint_siteWin_siteLose τ ω) hl
        obtain ⟨σB, hσB⟩ := hL
        simp only [siteDuration, hnw, hl, ↓reduceIte, hlt_eq]
        exact iInf₂_le_of_le σB (fun σA ↦ (hσB σA).1)
          (iSup_le fun σA ↦ (hlt_eq _).mp (hσB σA).2)

/-- Membership in $\widetilde{D}_n$ (`siteDrawBy τ ω n`) is equivalent to lying outside both
$\widetilde{W}_n$ and $\widetilde{L}_n$. -/
theorem mem_siteDrawBy_iff {τ : List ℕ → ℕ} {ω : List ℕ → PercolationLabel}
    {v : List ℕ} {n : ℕ} :
    v ∈ siteDrawBy τ ω n ↔ v ∉ siteWinBy τ ω n ∧ v ∉ siteLoseBy τ ω n := by
  rw [siteDrawBy_def, mem_ofPred_eq, ← not_lt, siteDuration_lt_iff, not_or]

/-- Intersection of finite-horizon continuation sets equals the site draw set:
$\bigcap_{n=0}^\infty \widetilde{D}_n = \widetilde{D}$. -/
theorem iInter_siteDrawBy_eq_siteDraw (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel) :
    (⋂ n : ℕ, siteDrawBy τ ω n) = siteDraw τ ω := by
  ext v
  simp only [mem_iInter, mem_siteDrawBy_iff, siteDraw_eq_compl, mem_compl_iff, mem_union,
    ← iUnion_siteWinBy_eq_siteWin, ← iUnion_siteLoseBy_eq_siteLose, mem_iUnion]
  push Not
  exact forall_and

private lemma mem_siteWinBy_LoseBy_append_iff (τ : List ℕ → ℕ)
    (ω : List ℕ → PercolationLabel) (v : List ℕ) (n : ℕ) :
    (∀ u, v ++ u ∈ siteWinBy τ ω n ↔
      u ∈ siteWinBy (ProbabilityTheory.ulamHarrisShift v τ) (fun w ↦ ω (v ++ w)) n) ∧
    (∀ u, v ++ u ∈ siteLoseBy τ ω n ↔
      u ∈ siteLoseBy (ProbabilityTheory.ulamHarrisShift v τ) (fun w ↦ ω (v ++ w)) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [mem_siteWinBy_succ_iff, mem_siteWinBy_succ_iff]
      have hτ : τ (v ++ u) = ProbabilityTheory.ulamHarrisShift v τ u := rfl
      refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
      · rintro ⟨i, hl⟩
        rw [List.append_assoc, ih.2 (u ++ [i.val])] at hl
        exact ⟨i.cast hτ, hl⟩
      · rintro ⟨i, hl⟩
        rw [← ih.2 (u ++ [i.val]), ← List.append_assoc] at hl
        exact ⟨i.cast hτ.symm, hl⟩
    · rw [mem_siteLoseBy_succ_iff, mem_siteLoseBy_succ_iff]
      have hτ : τ (v ++ u) = ProbabilityTheory.ulamHarrisShift v τ u := rfl
      refine or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
      · intro hw i
        have hi := hw (i.cast hτ.symm)
        rwa [Fin.val_cast, List.append_assoc, ih.1 (u ++ [i.val])] at hi
      · intro hw i
        have hi := hw (i.cast hτ)
        rwa [Fin.val_cast, ← ih.1 (u ++ [i.val]), ← List.append_assoc] at hi

/-- Subtree shift invariance of $\widetilde{W}_n$ in the site percolation game. -/
theorem mem_siteWinBy_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (n : ℕ) :
    v ∈ siteWinBy τ ω n ↔
      [] ∈ siteWinBy (ProbabilityTheory.ulamHarrisShift v τ) (fun u ↦ ω (v ++ u)) n := by
  simpa [List.append_nil] using (mem_siteWinBy_LoseBy_append_iff τ ω v n).1 []

/-- Subtree shift invariance of $\widetilde{L}_n$ in the site percolation game. -/
theorem mem_siteLoseBy_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) (n : ℕ) :
    v ∈ siteLoseBy τ ω n ↔
      [] ∈ siteLoseBy (ProbabilityTheory.ulamHarrisShift v τ) (fun u ↦ ω (v ++ u)) n := by
  simpa [List.append_nil] using (mem_siteWinBy_LoseBy_append_iff τ ω v n).2 []

/-- Subtree shift invariance of $\widetilde{W}$ in the site percolation game. -/
theorem mem_siteWin_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ siteWin τ ω ↔
      [] ∈ siteWin (ProbabilityTheory.ulamHarrisShift v τ) (fun u ↦ ω (v ++ u)) := by
  rw [← iUnion_siteWinBy_eq_siteWin, ← iUnion_siteWinBy_eq_siteWin, mem_iUnion, mem_iUnion]
  exact exists_congr fun n ↦ mem_siteWinBy_iff_root_shift τ ω v n

/-- Subtree shift invariance of $\widetilde{L}$ in the site percolation game. -/
theorem mem_siteLose_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ siteLose τ ω ↔
      [] ∈ siteLose (ProbabilityTheory.ulamHarrisShift v τ) (fun u ↦ ω (v ++ u)) := by
  rw [← iUnion_siteLoseBy_eq_siteLose, ← iUnion_siteLoseBy_eq_siteLose, mem_iUnion, mem_iUnion]
  exact exists_congr fun n ↦ mem_siteLoseBy_iff_root_shift τ ω v n

/-- Subtree shift invariance of $\widetilde{D}$ in the site percolation game. -/
theorem mem_siteDraw_iff_root_shift (τ : List ℕ → ℕ) (ω : List ℕ → PercolationLabel)
    (v : List ℕ) :
    v ∈ siteDraw τ ω ↔
      [] ∈ siteDraw (ProbabilityTheory.ulamHarrisShift v τ) (fun u ↦ ω (v ++ u)) := by
  rw [siteDraw_eq_compl, siteDraw_eq_compl, mem_compl_iff, mem_compl_iff, mem_union, mem_union,
    mem_siteWin_iff_root_shift τ ω v, mem_siteLose_iff_root_shift τ ω v]

end Papers.arxiv_2303_11402
