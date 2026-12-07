module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v3),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.MakerBreaker
public import PaperLib.Combinatorics.SimpleGraph.MakerBreakerDomination
public import PaperLib.Combinatorics.SimpleGraph.PathCover

/-!
# Maker–Breaker Domination Game on Grid Graphs

This module formalizes Section 3 ("Grid graphs") of Pakanun Dokyeesun, *Maker-Breaker domination
game on Cartesian products of graphs* (`arXiv:2310.04103v3`), proved in Lean with standard axioms.

We establish the outcome $o(P_m \mathbin{\square} P_n) = \mathcal{D}$ for all $m, n \ge 2$, deduce
that $o(G \mathbin{\square} H) = \mathcal{D}$ whenever two finite graphs $G$ and $H$ admit
nontrivial path covers, compute the exact Maker–Breaker domination numbers on small $3 \times n$
grids ($n \in \{2, 3, 4\}$), prove the Jacobson–Kinch domination number formula
$\gamma(P_3 \mathbin{\square} P_n) = \lfloor (3n + 4) / 4 \rfloor$ for all $n \ge 1$, and prove the
general lower and upper bounds on $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n)$ for all
$n \ge 2$.

## Main declarations

- **Outcomes on grids and nontrivial path covers**:
  - `Papers.«arxiv-2310.04103».mbdOutcome_pathGraph_boxProd_of_le`
  - `Papers.«arxiv-2310.04103».mbdOutcome_pathGraph_boxProd`
  - `Papers.«arxiv-2310.04103».mbdOutcome_boxProd_of_hasNontrivialPathCover`
- **Exact MBD-numbers on $P_3 \mathbin{\square} P_2$, $P_3 \mathbin{\square} P_3$, and
  $P_3 \mathbin{\square} P_4$**:
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_two`,
    `Papers.«arxiv-2310.04103».mbdSecondNumber_pathGraph_three_boxProd_two`,
    `Papers.«arxiv-2310.04103».mbd_pathGraph_three_boxProd_two`
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_three`,
    `Papers.«arxiv-2310.04103».mbdSecondNumber_pathGraph_three_boxProd_three`,
    `Papers.«arxiv-2310.04103».mbd_pathGraph_three_boxProd_three`
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_four`,
    `Papers.«arxiv-2310.04103».mbdSecondNumber_pathGraph_three_boxProd_four`,
    `Papers.«arxiv-2310.04103».mbd_pathGraph_three_boxProd_four`
- **Domination number and general bounds on $P_3 \mathbin{\square} P_n$**:
  - `Papers.«arxiv-2310.04103».dominationNumber_pathGraph_three_boxProd`
  - `Papers.«arxiv-2310.04103».gridModThreeOffset`
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_bounds`
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_int_bounds`
  - `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_three_boxProd_five_bounds`

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:grid-MBD}`):
  - Theorem 3.1 (`\label{thm:pmpn}`): `mbdOutcome_pathGraph_boxProd_of_le`,
    `mbdOutcome_pathGraph_boxProd`.
  - Theorem 3.2 (`\label{thm:nontrivial-GH}`): `mbdOutcome_boxProd_of_hasNontrivialPathCover`.
  - Proposition 3.3 (`\label{prop:p3p3}`): `mbdNumber_pathGraph_three_boxProd_three`,
    `mbdSecondNumber_pathGraph_three_boxProd_three`, `mbd_pathGraph_three_boxProd_three`.
  - Proposition 3.4: `mbdNumber_pathGraph_three_boxProd_four`,
    `mbdSecondNumber_pathGraph_three_boxProd_four`, `mbd_pathGraph_three_boxProd_four`.
  - Equation (3) (`\label{gam_grid}`): `dominationNumber_pathGraph_three_boxProd`.
  - Theorem 3.5 (`\label{thm:boundP_3P_n}`): `mbd_pathGraph_three_boxProd_two`,
    `gridModThreeOffset`, `mbdNumber_pathGraph_three_boxProd_bounds`,
    `mbdNumber_pathGraph_three_boxProd_int_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

open SimpleGraph

/-! ### 1. Deterministic Bitmask Policy Verifier and Grid Flattening -/

private def allFin : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | i + 1, p => p i && allFin i p

private def anyFin : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | i + 1, p => p i || anyFin i p

private lemma allFin_eq_true {n : ℕ} {p : ℕ → Bool} :
    allFin n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allFin]
  | succ k ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hlt⟩ i hi ↦ ?_, fun h ↦ ⟨h k (Nat.lt_succ_self k),
      fun i hi ↦ h i (Nat.lt_succ_of_lt hi)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact hlt i h
    · exact hk

private lemma anyFin_eq_true {n : ℕ} {p : ℕ → Bool} :
    anyFin n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyFin]
  | succ k ih =>
    simp only [anyFin, Bool.or_eq_true, ih]
    refine ⟨?_, ?_⟩
    · rintro (hk | ⟨i, hi, hp⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · rintro ⟨i, hi, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inr ⟨i, hlt, hp⟩
      · exact Or.inl hp

private def buildMask (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w + 1 => buildMask p w ||| (if p w then 1 <<< w else 0)

private lemma testBit_buildMask (p : ℕ → Bool) (n u : ℕ) :
    (buildMask p n).testBit u = (decide (u < n) && p u) := by
  induction n with
  | zero => simp [buildMask]
  | succ w ih =>
    rw [buildMask, Nat.testBit_or, ih]
    cases hpw : p w
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases huw : u = w
      · subst huw; simp [hpw]
      · have heq : (u < w) ↔ (u < w + 1) := by omega
        simp [heq]
    · simp only [↓reduceIte, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases lt_trichotomy u w with hlt | rfl | hgt
      · have hne : w ≠ u := by omega
        have hlt' : u < w + 1 := by omega
        simp [hlt, hlt', hne]
      · simp [hpw]
      · have h1 : ¬ u < w := by omega
        have h2 : ¬ u < w + 1 := by omega
        have h3 : w ≠ u := by omega
        simp [h1, h2, h3]

private def fullMask (N : ℕ) : ℕ := buildMask (fun _ ↦ true) N

private def nbrMask (N : ℕ) (adj : ℕ → ℕ → Bool) (v : ℕ) : ℕ :=
  buildMask (fun w ↦ decide (w = v) || adj v w) N

private def maskSet (N mask : ℕ) : Set (Fin N) :=
  {v : Fin N | mask.testBit v.val = true}

private lemma maskSet_zero (N : ℕ) : maskSet N 0 = ∅ := by ext v; simp [maskSet]

private lemma maskSet_ins {N : ℕ} (mask : ℕ) (d : Fin N) :
    maskSet N (mask ||| (1 <<< d.val)) = insert d (maskSet N mask) := by
  ext v
  simp only [maskSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.testBit_or,
    Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
  exact ⟨fun h ↦ h.elim Or.inr fun hd ↦ Or.inl hd.symm,
    fun h ↦ h.elim (fun hd ↦ Or.inr hd.symm) Or.inl⟩

private def stallerMaskBool (N : ℕ) (nbr : ℕ → ℕ) (Y : ℕ) : Bool :=
  anyFin N fun v ↦ (Y &&& nbr v) == nbr v

private lemma stallerMaskBool_iff {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val) (Y : ℕ) :
    stallerMaskBool N nbr Y = true ↔ G.IsStallerWinningSet (maskSet N Y) := by
  simp only [stallerMaskBool, anyFin_eq_true, beq_iff_eq, G.isStallerWinningSet_iff]
  constructor
  · rintro ⟨v, hv, heq⟩
    refine ⟨⟨v, hv⟩, fun w hw ↦ ?_⟩
    have hbit : (nbr v).testBit w.val = true := by
      rw [hnbr ⟨v, hv⟩, nbrMask, testBit_buildMask]
      simp only [w.isLt, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact (G.mem_closedNeighborSet ⟨v, hv⟩ w).mp hw |>.imp (congrArg Fin.val) (hadj _ _).mpr
    have hand := congrArg (fun m ↦ m.testBit w.val) heq
    rw [Nat.testBit_and, hbit, Bool.and_true] at hand
    exact hand
  · rintro ⟨v, hsub⟩
    refine ⟨v.val, v.isLt, Nat.eq_of_testBit_eq fun u ↦ ?_⟩
    rw [Nat.testBit_and]
    by_cases hu : u < N
    · cases hnb : (nbr v.val).testBit u
      · simp
      · rw [Bool.and_true]
        have hmem : (⟨u, hu⟩ : Fin N) ∈ G.closedNeighborSet v := by
          rw [hnbr v, nbrMask, testBit_buildMask] at hnb
          simp only [hu, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hnb
          exact hnb.imp Fin.ext (hadj v ⟨u, hu⟩).mp
        exact hsub hmem
    · have hnb : (nbr v.val).testBit u = false := by
        rw [hnbr v, nbrMask, testBit_buildMask]; simp [hu]
      simp [hnb]

private structure DomMaskInv {N : ℕ} (G : SimpleGraph (Fin N)) (X Xdom : ℕ) : Prop where
  hi : ∀ u, N ≤ u → Xdom.testBit u = false
  lo : ∀ u : Fin N, Xdom.testBit u.val = true ↔ u ∈ G.setClosedNeighborSet (maskSet N X)

private lemma domMaskInv_zero {N : ℕ} (G : SimpleGraph (Fin N)) : DomMaskInv G 0 0 where
  hi _ _ := Nat.zero_testBit _
  lo _ := by simp [maskSet_zero]

private lemma domMaskInv_step {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val)
    {X Xdom : ℕ} (hinv : DomMaskInv G X Xdom) (d : Fin N) :
    DomMaskInv G (X ||| (1 <<< d.val)) (Xdom ||| nbr d.val) where
  hi u hu := by
    rw [Nat.testBit_or, hinv.hi u hu, hnbr d, nbrMask, testBit_buildMask]
    have hlt : ¬ u < N := by omega
    simp [hlt]
  lo u := by
    rw [Nat.testBit_or, Bool.or_eq_true, hinv.lo u, hnbr d, nbrMask, testBit_buildMask,
      maskSet_ins, G.mem_setClosedNeighborSet, G.mem_setClosedNeighborSet]
    simp only [u.isLt, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
      Set.mem_insert_iff, hadj d u]
    constructor
    · rintro ((huX | ⟨v, hvX, hvu⟩) | (hud | hdu))
      · exact Or.inl (Or.inr huX)
      · exact Or.inr ⟨v, Or.inr hvX, hvu⟩
      · exact Or.inl (Or.inl (Fin.ext hud))
      · exact Or.inr ⟨d, Or.inl rfl, hdu⟩
    · rintro ((rfl | huX) | ⟨v, rfl | hvX, hvu⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl huX)
      · exact Or.inr (Or.inr hvu)
      · exact Or.inl (Or.inr ⟨v, hvX, hvu⟩)

private lemma domMaskInv_iff_isDominatingSet {N : ℕ} {G : SimpleGraph (Fin N)} {X Xdom : ℕ}
    (hinv : DomMaskInv G X Xdom) :
    (Xdom == fullMask N) = true ↔ G.IsDominatingSet (maskSet N X) := by
  rw [beq_iff_eq, G.isDominatingSet_iff_setClosedNeighborSet_eq_univ, Set.eq_univ_iff_forall]
  constructor
  · intro heq u
    have hbit := congrArg (fun m ↦ m.testBit u.val) heq
    rw [fullMask, testBit_buildMask] at hbit
    simp only [u.isLt, decide_true, Bool.and_self] at hbit
    exact (hinv.lo u).mp hbit
  · intro hall
    refine Nat.eq_of_testBit_eq fun u ↦ ?_
    rw [fullMask, testBit_buildMask]
    by_cases hu : u < N
    · simp [hu, (hinv.lo ⟨u, hu⟩).mpr (hall ⟨u, hu⟩)]
    · have hge : N ≤ u := by omega
      simp [hu, hinv.hi u hge]

private def domWinsDStep (N full : ℕ) (nbr : ℕ → ℕ)
    (rec : ℕ → ℕ → ℕ → Bool) (X Xdom Y d : ℕ) : Bool :=
  decide (d < N) && !X.testBit d && !Y.testBit d &&
    ((Xdom ||| nbr d) == full ||
      (anyFin N (fun s ↦ !(X ||| (1 <<< d)).testBit s && !Y.testBit s) &&
        allFin N fun s ↦
          ((X ||| (1 <<< d)).testBit s || Y.testBit s) ||
            rec (X ||| (1 <<< d)) (Xdom ||| nbr d) (Y ||| (1 <<< s))))

private def domWinsD (N full : ℕ) (nbr : ℕ → ℕ) (pol : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, Xdom, _ => Xdom == full
  | 1, X, Xdom, Y =>
    (Xdom == full) ||
      (!stallerMaskBool N nbr Y &&
        anyFin N fun d ↦ !X.testBit d && !Y.testBit d && ((Xdom ||| nbr d) == full))
  | k + 2, X, Xdom, Y =>
    (Xdom == full) ||
      (!stallerMaskBool N nbr Y &&
        domWinsDStep N full nbr (domWinsD N full nbr pol (k + 1)) X Xdom Y (pol X Y))

private def domWinsS (N full : ℕ) (nbr : ℕ → ℕ) (pol : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : Bool :=
  (0 == full) ||
    (!stallerMaskBool N nbr 0 &&
      anyFin N (fun _ ↦ true) &&
      allFin N fun s₁ ↦ domWinsD N full nbr (pol s₁) k 0 0 (1 <<< s₁))

private lemma domWinsD_sound {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val) (pol : ℕ → ℕ → ℕ) :
    ∀ k X Xdom Y, DomMaskInv G X Xdom →
      domWinsD N (fullMask N) nbr pol k X Xdom Y = true →
      G.DominatorWinsIn k (maskSet N X) (maskSet N Y)
  | 0, X, Xdom, _, hinv, h => (domMaskInv_iff_isDominatingSet hinv).mp h
  | 1, X, Xdom, Y, hinv, h => by
    simp only [domWinsD, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with hdom | ⟨hY, hany⟩
    · exact Or.inl ((domMaskInv_iff_isDominatingSet hinv).mp hdom)
    · have hnY : ¬ G.IsStallerWinningSet (maskSet N Y) :=
        mt (stallerMaskBool_iff hadj hnbr Y).mpr (by simp [hY])
      obtain ⟨d₀, hd₀, hdprop⟩ := anyFin_eq_true.mp hany
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdprop
      let d : Fin N := ⟨d₀, hd₀⟩
      have hd_un : d ∉ maskSet N X ∪ maskSet N Y := by
        rintro (hx | hy) <;> [exact absurd hx (by simp [maskSet, d, hdprop.1.1]);
          exact absurd hy (by simp [maskSet, d, hdprop.1.2])]
      refine Or.inr ⟨hnY, d, hd_un, Or.inl ?_⟩
      rw [← maskSet_ins]
      exact (domMaskInv_iff_isDominatingSet (domMaskInv_step hadj hnbr hinv d)).mp hdprop.2
  | k + 2, X, Xdom, Y, hinv, h => by
    simp only [domWinsD, domWinsDStep, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with hdom | ⟨hY, ⟨⟨hd₀, hdX⟩, hdY⟩, hnext⟩
    · exact Or.inl ((domMaskInv_iff_isDominatingSet hinv).mp hdom)
    · have hnY : ¬ G.IsStallerWinningSet (maskSet N Y) :=
        mt (stallerMaskBool_iff hadj hnbr Y).mpr (by simp [hY])
      let d : Fin N := ⟨pol X Y, hd₀⟩
      have hd_un : d ∉ maskSet N X ∪ maskSet N Y := by
        rintro (hx | hy) <;> [exact absurd hx (by simp [maskSet, d, hdX]);
          exact absurd hy (by simp [maskSet, d, hdY])]
      have hinv' := domMaskInv_step hadj hnbr hinv d
      refine Or.inr ⟨hnY, d, hd_un, ?_⟩
      rw [← maskSet_ins]
      rcases hnext with hdom' | ⟨hany, hall⟩
      · exact Or.inl ((domMaskInv_iff_isDominatingSet hinv').mp hdom')
      · obtain ⟨s₀, hs₀, hsprop⟩ := anyFin_eq_true.mp hany
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsprop
        let s_wit : Fin N := ⟨s₀, hs₀⟩
        have hs_un : s_wit ∉ maskSet N (X ||| (1 <<< d.val)) ∪ maskSet N Y := by
          rintro (hx | hy)
          · change (X ||| (1 <<< pol X Y)).testBit s₀ = true at hx
            exact absurd hx (by simp [hsprop.1])
          · exact absurd hy (by simp [maskSet, s_wit, hsprop.2])
        refine Or.inr ⟨hnY, ⟨s_wit, hs_un⟩, fun s hs ↦ ?_⟩
        have hall_s := allFin_eq_true.mp hall s.val s.isLt
        simp only [Bool.or_eq_true] at hall_s
        rcases hall_s with (hsX | hsY) | hwin
        · exact absurd (Or.inl hsX) hs
        · exact absurd (Or.inr hsY) hs
        · rw [← maskSet_ins Y s]
          exact domWinsD_sound hadj hnbr pol (k + 1) _ _ _ hinv' hwin

private lemma domWinsS_sound {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val)
    (pol : ℕ → ℕ → ℕ → ℕ) {k : ℕ} (h : domWinsS N (fullMask N) nbr pol k = true) :
    G.StallerTurnDomWinsIn k ∅ ∅ := by
  have hinv0 := domMaskInv_zero G
  rw [← maskSet_zero N]
  simp only [domWinsS, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with hdom | ⟨⟨hY, hany⟩, hall⟩
  · exact Or.inl ((domMaskInv_iff_isDominatingSet hinv0).mp hdom)
  · have hnY : ¬ G.IsStallerWinningSet (maskSet N 0) :=
      mt (stallerMaskBool_iff hadj hnbr 0).mpr (by simp [hY])
    obtain ⟨s₀, hs₀, _⟩ := anyFin_eq_true.mp hany
    refine Or.inr ⟨hnY, ⟨⟨s₀, hs₀⟩, by simp [maskSet_zero]⟩, fun s _ ↦ ?_⟩
    have hwin := allFin_eq_true.mp hall s.val s.isLt
    have hins : insert s (maskSet N 0) = maskSet N (0 ||| (1 <<< s.val)) := (maskSet_ins 0 s).symm
    rw [hins, Nat.zero_or]
    exact domWinsD_sound hadj hnbr (pol s.val) k 0 0 (1 <<< s.val) hinv0 hwin

private def findUnplayedStallerWin (N : ℕ) (nbr : ℕ → ℕ) (XY Y : ℕ) : ℕ → Option ℕ
  | 0 => none
  | v + 1 =>
    if !XY.testBit v && stallerMaskBool N nbr (Y ||| (1 <<< v)) then some v
    else findUnplayedStallerWin N nbr XY Y v

private def findUnplayedDom (full : ℕ) (nbr : ℕ → ℕ) (XY Xdom' : ℕ) : ℕ → Option ℕ
  | 0 => none
  | v + 1 =>
    if !XY.testBit v && ((Xdom' ||| nbr v) == full) then some v
    else findUnplayedDom full nbr XY Xdom' v

private def firstUnplayed (XY : ℕ) : ℕ → ℕ
  | 0 => 0
  | v + 1 => if !XY.testBit v then v else firstUnplayed XY v

private def endgameStaller (N full : ℕ) (nbr : ℕ → ℕ) (X' Xdom' Y : ℕ) : ℕ :=
  let XY := X' ||| Y
  match findUnplayedStallerWin N nbr XY Y N with
  | some s => s
  | none =>
    match findUnplayedDom full nbr XY Xdom' N with
    | some s => s
    | none => firstUnplayed XY N

private def stallerStep (N full : ℕ) (rec : ℕ → ℕ → ℕ → Bool) (X' Xdom' Y s : ℕ) : Bool :=
  !(Xdom' == full) && decide (s < N) && !X'.testBit s && !Y.testBit s &&
    rec X' Xdom' (Y ||| (1 <<< s))

private def stallerBlocksD (N full : ℕ) (nbr : ℕ → ℕ) (pol : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, Xdom, _ => !(Xdom == full)
  | 1, X, Xdom, Y =>
    stallerMaskBool N nbr Y ||
      (!(Xdom == full) &&
        allFin N fun d ↦ (X.testBit d || Y.testBit d) || !((Xdom ||| nbr d) == full))
  | 2, X, Xdom, Y =>
    stallerMaskBool N nbr Y ||
      (!(Xdom == full) &&
        allFin N fun d ↦
          (X.testBit d || Y.testBit d) ||
            stallerStep N full (stallerBlocksD N full nbr pol 1)
              (X ||| (1 <<< d)) (Xdom ||| nbr d) Y
              (endgameStaller N full nbr (X ||| (1 <<< d)) (Xdom ||| nbr d) Y))
  | k + 3, X, Xdom, Y =>
    stallerMaskBool N nbr Y ||
      (!(Xdom == full) &&
        allFin N fun d ↦
          (X.testBit d || Y.testBit d) ||
            stallerStep N full (stallerBlocksD N full nbr pol (k + 2))
              (X ||| (1 <<< d)) (Xdom ||| nbr d) Y
              (pol (X ||| (1 <<< d)) Y))

private lemma stallerStep_sound {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val)
    {rec : ℕ → ℕ → ℕ → Bool} {m : ℕ}
    (ih : ∀ X' Xdom' Y', DomMaskInv G X' Xdom' → Disjoint (maskSet N X') (maskSet N Y') →
      rec X' Xdom' Y' = true → ¬ G.DominatorWinsIn m (maskSet N X') (maskSet N Y'))
    {X Xdom Y : ℕ} (hinv : DomMaskInv G X Xdom) (hXY : Disjoint (maskSet N X) (maskSet N Y))
    (d : Fin N) (hd : d ∉ maskSet N X ∪ maskSet N Y) (s₀ : ℕ)
    (hstep : stallerStep N (fullMask N) rec
      (X ||| (1 <<< d.val)) (Xdom ||| nbr d.val) Y s₀ = true) :
    ¬ G.StallerTurnDomWinsIn m (insert d (maskSet N X)) (maskSet N Y) := by
  simp only [stallerStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hstep
  obtain ⟨⟨⟨⟨hndom', hs₀⟩, hsX'⟩, hsY⟩, hblk⟩ := hstep
  have hinv' := domMaskInv_step hadj hnbr hinv d
  have hnX' : ¬ G.IsDominatingSet (insert d (maskSet N X)) := by
    rw [← maskSet_ins]
    exact mt (domMaskInv_iff_isDominatingSet hinv').mpr (by simp [hndom'])
  let s : Fin N := ⟨s₀, hs₀⟩
  have hs_un : s ∉ insert d (maskSet N X) ∪ maskSet N Y := by
    rw [← maskSet_ins]
    rintro (hx | hy)
    · change (X ||| (1 <<< d.val)).testBit s₀ = true at hx
      exact absurd hx (by simp [hsX'])
    · exact absurd hy (by simp [maskSet, s, hsY])
  rintro (hdom' | ⟨_, _, hall_dom⟩)
  · exact hnX' hdom'
  · have hXY_d : Disjoint (maskSet N (X ||| (1 <<< d.val))) (maskSet N Y) := by
      rw [maskSet_ins]
      exact Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd (Or.inr hm), hXY⟩
    have hXY_ds : Disjoint (maskSet N (X ||| (1 <<< d.val)))
        (maskSet N (Y ||| (1 <<< s.val))) := by
      rw [maskSet_ins Y s]
      exact Set.disjoint_insert_right.mpr
        ⟨fun hm ↦ hs_un (Or.inl ((maskSet_ins X d) ▸ hm)), hXY_d⟩
    have hnwin := ih _ _ _ hinv' hXY_ds hblk
    rw [maskSet_ins X d, maskSet_ins Y s] at hnwin
    exact hnwin (hall_dom s hs_un)

private lemma stallerBlocksD_succ_aux {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val)
    {rec : ℕ → ℕ → ℕ → Bool} {m : ℕ}
    (ih : ∀ X' Xdom' Y', DomMaskInv G X' Xdom' → Disjoint (maskSet N X') (maskSet N Y') →
      rec X' Xdom' Y' = true → ¬ G.DominatorWinsIn m (maskSet N X') (maskSet N Y'))
    {X Xdom Y : ℕ} (hinv : DomMaskInv G X Xdom) (hXY : Disjoint (maskSet N X) (maskSet N Y))
    (chooseS : ℕ → ℕ)
    (h : (stallerMaskBool N nbr Y ||
      (!(Xdom == fullMask N) &&
        allFin N fun d ↦
          (X.testBit d || Y.testBit d) ||
            stallerStep N (fullMask N) rec
              (X ||| (1 <<< d)) (Xdom ||| nbr d) Y (chooseS d))) = true) :
    ¬ G.DominatorWinsIn (m + 1) (maskSet N X) (maskSet N Y) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with hY | ⟨hX, hall⟩
  · have hwinY := (stallerMaskBool_iff hadj hnbr Y).mp hY
    rintro (hdom | ⟨hnY, _⟩)
    · exact hwinY.not_isDominatingSet_of_disjoint hXY hdom
    · exact hnY hwinY
  · have hnX : ¬ G.IsDominatingSet (maskSet N X) :=
      mt (domMaskInv_iff_isDominatingSet hinv).mpr (by simp [hX])
    rintro (hdom | ⟨_, d, hd, hst⟩)
    · exact hnX hdom
    · have hall_d := allFin_eq_true.mp hall d.val d.isLt
      simp only [Bool.or_eq_true] at hall_d
      rcases hall_d with (hdX | hdY) | hstep
      · exact hd (Or.inl hdX)
      · exact hd (Or.inr hdY)
      · exact stallerStep_sound hadj hnbr ih hinv hXY d hd _ hstep hst

private lemma stallerBlocksD_sound {N : ℕ} {G : SimpleGraph (Fin N)} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v : Fin N, adj u.val v.val = true ↔ G.Adj u v)
    {nbr : ℕ → ℕ} (hnbr : ∀ v : Fin N, nbr v.val = nbrMask N adj v.val) (pol : ℕ → ℕ → ℕ) :
    ∀ k X Xdom Y, DomMaskInv G X Xdom → Disjoint (maskSet N X) (maskSet N Y) →
      stallerBlocksD N (fullMask N) nbr pol k X Xdom Y = true →
      ¬ G.DominatorWinsIn k (maskSet N X) (maskSet N Y)
  | 0, X, Xdom, _, hinv, _, h => by
    simp only [stallerBlocksD, Bool.not_eq_true'] at h
    exact mt (domMaskInv_iff_isDominatingSet hinv).mpr (by simp [h])
  | 1, X, Xdom, Y, hinv, hXY, h => by
    simp only [stallerBlocksD, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with hY | ⟨hX, hall⟩
    · have hwinY := (stallerMaskBool_iff hadj hnbr Y).mp hY
      rintro (hdom | ⟨hnY, _⟩)
      · exact hwinY.not_isDominatingSet_of_disjoint hXY hdom
      · exact hnY hwinY
    · have hnX : ¬ G.IsDominatingSet (maskSet N X) :=
        mt (domMaskInv_iff_isDominatingSet hinv).mpr (by simp [hX])
      rintro (hdom | ⟨_, d, hd, hst⟩)
      · exact hnX hdom
      · have hdom' : G.IsDominatingSet (maskSet N (X ||| (1 <<< d.val))) := by
          rw [maskSet_ins]
          exact (G.stallerTurnDomWinsIn_zero (insert d (maskSet N X)) (maskSet N Y)).mp hst
        have hall_d := allFin_eq_true.mp hall d.val d.isLt
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hall_d
        rcases hall_d with (hdX | hdY) | hndom'
        · exact hd (Or.inl hdX)
        · exact hd (Or.inr hdY)
        · exact absurd ((domMaskInv_iff_isDominatingSet (domMaskInv_step hadj hnbr hinv d)).mpr
            hdom') (by simp [hndom'])
  | 2, _, _, _, hinv, hXY, h =>
    stallerBlocksD_succ_aux hadj hnbr (stallerBlocksD_sound hadj hnbr pol 1) hinv hXY _ h
  | k + 3, _, _, _, hinv, hXY, h =>
    stallerBlocksD_succ_aux hadj hnbr (stallerBlocksD_sound hadj hnbr pol (k + 2)) hinv hXY _ h

private def gridFlatAdj (n u v : ℕ) : Bool :=
  let iu := u / n; let ju := u % n; let iv := v / n; let jv := v % n
  ((iu + 1 == iv || iv + 1 == iu) && ju == jv) ||
    ((ju + 1 == jv || jv + 1 == ju) && iu == iv)

private def gridFlatEquiv (m n : ℕ) (hn : 0 < n) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    calc p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt⟩
  invFun k := (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    ext
    · dsimp; rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    · dsimp; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv k := by ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod]

private def gridFlatGraph (m n : ℕ) (hn : 0 < n) : SimpleGraph (Fin (m * n)) :=
  SimpleGraph.comap (gridFlatEquiv m n hn).symm (pathGraph m □ pathGraph n)

private def gridFlatIso (m n : ℕ) (hn : 0 < n) :
    pathGraph m □ pathGraph n ≃g gridFlatGraph m n hn where
  toEquiv := gridFlatEquiv m n hn
  map_rel_iff' {x y} := by
    change (pathGraph m □ pathGraph n).Adj
      ((gridFlatEquiv m n hn).symm (gridFlatEquiv m n hn x))
      ((gridFlatEquiv m n hn).symm (gridFlatEquiv m n hn y)) ↔ _
    simp

private lemma gridFlatAdj_iff (m n : ℕ) (hn : 0 < n) (u v : Fin (m * n)) :
    gridFlatAdj n u.val v.val = true ↔ (gridFlatGraph m n hn).Adj u v := by
  simp only [gridFlatAdj, gridFlatGraph, comap_adj, boxProd_adj, pathGraph_adj,
    gridFlatEquiv, Equiv.coe_fn_symm_mk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Fin.ext_iff]

private def pathRevIso (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]; omega

private def boxProdCongrIso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) : G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := eG.toEquiv.prodCongr eH.toEquiv
  map_rel_iff' := by
    intro x y
    simp [boxProd_adj, eG.map_adj_iff, eH.map_adj_iff, eG.injective.eq_iff, eH.injective.eq_iff]

/-! #### Fast neighborhood tables and explicit policies for small grids -/

private def nbr32 : ℕ → ℕ
  | 0 => 7 | 1 => 11 | 2 => 29 | 3 => 46 | 4 => 52 | 5 => 56 | _ => 0

private lemma nbr32_eq : ∀ v : Fin (3 * 2), nbr32 v.val = nbrMask (3 * 2) (gridFlatAdj 2) v.val :=
  by decide

private lemma fullMask_6 : fullMask (3 * 2) = 63 := by decide

private def nbr33 : ℕ → ℕ
  | 0 => 11 | 1 => 23 | 2 => 38 | 3 => 89 | 4 => 186
  | 5 => 308 | 6 => 200 | 7 => 464 | 8 => 416 | _ => 0

private lemma nbr33_eq : ∀ v : Fin (3 * 3), nbr33 v.val = nbrMask (3 * 3) (gridFlatAdj 3) v.val :=
  by decide

private lemma fullMask_9 : fullMask (3 * 3) = 511 := by decide

private def nbr34 : ℕ → ℕ
  | 0 => 19 | 1 => 39 | 2 => 78 | 3 => 140 | 4 => 305 | 5 => 626
  | 6 => 1252 | 7 => 2248 | 8 => 784 | 9 => 1824 | 10 => 3648 | 11 => 3200 | _ => 0

private lemma nbr34_eq : ∀ v : Fin (3 * 4), nbr34 v.val = nbrMask (3 * 4) (gridFlatAdj 4) v.val :=
  by decide

private lemma fullMask_12 : fullMask (3 * 4) = 4095 := by decide

private def pairStep (a₁ b₁ a₂ b₂ a₃ b₃ XY Y : ℕ) : ℕ :=
  if Y.testBit a₁ && !XY.testBit b₁ then b₁
  else if Y.testBit b₁ && !XY.testBit a₁ then a₁
  else if Y.testBit a₂ && !XY.testBit b₂ then b₂
  else if Y.testBit b₂ && !XY.testBit a₂ then a₂
  else if Y.testBit a₃ && !XY.testBit b₃ then b₃
  else if Y.testBit b₃ && !XY.testBit a₃ then a₃
  else if !XY.testBit a₁ then a₁
  else if !XY.testBit a₂ then a₂
  else a₃

private def p33DomPol (s₁ X Y : ℕ) : ℕ :=
  let XY := X ||| Y
  match s₁ with
  | 0 => if X == 0 then 1 else pairStep 3 6 7 8 5 2 XY Y
  | 2 => if X == 0 then 1 else pairStep 5 8 7 6 3 0 XY Y
  | 6 => if X == 0 then 7 else pairStep 0 3 1 2 5 8 XY Y
  | 8 => if X == 0 then 7 else pairStep 2 5 1 0 3 6 XY Y
  | 4 => if X == 0 then 1 else pairStep 0 3 6 7 8 5 XY Y
  | 1 =>
    if X == 0 then 3 else if X == 8 then (if (Y &&& 113) != 0 then 2 else 5)
    else if X == 12 then (if !Y.testBit 7 then 7 else 8) else if !Y.testBit 4 then 4 else 0
  | 7 =>
    if X == 0 then 3 else if X == 8 then (if (Y &&& 113) != 0 then 8 else 5)
    else if X == 264 then (if !Y.testBit 1 then 1 else 2) else if !Y.testBit 4 then 4 else 6
  | 3 =>
    if X == 0 then 1 else if X == 2 then (if (Y &&& 149) != 0 then 6 else 7)
    else if X == 66 then (if !Y.testBit 5 then 5 else 8) else if !Y.testBit 4 then 4 else 0
  | _ =>
    if X == 0 then 1 else if X == 2 then (if (Y &&& 149) != 0 then 8 else 7)
    else if X == 258 then (if !Y.testBit 3 then 3 else 6) else if !Y.testBit 4 then 4 else 2

private lemma stallerTurnDomWinsIn_p3p3 :
    (pathGraph 3 □ pathGraph 3).StallerTurnDomWinsIn 4 ∅ ∅ := by
  have hdec : domWinsS (3 * 3) 511 nbr33 p33DomPol 4 = true := by decide
  rw [← fullMask_9] at hdec
  have hflat : (gridFlatGraph 3 3 (by positivity)).StallerTurnDomWinsIn 4 ∅ ∅ :=
    domWinsS_sound (gridFlatAdj_iff 3 3 (by positivity)) nbr33_eq p33DomPol hdec
  simpa using ((gridFlatIso 3 3 (by positivity)).stallerTurnDomWinsIn_image_iff 4 ∅ ∅).mp
    (by simpa using hflat)

private lemma not_dominatorWinsIn_two_p3p2 :
    ¬ (pathGraph 3 □ pathGraph 2).DominatorWinsIn 2 ∅ ∅ := by
  have hdec : stallerBlocksD (3 * 2) 63 nbr32 (fun _ _ ↦ 0) 2 0 0 0 = true := by decide
  rw [← fullMask_6] at hdec
  have hflat : ¬ (gridFlatGraph 3 2 (by positivity)).DominatorWinsIn 2 ∅ ∅ := by
    rw [← maskSet_zero (3 * 2)]
    exact stallerBlocksD_sound (gridFlatAdj_iff 3 2 (by positivity)) nbr32_eq (fun _ _ ↦ 0)
      2 0 0 0 (domMaskInv_zero _) (by simp [maskSet_zero]) hdec
  exact fun h ↦ hflat
    (by simpa using ((gridFlatIso 3 2 (by positivity)).dominatorWinsIn_image_iff 2 ∅ ∅).mpr h)

private def p33StallerPol (X _ : ℕ) : ℕ :=
  if X.testBit 0 || X.testBit 2 then 7 else if X.testBit 6 || X.testBit 8 then 1
  else if X.testBit 1 then 6 else if X.testBit 7 then 0
  else if X.testBit 3 then 2 else if X.testBit 5 then 0 else 1

private lemma not_dominatorWinsIn_three_p3p3 :
    ¬ (pathGraph 3 □ pathGraph 3).DominatorWinsIn 3 ∅ ∅ := by
  have hdec : stallerBlocksD (3 * 3) 511 nbr33 p33StallerPol 3 0 0 0 = true := by decide
  rw [← fullMask_9] at hdec
  have hflat : ¬ (gridFlatGraph 3 3 (by positivity)).DominatorWinsIn 3 ∅ ∅ := by
    rw [← maskSet_zero (3 * 3)]
    exact stallerBlocksD_sound (gridFlatAdj_iff 3 3 (by positivity)) nbr33_eq p33StallerPol
      3 0 0 0 (domMaskInv_zero _) (by simp [maskSet_zero]) hdec
  exact fun h ↦ hflat
    (by simpa using ((gridFlatIso 3 3 (by positivity)).dominatorWinsIn_image_iff 3 ∅ ∅).mpr h)

private def p34DPolAfter (d₁ : ℕ) (X _ : ℕ) : ℕ :=
  match d₁ with
  | 0 => if !X.testBit 3 then 3 else 11
  | 1 => if !X.testBit 7 then 7 else 9
  | 4 => if !X.testBit 10 then 10 else 3
  | _ => if !X.testBit 3 then 3 else 11

private lemma insert_empty_singleton {α : Type*} (a : α) : insert a (∅ : Set α) = {a} := by
  ext; simp

private def p34DFirstReply (d₀ : ℕ) : ℕ :=
  match d₀ with | 0 => 9 | 1 => 8 | 4 => 2 | _ => 4

private lemma not_stallerTurnDomWinsIn_p3p4_canonical (d : Fin 3 × Fin 4)
    (hi : d.1.val ≤ 1) (hj : d.2.val ≤ 1) :
    ¬ (pathGraph 3 □ pathGraph 4).StallerTurnDomWinsIn 3 {d} ∅ := by
  have hdec : allFin (3 * 4) (fun d₀ ↦
      !(d₀ == 0 || d₀ == 1 || d₀ == 4 || d₀ == 5) ||
        stallerStep (3 * 4) 4095 (stallerBlocksD (3 * 4) 4095 nbr34 (p34DPolAfter d₀) 3)
          (1 <<< d₀) (nbr34 d₀) 0 (p34DFirstReply d₀)) = true := by decide
  let e := gridFlatIso 3 4 (by positivity)
  let d₀ := e d
  have hmem : (d₀.val == 0 || d₀.val == 1 || d₀.val == 4 || d₀.val == 5) = true := by
    rcases d with ⟨⟨i, _⟩, ⟨j, _⟩⟩
    change ((i * 4 + j == 0 || i * 4 + j == 1 || i * 4 + j == 4 || i * 4 + j == 5) = true)
    dsimp at hi hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  have hall_d := allFin_eq_true.mp hdec d₀.val d₀.isLt
  rw [hmem, Bool.not_true, Bool.false_or, ← fullMask_12] at hall_d
  have hst0 : stallerStep (3 * 4) (fullMask (3 * 4))
      (stallerBlocksD (3 * 4) (fullMask (3 * 4)) nbr34 (p34DPolAfter d₀.val) 3)
      (0 ||| (1 <<< d₀.val)) (0 ||| nbr34 d₀.val) 0 (p34DFirstReply d₀.val) = true := by
    simpa only [Nat.zero_or] using hall_d
  have hsnd := stallerStep_sound (gridFlatAdj_iff 3 4 (by positivity)) nbr34_eq
    (stallerBlocksD_sound (gridFlatAdj_iff 3 4 (by positivity)) nbr34_eq (p34DPolAfter d₀.val) 3)
    (X := 0) (Xdom := 0) (Y := 0)
    (domMaskInv_zero _) (by simp [maskSet_zero]) d₀ (by simp [maskSet_zero]) _ hst0
  rw [maskSet_zero, insert_empty_singleton] at hsnd
  intro hwin
  have himg := (e.stallerTurnDomWinsIn_image_iff 3 {d} ∅).mpr hwin
  rw [Set.image_singleton, Set.image_empty] at himg
  exact hsnd himg

private lemma not_dominatorWinsIn_four_p3p4 :
    ¬ (pathGraph 3 □ pathGraph 4).DominatorWinsIn 4 ∅ ∅ := by
  rintro (hdom0 | ⟨_, d, _, hst⟩)
  · exact absurd hdom0 (by simp)
  · let eG : pathGraph 3 ≃g pathGraph 3 := if d.1.val ≤ 1 then Iso.refl else pathRevIso 3
    let eH : pathGraph 4 ≃g pathGraph 4 := if d.2.val ≤ 1 then Iso.refl else pathRevIso 4
    let aut := boxProdCongrIso eG eH
    change (pathGraph 3 □ pathGraph 4).StallerTurnDomWinsIn 3 (insert d ∅) ∅ at hst
    rw [insert_empty_singleton] at hst
    have himg := (aut.stallerTurnDomWinsIn_image_iff 3 {d} ∅).mpr hst
    rw [Set.image_singleton, Set.image_empty] at himg
    have hi : (aut d).1.val ≤ 1 := by
      change (eG d.1).val ≤ 1; dsimp only [eG]; split_ifs with h
      · exact h
      · simp only [pathRevIso, RelIso.coe_fn_mk, Fin.revPerm_apply, Fin.val_rev]
        have := d.1.isLt; omega
    have hj : (aut d).2.val ≤ 1 := by
      change (eH d.2).val ≤ 1; dsimp only [eH]; split_ifs with h
      · exact h
      · simp only [pathRevIso, RelIso.coe_fn_mk, Fin.revPerm_apply, Fin.val_rev]
        have := d.2.isLt; omega
    exact not_stallerTurnDomWinsIn_p3p4_canonical (aut d) hi hj himg

private def p34SPol (X Y : ℕ) : ℕ :=
  if Y == 16 then
    if (X &&& 3276) != 0 then 8 else if X.testBit 5 || X.testBit 8 then 1 else 7
  else if Y == 272 then if !X.testBit 9 then 9 else 0
  else if Y == 273 then if !X.testBit 1 then 1 else 5
  else if Y == 18 then if !X.testBit 0 then 0 else if X.testBit 5 then 9 else 6
  else if Y == 530 then if !X.testBit 8 then 8 else 11
  else if Y == 82 then
    if X.testBit 9 then 7 else if X.testBit 10 || X.testBit 5 then 3
    else if X.testBit 11 then 2 else if X.testBit 7 then 9
    else if X.testBit 2 then 11 else 10
  else if Y == 144 then if X.testBit 10 || X.testBit 11 || X.testBit 3 then 0 else 11
  else if Y == 2192 then if !X.testBit 10 then 10 else if X.testBit 2 then 0 else 3
  else if Y == 145 then
    if !X.testBit 1 then 1 else if X.testBit 10 then 3 else if X.testBit 11 then 5 else 10
  else 0

private lemma not_stallerTurnDomWinsIn_five_p3p4 :
    ¬ (pathGraph 3 □ pathGraph 4).StallerTurnDomWinsIn 5 ∅ ∅ := by
  have hdec : allFin (3 * 4) (fun d ↦
      (d == 4 || d == 0 || d == 1) ||
        stallerStep (3 * 4) 4095 (stallerBlocksD (3 * 4) 4095 nbr34 p34SPol 4)
          (1 <<< d) (nbr34 d) 16 (p34SPol (1 <<< d) 16)) = true := by decide
  rintro (hdom0 | ⟨_, _, hall⟩)
  · exact absurd hdom0 (by simp)
  · let s₁ : Fin 3 × Fin 4 := (1, 0)
    rcases hall s₁ (by simp) with hdom0 | ⟨_, d, hd, hst⟩
    · exact absurd hdom0 (by simp)
    · let eG : pathGraph 3 ≃g pathGraph 3 := if d.1.val == 0 then pathRevIso 3 else Iso.refl
      let aut := boxProdCongrIso eG (Iso.refl : pathGraph 4 ≃g pathGraph 4)
      have hs₁_fix : aut s₁ = s₁ := by
        change (eG 1, (0 : Fin 4)) = (1, 0); dsimp only [eG]; split_ifs <;> rfl
      change (pathGraph 3 □ pathGraph 4).StallerTurnDomWinsIn 4 (insert d ∅) (insert s₁ ∅) at hst
      rw [insert_empty_singleton, insert_empty_singleton] at hst
      have himg := (aut.stallerTurnDomWinsIn_image_iff 4 {d} {s₁}).mpr hst
      rw [Set.image_singleton, Set.image_singleton, hs₁_fix] at himg
      let e := gridFlatIso 3 4 (by positivity)
      have he_s₁ : e s₁ = ⟨4, by omega⟩ := rfl
      have himg2 := (e.stallerTurnDomWinsIn_image_iff 4 {aut d} {s₁}).mpr himg
      rw [Set.image_singleton, Set.image_singleton, he_s₁] at himg2
      let d_fl := e (aut d)
      have hd_ne4 : d_fl.val ≠ 4 := fun heq ↦ by
        have h1 : aut d = aut s₁ := hs₁_fix.symm ▸ e.injective (Fin.ext heq)
        exact hd (Or.inr (by simp [aut.injective h1]))
      have hd_row : (aut d).1.val ≠ 0 := by
        change (eG d.1).val ≠ 0; dsimp only [eG]; split_ifs with h0
        · simp [pathRevIso, Fin.revPerm_apply, Fin.val_rev, beq_iff_eq.mp h0]
        · exact fun h ↦ absurd (beq_iff_eq.mpr h) h0
      have hd_not01 : d_fl.val ≠ 0 ∧ d_fl.val ≠ 1 := by
        rcases hpair : aut d with ⟨⟨i, _⟩, ⟨j, _⟩⟩
        have hi0 : i ≠ 0 := by rw [hpair] at hd_row; exact hd_row
        have hval : d_fl.val = i * 4 + j := by simp [d_fl, e, gridFlatIso, gridFlatEquiv, hpair]
        omega
      have hall_d := allFin_eq_true.mp hdec d_fl.val d_fl.isLt
      simp only [Bool.or_eq_true, beq_iff_eq] at hall_d
      rcases hall_d with ((h4 | h0) | h1) | hstep
      · exact hd_ne4 h4
      · exact hd_not01.1 h0
      · exact hd_not01.2 h1
      · rw [← fullMask_12] at hstep
        have hstep0 : stallerStep (3 * 4) (fullMask (3 * 4))
            (stallerBlocksD (3 * 4) (fullMask (3 * 4)) nbr34 p34SPol 4)
            (0 ||| (1 <<< d_fl.val)) (0 ||| nbr34 d_fl.val) 16
            (p34SPol (1 <<< d_fl.val) 16) = true := by simpa only [Nat.zero_or] using hstep
        have hm16 : maskSet (3 * 4) 16 = {⟨4, by omega⟩} := by
          simpa [maskSet_zero, insert_empty_singleton] using
            maskSet_ins (N := 3 * 4) 0 ⟨4, by omega⟩
        have hd_un_fl : d_fl ∉ maskSet (3 * 4) 0 ∪ maskSet (3 * 4) 16 := by
          rw [maskSet_zero, hm16]
          exact fun h ↦ h.elim id fun h4 ↦ hd_ne4 (congrArg Fin.val h4)
        have hsnd := stallerStep_sound (gridFlatAdj_iff 3 4 (by positivity)) nbr34_eq
          (stallerBlocksD_sound (gridFlatAdj_iff 3 4 (by positivity)) nbr34_eq p34SPol 4)
          (X := 0) (Xdom := 0) (Y := 16)
          (domMaskInv_zero _) (by simp [maskSet_zero]) d_fl hd_un_fl _ hstep0
        rw [maskSet_zero, hm16, insert_empty_singleton] at hsnd
        exact hsnd himg2

/-! ### 2. Outcomes on Grid Graphs and Nontrivial Path Covers -/

private lemma boxProd_mono {V W : Type*} {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : G₁ □ H₁ ≤ G₂ □ H₂ := fun _ _ hadj ↦
  hadj.imp (fun ⟨h, heq⟩ ↦ ⟨hG h, heq⟩) (fun ⟨h, heq⟩ ↦ ⟨hH h, heq⟩)

private def sigmaGraphBoxProdIso {ι κ : Type*} {V : ι → Type*} {W : κ → Type*}
    (G : ∀ i, SimpleGraph (V i)) (H : ∀ j, SimpleGraph (W j)) :
    sigmaGraph G □ sigmaGraph H ≃g sigmaGraph (fun p : ι × κ ↦ G p.1 □ H p.2) where
  toFun x := ⟨(x.1.1, x.2.1), (x.1.2, x.2.2)⟩
  invFun y := (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, u₁⟩, ⟨j₁, w₁⟩⟩ ⟨⟨i₂, u₂⟩, ⟨j₂, w₂⟩⟩
    simp only [Equiv.coe_fn_mk, sigmaGraph_adj_mk, boxProd_adj]
    constructor
    · rintro ⟨h, hadj⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      exact hadj.imp (fun ⟨hu, hw⟩ ↦ ⟨⟨rfl, hu⟩, by cases hw; rfl⟩)
        (fun ⟨hw, hu⟩ ↦ ⟨⟨rfl, hw⟩, by cases hu; rfl⟩)
    · rintro (⟨⟨rfl, hu⟩, hw⟩ | ⟨⟨rfl, hw⟩, hu⟩)
      · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hw; exact ⟨rfl, Or.inl ⟨hu, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hu; exact ⟨rfl, Or.inr ⟨hw, rfl⟩⟩

private lemma mbdOutcome_pathGraph_three_boxProd_three :
    (pathGraph 3 □ pathGraph 3).mbdOutcome = .D :=
  ((pathGraph 3 □ pathGraph 3).mbdOutcome_eq_D_iff_sGame).mpr ⟨4, stallerTurnDomWinsIn_p3p3⟩

private lemma mbdOutcome_pathGraph_two_or_three_boxProd {a b : ℕ}
    (ha : a = 2 ∨ a = 3) (hb : b = 2 ∨ b = 3) :
    (pathGraph a □ pathGraph b).mbdOutcome = .D := by
  rcases ha with rfl | rfl
  · exact mbdOutcome_boxProd_eq_D (Or.inl mbdOutcome_pathGraph_two)
  · rcases hb with rfl | rfl
    · exact mbdOutcome_boxProd_eq_D (Or.inr mbdOutcome_pathGraph_two)
    · exact mbdOutcome_pathGraph_three_boxProd_three

/-- Dominator wins both the D-game and the S-game on every nontrivial grid graph
$P_m \mathbin{\square} P_n$ with $m, n \ge 2$. -/
theorem mbdOutcome_pathGraph_boxProd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).mbdOutcome = .D := by
  obtain ⟨Gm, km, lenm, hGm, hlenm, ⟨eGm⟩⟩ :=
    (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph_two_or_three (pathGraph m)).mp
      (hasNontrivialPathCover_pathGraph_of_two_le hm)
  obtain ⟨Gn, kn, lenn, hGn, hlenn, ⟨eGn⟩⟩ :=
    (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph_two_or_three (pathGraph n)).mp
      (hasNontrivialPathCover_pathGraph_of_two_le hn)
  let eProd : Gm □ Gn ≃g
      sigmaGraph (fun p : Fin km × Fin kn ↦ pathGraph (lenm p.1) □ pathGraph (lenn p.2)) :=
    (boxProdCongrIso eGm eGn).trans (sigmaGraphBoxProdIso _ _)
  have hsub : (Gm □ Gn).mbdOutcome = .D := by
    rw [eProd.mbdOutcome_eq]
    exact mbdOutcome_sigmaGraph_eq_D fun p ↦
      mbdOutcome_pathGraph_two_or_three_boxProd (hlenm p.1) (hlenn p.2)
  exact mbdOutcome_eq_D_of_le (boxProd_mono hGm hGn) hsub

/-- Dominator wins both the D-game and the S-game on $P_m \mathbin{\square} P_n$ whenever
$2 \le m \le n$. -/
theorem mbdOutcome_pathGraph_boxProd_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (pathGraph m □ pathGraph n).mbdOutcome = .D :=
  mbdOutcome_pathGraph_boxProd hm (hm.trans hmn)

/-- If two finite graphs $G$ and $H$ both admit nontrivial path covers, then
$o(G \mathbin{\square} H) = \mathcal{D}$. -/
theorem mbdOutcome_boxProd_of_hasNontrivialPathCover {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasNontrivialPathCover) (hH : H.HasNontrivialPathCover) :
    (G □ H).mbdOutcome = .D := by
  obtain ⟨G', k₁, len₁, hG', hlen₁, ⟨eG⟩⟩ :=
    (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph G).mp hG
  obtain ⟨H', k₂, len₂, hH', hlen₂, ⟨eH⟩⟩ :=
    (hasNontrivialPathCover_iff_exists_le_iso_sigmaGraph_pathGraph H).mp hH
  let eProd : G' □ H' ≃g
      sigmaGraph (fun p : Fin k₁ × Fin k₂ ↦ pathGraph (len₁ p.1) □ pathGraph (len₂ p.2)) :=
    (boxProdCongrIso eG eH).trans (sigmaGraphBoxProdIso _ _)
  have hsub : (G' □ H').mbdOutcome = .D := by
    rw [eProd.mbdOutcome_eq]
    exact mbdOutcome_sigmaGraph_eq_D fun p ↦ mbdOutcome_pathGraph_boxProd (hlen₁ p.1) (hlen₂ p.2)
  exact mbdOutcome_eq_D_of_le (boxProd_mono hG' hH') hsub

/-! ### 3. Exact MBD-Numbers on Small Grids -/

private def gridColSplitEquiv (V : Type*) (a b : ℕ) :
    (V × Fin a) ⊕ (V × Fin b) ≃ V × Fin (a + b) where
  toFun
    | .inl (v, j) => (v, Fin.castAdd b j)
    | .inr (v, j) => (v, Fin.natAdd a j)
  invFun p :=
    if h : p.2.val < a then .inl (p.1, ⟨p.2.val, h⟩)
    else .inr (p.1, ⟨p.2.val - a, by omega⟩)
  left_inv
    | .inl (_, j) => by simp [j.isLt]
    | .inr (_, j) => by
      have h : ¬ (a + j.val < a) := by omega
      simp [h]
  right_inv := fun ⟨_, _⟩ ↦ by
    dsimp only; split_ifs with h
    · rfl
    · ext <;> [rfl; (dsimp; omega)]

/-- Column-splitting subadditivity bound for $G \mathbin{\square} P_{a + b}$. -/
lemma mbdNumber_boxProd_pathGraph_add_le {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℕ) :
    (G □ pathGraph (a + b)).mbdNumber ≤
      min ((G □ pathGraph a).mbdSecondNumber + (G □ pathGraph b).mbdNumber)
          ((G □ pathGraph a).mbdNumber + (G □ pathGraph b).mbdSecondNumber) := by
  let S := (G □ pathGraph a) ⊕g (G □ pathGraph b)
  let e := gridColSplitEquiv V a b
  let Z' : SimpleGraph (V × Fin (a + b)) := SimpleGraph.comap e.symm S
  have hiso : S ≃g Z' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by change S.Adj (e.symm (e x)) (e.symm (e y)) ↔ _; simp }
  have hle : Z' ≤ G □ pathGraph (a + b) := by
    intro x y hadj
    change S.Adj (e.symm x) (e.symm y) at hadj
    have hx := e.apply_symm_apply x; have hy := e.apply_symm_apply y
    rcases hxs : e.symm x with ⟨vx, jx⟩ | ⟨vx, jx⟩ <;>
      rcases hys : e.symm y with ⟨vy, jy⟩ | ⟨vy, jy⟩ <;>
      rw [hxs] at hx hadj <;> rw [hys] at hy hadj
    · subst hx; subst hy
      exact (sum_adj_inl.mp hadj).imp
        (fun ⟨hg, hj⟩ ↦ ⟨hg, congrArg (Fin.castAdd b) hj⟩)
        (fun ⟨hp, hv⟩ ↦ ⟨by simpa [e, gridColSplitEquiv, pathGraph_adj] using hp, hv⟩)
    · exact absurd hadj (by simp [S])
    · exact absurd hadj (by simp [S])
    · subst hx; subst hy
      exact (sum_adj_inr.mp hadj).imp
        (fun ⟨hg, hj⟩ ↦ ⟨hg, congrArg (Fin.natAdd a) hj⟩)
        (fun ⟨hp, hv⟩ ↦ ⟨by
          simp only [e, gridColSplitEquiv, Equiv.coe_fn_mk, pathGraph_adj, Fin.val_natAdd] at hp ⊢
          omega, hv⟩)
  exact (mbdNumber_anti_le hle).trans (hiso.mbdNumber_eq ▸ mbdNumber_sum_le_min _ _)

private lemma mbdNumber_pathGraph_three_boxProd_one :
    (pathGraph 3 □ pathGraph 1).mbdNumber = 1 := by
  refine le_antisymm (((pathGraph 3 □ pathGraph 1).mbdNumber_le_natCast_iff 1).mpr ?_)
    (one_le_mbdNumber _)
  rw [dominatorWinsIn_succ]
  refine Or.inr ⟨not_isStallerWinningSet_empty _, ((1 : Fin 3), (0 : Fin 1)), by simp, Or.inl ?_⟩
  intro ⟨i, j⟩ hmem
  fin_cases j; fin_cases i
  · exact ⟨(1, 0), Set.mem_insert _ _, boxProd_adj_left.mpr (by decide)⟩
  · exact absurd (Set.mem_insert _ _) hmem
  · exact ⟨(1, 0), Set.mem_insert _ _, boxProd_adj_left.mpr (by decide)⟩

private lemma natCast_succ_le_mbdNumber {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.DominatorWinsIn k ∅ ∅) : ((k + 1 : ℕ) : ℕ∞) ≤ G.mbdNumber := by
  rw [G.mbdNumber_eq_iInf]
  exact le_iInf₂ fun j hj ↦ by
    by_contra hlt
    exact h (hj.mono_steps (by have := Nat.cast_lt.mp (not_le.mp hlt); omega))

private lemma natCast_succ_le_mbdSecondNumber {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.StallerTurnDomWinsIn k ∅ ∅) : ((k + 1 : ℕ) : ℕ∞) ≤ G.mbdSecondNumber := by
  rw [G.mbdSecondNumber_eq_iInf]
  exact le_iInf₂ fun j hj ↦ by
    by_contra hlt
    exact h (hj.mono_steps (by have := Nat.cast_lt.mp (not_le.mp hlt); omega))

/-- On the $3 \times 2$ grid $P_3 \mathbin{\square} P_2$, the D-game Maker–Breaker domination
number equals $3$. -/
theorem mbdNumber_pathGraph_three_boxProd_two :
    (pathGraph 3 □ pathGraph 2).mbdNumber = 3 := by
  have hup' : (pathGraph 3 □ pathGraph 2).mbdSecondNumber ≤ 3 := by
    simpa using mbdSecondNumber_boxProd_le_right (pathGraph 3) (pathGraph 2)
  exact le_antisymm ((pathGraph 3 □ pathGraph 2).mbdNumber_le_mbdSecondNumber.trans hup')
    (natCast_succ_le_mbdNumber not_dominatorWinsIn_two_p3p2)

/-- On the $3 \times 2$ grid $P_3 \mathbin{\square} P_2$, the S-game Maker–Breaker domination
number equals $3$. -/
theorem mbdSecondNumber_pathGraph_three_boxProd_two :
    (pathGraph 3 □ pathGraph 2).mbdSecondNumber = 3 := by
  have hup' : (pathGraph 3 □ pathGraph 2).mbdSecondNumber ≤ 3 := by
    simpa using mbdSecondNumber_boxProd_le_right (pathGraph 3) (pathGraph 2)
  exact le_antisymm hup'
    (mbdNumber_pathGraph_three_boxProd_two ▸
      (pathGraph 3 □ pathGraph 2).mbdNumber_le_mbdSecondNumber)

/-- Both Maker–Breaker domination numbers of $P_3 \mathbin{\square} P_2$ equal $3$. -/
theorem mbd_pathGraph_three_boxProd_two :
    (pathGraph 3 □ pathGraph 2).mbdNumber = 3 ∧
      (pathGraph 3 □ pathGraph 2).mbdSecondNumber = 3 :=
  ⟨mbdNumber_pathGraph_three_boxProd_two, mbdSecondNumber_pathGraph_three_boxProd_two⟩

/-- On the $3 \times 3$ grid $P_3 \mathbin{\square} P_3$, the D-game Maker–Breaker domination
number equals $4$. -/
theorem mbdNumber_pathGraph_three_boxProd_three :
    (pathGraph 3 □ pathGraph 3).mbdNumber = 4 := by
  have hup' : (pathGraph 3 □ pathGraph 3).mbdSecondNumber ≤ 4 :=
    ((pathGraph 3 □ pathGraph 3).mbdSecondNumber_le_natCast_iff 4).mpr stallerTurnDomWinsIn_p3p3
  exact le_antisymm ((pathGraph 3 □ pathGraph 3).mbdNumber_le_mbdSecondNumber.trans hup')
    (natCast_succ_le_mbdNumber not_dominatorWinsIn_three_p3p3)

/-- On the $3 \times 3$ grid $P_3 \mathbin{\square} P_3$, the S-game Maker–Breaker domination
number equals $4$. -/
theorem mbdSecondNumber_pathGraph_three_boxProd_three :
    (pathGraph 3 □ pathGraph 3).mbdSecondNumber = 4 := by
  have hup' : (pathGraph 3 □ pathGraph 3).mbdSecondNumber ≤ 4 :=
    ((pathGraph 3 □ pathGraph 3).mbdSecondNumber_le_natCast_iff 4).mpr stallerTurnDomWinsIn_p3p3
  exact le_antisymm hup'
    (mbdNumber_pathGraph_three_boxProd_three ▸
      (pathGraph 3 □ pathGraph 3).mbdNumber_le_mbdSecondNumber)

/-- Both Maker–Breaker domination numbers of $P_3 \mathbin{\square} P_3$ equal $4$. -/
theorem mbd_pathGraph_three_boxProd_three :
    (pathGraph 3 □ pathGraph 3).mbdNumber = 4 ∧
      (pathGraph 3 □ pathGraph 3).mbdSecondNumber = 4 :=
  ⟨mbdNumber_pathGraph_three_boxProd_three, mbdSecondNumber_pathGraph_three_boxProd_three⟩

/-- On the $3 \times 4$ grid $P_3 \mathbin{\square} P_4$, the D-game Maker–Breaker domination
number equals $5$. -/
theorem mbdNumber_pathGraph_three_boxProd_four :
    (pathGraph 3 □ pathGraph 4).mbdNumber = 5 := by
  have hup : (pathGraph 3 □ pathGraph 4).mbdNumber ≤ 5 := by
    refine (mbdNumber_boxProd_pathGraph_add_le (pathGraph 3) 1 3).trans
      ((min_le_right _ _).trans ?_)
    rw [mbdNumber_pathGraph_three_boxProd_one, mbdSecondNumber_pathGraph_three_boxProd_three]
    norm_num
  exact le_antisymm hup (natCast_succ_le_mbdNumber not_dominatorWinsIn_four_p3p4)

/-- On the $3 \times 4$ grid $P_3 \mathbin{\square} P_4$, the S-game Maker–Breaker domination
number equals $6$. -/
theorem mbdSecondNumber_pathGraph_three_boxProd_four :
    (pathGraph 3 □ pathGraph 4).mbdSecondNumber = 6 := by
  have hne : (pathGraph 3 □ pathGraph 4).mbdSecondNumber ≠ ⊤ :=
    ((pathGraph 3 □ pathGraph 4).mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mp
      (mbdOutcome_pathGraph_boxProd (by omega) (by omega))
  exact le_antisymm (by simpa using mbdSecondNumber_le_card_div_two hne)
    (natCast_succ_le_mbdSecondNumber not_stallerTurnDomWinsIn_five_p3p4)

/-- On $P_3 \mathbin{\square} P_4$, the D-game and S-game Maker–Breaker domination numbers equal
$5$ and $6$, respectively. -/
theorem mbd_pathGraph_three_boxProd_four :
    (pathGraph 3 □ pathGraph 4).mbdNumber = 5 ∧
      (pathGraph 3 □ pathGraph 4).mbdSecondNumber = 6 :=
  ⟨mbdNumber_pathGraph_three_boxProd_four, mbdSecondNumber_pathGraph_three_boxProd_four⟩

/-! ### 4. Domination Number of $P_3 \mathbin{\square} P_n$ -/

private def p3DomPred (n i j : ℕ) : Bool :=
  (j % 4 == 0 && i == 1) ||
    (j % 4 == 2 && (i == 0 || i == 2)) ||
    ((n % 4 == 0 || n % 4 == 2) && j + 1 == n && i == 1)

private def p3DomSet (n : ℕ) : Finset (Fin 3 × Fin n) :=
  Finset.univ.filter fun p ↦ p3DomPred n p.1.val p.2.val

private lemma mem_p3DomSet {n : ℕ} (p : Fin 3 × Fin n) :
    p ∈ p3DomSet n ↔ p3DomPred n p.1.val p.2.val = true := by simp [p3DomSet]

private lemma isDominatingSet_p3DomSet (n : ℕ) :
    (pathGraph 3 □ pathGraph n).IsDominatingSet (p3DomSet n : Set (Fin 3 × Fin n)) := by
  intro ⟨i, j⟩ hnot
  rw [Finset.mem_coe, mem_p3DomSet] at hnot
  have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨(1, j), ?_, boxProd_adj_left.mpr ?_⟩
    · rw [Finset.mem_coe, mem_p3DomSet]; simp [p3DomPred, h0]
    · have hi1 : i.val ≠ 1 := fun heq ↦ hnot (by simp [p3DomPred, h0, heq])
      rw [pathGraph_adj]; have := i.isLt; change i.val + 1 = 1 ∨ 1 + 1 = i.val; omega
  · by_cases hi1 : i.val = 1
    · let jm : Fin n := ⟨j.val - 1, by omega⟩
      have hjm0 : jm.val % 4 = 0 := by change (j.val - 1) % 4 = 0; omega
      refine ⟨(1, jm), ?_, ?_⟩
      · rw [Finset.mem_coe, mem_p3DomSet]; simp [p3DomPred, hjm0]
      · exact Or.inr ⟨pathGraph_adj.mpr (Or.inr (by change (j.val - 1) + 1 = j.val; omega)),
          Fin.ext hi1⟩
    · by_cases hlast : j.val + 1 = n
      · have hn2 : n % 4 = 2 := by omega
        refine ⟨(1, j), ?_, boxProd_adj_left.mpr ?_⟩
        · rw [Finset.mem_coe, mem_p3DomSet]; simp [p3DomPred, hn2, hlast]
        · rw [pathGraph_adj]; have := i.isLt; change i.val + 1 = 1 ∨ 1 + 1 = i.val; omega
      · let jp : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
        have hjp2 : jp.val % 4 = 2 := by change (j.val + 1) % 4 = 2; omega
        refine ⟨(i, jp), ?_, boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩
        rw [Finset.mem_coe, mem_p3DomSet]
        rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 2) with hi0 | hi2
        · simp [p3DomPred, hjp2, hi0]
        · simp [p3DomPred, hjp2, hi2]
  · have hi1 : i.val = 1 := by
      have := i.isLt; by_contra hne
      rcases (by omega : i.val = 0 ∨ i.val = 2) with hi0 | hi2
      · exact hnot (by simp [p3DomPred, h2, hi0])
      · exact hnot (by simp [p3DomPred, h2, hi2])
    refine ⟨(0, j), ?_, boxProd_adj_left.mpr ?_⟩
    · rw [Finset.mem_coe, mem_p3DomSet]; simp [p3DomPred, h2]
    · rw [pathGraph_adj]; change i.val + 1 = 0 ∨ 0 + 1 = i.val; omega
  · by_cases hi1 : i.val = 1
    · by_cases hlast : j.val + 1 = n
      · have hn0 : n % 4 = 0 := by omega
        exact absurd (by simp [p3DomPred, hn0, hlast, hi1]) hnot
      · let jp : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
        have hjp0 : jp.val % 4 = 0 := by change (j.val + 1) % 4 = 0; omega
        refine ⟨(1, jp), ?_, ?_⟩
        · rw [Finset.mem_coe, mem_p3DomSet]; simp [p3DomPred, hjp0]
        · exact Or.inr ⟨pathGraph_adj.mpr (Or.inl rfl), Fin.ext hi1⟩
    · let jm : Fin n := ⟨j.val - 1, by omega⟩
      have hjm2 : jm.val % 4 = 2 := by change (j.val - 1) % 4 = 2; omega
      refine ⟨(i, jm), ?_, boxProd_adj_right.mpr ?_⟩
      · rw [Finset.mem_coe, mem_p3DomSet]
        rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 2) with hi0 | hi2
        · simp [p3DomPred, hjm2, hi0]
        · simp [p3DomPred, hjm2, hi2]
      · rw [pathGraph_adj]; exact Or.inr (by change (j.val - 1) + 1 = j.val; omega)

private def colBaseWeight (j : ℕ) : ℕ :=
  if j % 4 = 0 then 1 else if j % 4 = 2 then 2 else 0

private lemma sum_colBaseWeight (m : ℕ) :
    ∑ j ∈ Finset.range m, colBaseWeight j =
      3 * (m / 4) +
        (if m % 4 = 0 then 0 else if m % 4 = 1 then 1 else if m % 4 = 2 then 1 else 3) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; unfold colBaseWeight; split_ifs <;> omega

private lemma card_p3DomSet {n : ℕ} (hn : 1 ≤ n) :
    (p3DomSet n).card = (3 * n + 4) / 4 := by
  have hsum : (p3DomSet n).card =
      ∑ j : Fin n, ∑ i : Fin 3, (if p3DomPred n i.val j.val = true then 1 else 0) := by
    rw [p3DomSet, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun j ↦ ∑ i : Fin 3, (if p3DomPred n i.val j = true then 1 else 0))]
  have hcol : ∀ j < n,
      (∑ i : Fin 3, (if p3DomPred n i.val j = true then 1 else 0)) =
        colBaseWeight j + (if (n % 4 = 0 ∨ n % 4 = 2) ∧ j + 1 = n then 1 else 0) := by
    intro j hj
    rw [Fin.sum_univ_three]
    change (if p3DomPred n 0 j = true then 1 else 0) +
      (if p3DomPred n 1 j = true then 1 else 0) +
      (if p3DomPred n 2 j = true then 1 else 0) = _
    unfold p3DomPred colBaseWeight
    by_cases hlast : j + 1 = n <;>
      rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h0 | h1 | h2 | h3
    · have hn1 : n % 4 = 1 := (by omega); simp [hlast, h0, hn1]
    · have hn2 : n % 4 = 2 := (by omega); simp [hlast, h1, hn2]
    · have hn3 : n % 4 = 3 := (by omega); simp [hlast, h2, hn3]
    · have hn0 : n % 4 = 0 := (by omega); simp [hlast, h3, hn0]
    · simp [hlast, h0]
    · simp [hlast, h1]
    · simp [hlast, h2]
    · simp [hlast, h3]
  rw [Finset.sum_congr rfl fun j hj ↦ hcol j (Finset.mem_range.mp hj),
    Finset.sum_add_distrib, sum_colBaseWeight]
  rcases n with _ | m
  · omega
  · rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range m,
        (if ((m + 1) % 4 = 0 ∨ (m + 1) % 4 = 2) ∧ x + 1 = m + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hlt := Finset.mem_range.mp hx; split_ifs with hc <;> [omega; rfl]
    rw [hprev, zero_add]; split_ifs <;> omega

private def pack3 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private lemma testBit_pack3 :
    ∀ (b0 b1 b2 : Bool) (i : Fin 3),
      (pack3 b0 b1 b2).val.testBit i.val =
        match i with | 0 => b0 | 1 => b1 | 2 => b2 := by decide

private def close3Mask (c : Fin 8) : Fin 8 :=
  pack3 (c.val.testBit 0 || c.val.testBit 1) (c.val != 0) (c.val.testBit 1 || c.val.testBit 2)

private lemma testBit_close3Mask :
    ∀ (c : Fin 8) (i : Fin 3),
      (close3Mask c).val.testBit i.val = true ↔
        c.val.testBit i.val = true ∨
          ∃ i' : Fin 3, c.val.testBit i'.val = true ∧ (pathGraph 3).Adj i i' := by decide

private def pop3 (c : Fin 8) : ℤ :=
  (if c.val.testBit 0 then 1 else 0) +
    (if c.val.testBit 1 then 1 else 0) +
    (if c.val.testBit 2 then 1 else 0)

private lemma pop3_pack3 :
    ∀ b0 b1 b2 : Bool,
      pop3 (pack3 b0 b1 b2) =
        (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) := by decide

private def nextNeed (give c : Fin 8) : Fin 8 :=
  ⟨7 &&& (7 - ((close3Mask c).val ||| give.val)), by
    have : 7 &&& (7 - ((close3Mask c).val ||| give.val)) ≤ 7 := Nat.and_le_left; omega⟩

private lemma testBit_nextNeed :
    ∀ (give c : Fin 8) (i : Fin 3),
      (nextNeed give c).val.testBit i.val =
        (!((close3Mask c).val.testBit i.val) && !(give.val.testBit i.val)) := by decide

private def p3DomPhi : Fin 8 → Fin 8 → ℤ
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 4
  | 0, 4 => 2 | 0, 5 => 3 | 0, 6 => 4 | 0, 7 => 6
  | 1, 0 => 1 | 1, 4 => 1 | 2, 0 => 0 | 3, 0 => -1
  | 4, 0 => 1 | 4, 1 => 1 | 5, 0 => -2 | 6, 0 => -1 | 7, 0 => -3
  | _, _ => 1000

private lemma p3DomPhi_base :
    ∀ c₀ : Fin 8, p3DomPhi (nextNeed 0 c₀) c₀ ≤ 4 * pop3 c₀ - 3 := by decide

private lemma p3DomPhi_step :
    ∀ need give c : Fin 8, (need.val &&& c.val) = need.val →
      p3DomPhi (nextNeed give c) c ≤ p3DomPhi need give + 4 * pop3 c - 3 := by decide

private lemma p3DomPhi_final : ∀ give : Fin 8, 1 ≤ p3DomPhi 0 give := by decide

private def colMaskOf {n : ℕ} (D : Finset (Fin 3 × Fin n)) (j : Fin n) : Fin 8 :=
  pack3 (decide ((0, j) ∈ D)) (decide ((1, j) ∈ D)) (decide ((2, j) ∈ D))

private lemma testBit_colMaskOf {n : ℕ} (D : Finset (Fin 3 × Fin n)) (j : Fin n) (i : Fin 3) :
    (colMaskOf D j).val.testBit i.val = decide ((i, j) ∈ D) := by
  rw [colMaskOf, testBit_pack3]; fin_cases i <;> rfl

private def prevColMask {n : ℕ} (D : Finset (Fin 3 × Fin n)) (k : ℕ) (hk : k < n) : Fin 8 :=
  if hk0 : 0 < k then colMaskOf D ⟨k - 1, by omega⟩ else 0

private def needSeq {n : ℕ} (D : Finset (Fin 3 × Fin n)) (k : ℕ) (hk : k < n) : Fin 8 :=
  nextNeed (prevColMask D k hk) (colMaskOf D ⟨k, hk⟩)

private lemma testBit_fin8_of_ge (x : Fin 8) {u : ℕ} (hu : ¬ u < 3) :
    x.val.testBit u = false :=
  Nat.testBit_lt_two_pow <| lt_of_lt_of_le x.isLt <| by
    have : 3 ≤ u := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) this

private lemma needSeq_must_be_in_next {n : ℕ} {D : Finset (Fin 3 × Fin n)}
    (hD : (pathGraph 3 □ pathGraph n).IsDominatingSet (D : Set (Fin 3 × Fin n)))
    (k : ℕ) (hk : k < n) (i : Fin 3)
    (hbit : (needSeq D k hk).val.testBit i.val = true) :
    ∃ hk1 : k + 1 < n, (i, ⟨k + 1, hk1⟩) ∈ D := by
  rw [needSeq, testBit_nextNeed, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hbit
  have hnclose : ¬ ((close3Mask (colMaskOf D ⟨k, hk⟩)).val.testBit i.val = true) := by
    simp [hbit.1]
  rw [testBit_close3Mask] at hnclose; push Not at hnclose
  have hnotD : (i, ⟨k, hk⟩) ∉ (D : Set (Fin 3 × Fin n)) := fun hmD ↦
    hnclose.1 (by simpa [Finset.mem_coe.mp hmD] using testBit_colMaskOf D ⟨k, hk⟩ i)
  obtain ⟨⟨i', j'⟩, hmem, hadj⟩ := hD (i, ⟨k, hk⟩) hnotD
  rcases hadj with ⟨hvert, hj'⟩ | ⟨hhor, hi'⟩
  · subst hj'
    have hb := testBit_colMaskOf D ⟨k, hk⟩ i'
    simp only [Finset.mem_coe.mp hmem, decide_true] at hb
    exact absurd hvert (hnclose.2 i' hb)
  · subst hi'
    simp only [pathGraph_adj] at hhor
    rcases hhor with hnext | hprev
    · have hk1 : k + 1 < n := by have := j'.isLt; omega
      have hj_eq : j' = ⟨k + 1, hk1⟩ := Fin.ext hnext.symm
      subst hj_eq
      exact ⟨hk1, Finset.mem_coe.mp hmem⟩
    · have hk0 : 0 < k := by omega
      have hp : prevColMask D k hk = colMaskOf D ⟨k - 1, by omega⟩ := by simp [prevColMask, hk0]
      have hprev_bit := hbit.2
      rw [hp, testBit_colMaskOf] at hprev_bit
      have hj_eq : j' = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [← hj_eq] at hprev_bit
      simp [Finset.mem_coe.mp hmem] at hprev_bit

private def colCost {n : ℕ} (D : Finset (Fin 3 × Fin n)) (x : ℕ) : ℤ :=
  if hx : x < n then 4 * pop3 (colMaskOf D ⟨x, hx⟩) - 3 else 0

private lemma three_mul_add_one_le_four_mul_card_of_isDominatingSet {n : ℕ} (hn : 1 ≤ n)
    {D : Finset (Fin 3 × Fin n)}
    (hD : (pathGraph 3 □ pathGraph n).IsDominatingSet (D : Set (Fin 3 × Fin n))) :
    3 * n + 1 ≤ 4 * D.card := by
  have hdp : ∀ k (hk : k < n),
      p3DomPhi (needSeq D k hk) (colMaskOf D ⟨k, hk⟩) ≤
        ∑ x ∈ Finset.range (k + 1), colCost D x := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.sum_range_one]
      have hc0 : colCost D 0 = 4 * pop3 (colMaskOf D ⟨0, hk⟩) - 3 := by simp [colCost, hk]
      have hprev0 : prevColMask D 0 hk = 0 := by simp [prevColMask]
      rw [hc0, needSeq, hprev0]
      exact p3DomPhi_base (colMaskOf D ⟨0, hk⟩)
    | succ k ih =>
      intro hk1
      have hk : k < n := Nat.lt_of_succ_lt hk1
      have hsub : ((needSeq D k hk).val &&& (colMaskOf D ⟨k + 1, hk1⟩).val) =
          (needSeq D k hk).val := by
        refine Nat.eq_of_testBit_eq fun u ↦ ?_
        rw [Nat.testBit_and]
        by_cases hu : u < 3
        · cases hnd : (needSeq D k hk).val.testBit u
          · simp
          · obtain ⟨_, hmem⟩ := needSeq_must_be_in_next hD k hk ⟨u, hu⟩ hnd
            have hcm := testBit_colMaskOf D ⟨k + 1, hk1⟩ ⟨u, hu⟩
            simp [hmem] at hcm; simp [hcm]
        · simp [testBit_fin8_of_ge _ hu]
      have hstep := p3DomPhi_step (needSeq D k hk) (colMaskOf D ⟨k, hk⟩)
        (colMaskOf D ⟨k + 1, hk1⟩) hsub
      have hprev := ih hk
      have hck : colCost D (k + 1) = 4 * pop3 (colMaskOf D ⟨k + 1, hk1⟩) - 3 := by
        simp [colCost, hk1]
      have hprev_succ : prevColMask D (k + 1) hk1 = colMaskOf D ⟨k, hk⟩ := by simp [prevColMask]
      rw [Finset.sum_range_succ, hck, needSeq, hprev_succ]
      linarith
  have hlast_lt : n - 1 < n := by omega
  have hneed_zero : needSeq D (n - 1) hlast_lt = 0 := by
    ext
    refine Nat.eq_of_testBit_eq fun u ↦ ?_
    rw [Fin.val_zero, Nat.zero_testBit]
    by_cases hu : u < 3
    · cases hnd : (needSeq D (n - 1) hlast_lt).val.testBit u
      · rfl
      · obtain ⟨hk1, _⟩ := needSeq_must_be_in_next hD (n - 1) hlast_lt ⟨u, hu⟩ hnd; omega
    · exact testBit_fin8_of_ge _ hu
  have h1 : (1 : ℤ) ≤ p3DomPhi (needSeq D (n - 1) hlast_lt) (colMaskOf D ⟨n - 1, hlast_lt⟩) := by
    rw [hneed_zero]; exact p3DomPhi_final _
  have h2 := hdp (n - 1) hlast_lt
  rw [show n - 1 + 1 = n by omega, ← Fin.sum_univ_eq_sum_range (colCost D)] at h2
  have hcost_eq : ∑ j : Fin n, colCost D j.val =
      ∑ j : Fin n, (4 * pop3 (colMaskOf D j) - 3) :=
    Finset.sum_congr rfl fun j _ ↦ by
      unfold colCost; split_ifs with hj <;> [rfl; exact absurd j.isLt hj]
  have hDcard : (D.card : ℤ) = ∑ j : Fin n, pop3 (colMaskOf D j) := by
    have hboole : (D.card : ℤ) = ∑ p : Fin 3 × Fin n, (if p ∈ D then (1 : ℤ) else 0) := by simp
    rw [hboole, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_three, colMaskOf, pop3_pack3]
    simp only [decide_eq_true_eq]
  rw [hcost_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hDcard] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  omega

/-- The domination number of the $3 \times n$ grid $P_3 \mathbin{\square} P_n$ equals
$\lfloor (3n + 4) / 4 \rfloor$ for all $n \ge 1$ (Jacobson–Kinch). -/
theorem dominationNumber_pathGraph_three_boxProd {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph 3 □ pathGraph n).dominationNumber = (3 * n + 4) / 4 := by
  refine le_antisymm ?_ ?_
  · exact ((pathGraph 3 □ pathGraph n).dominationNumber_le_of_isDominatingSet
      (isDominatingSet_p3DomSet n)).trans_eq (card_p3DomSet hn)
  · obtain ⟨D, hD, hcard⟩ :=
      (pathGraph 3 □ pathGraph n).exists_isDominatingSet_card_eq_dominationNumber
    have h4 := three_mul_add_one_le_four_mul_card_of_isDominatingSet hn hD
    omega

/-! ### 5. General Bounds for $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n)$ -/

/-- Modular offset $\sigma(n) \in \{0, -1, 1\}$ for the upper bound on
$\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n)$: $0$ if $3 \mid n$, $-1$ if
$n \equiv 1 \pmod{3}$, and $1$ if $n \equiv 2 \pmod{3}$. -/
def gridModThreeOffset (n : ℕ) : ℤ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then -1 else 1

lemma gridModThreeOffset_def (n : ℕ) :
    gridModThreeOffset n = if n % 3 = 0 then 0 else if n % 3 = 1 then -1 else 1 := rfl

@[simp, grind =]
lemma gridModThreeOffset_zero : gridModThreeOffset 0 = 0 := rfl

@[simp, grind =]
lemma gridModThreeOffset_add_three (n : ℕ) :
    gridModThreeOffset (n + 3) = gridModThreeOffset n := by
  simp [gridModThreeOffset]

lemma gridModThreeOffset_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) :
    gridModThreeOffset n = 0 := by simp [gridModThreeOffset, h]

lemma gridModThreeOffset_of_dvd {n : ℕ} (h : 3 ∣ n) :
    gridModThreeOffset n = 0 :=
  gridModThreeOffset_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd h)

lemma gridModThreeOffset_of_mod_eq_one {n : ℕ} (h : n % 3 = 1) :
    gridModThreeOffset n = -1 := by simp [gridModThreeOffset, h]

lemma gridModThreeOffset_of_mod_eq_two {n : ℕ} (h : n % 3 = 2) :
    gridModThreeOffset n = 1 := by simp [gridModThreeOffset, h]

lemma dvd_four_mul_add_gridModThreeOffset (n : ℕ) :
    (3 : ℤ) ∣ 4 * (n : ℤ) + gridModThreeOffset n := by
  unfold gridModThreeOffset; split_ifs <;> omega

lemma nonneg_four_mul_add_gridModThreeOffset {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 4 * (n : ℤ) + gridModThreeOffset n := by
  unfold gridModThreeOffset; split_ifs <;> omega

private lemma mbdNumber_pathGraph_three_boxProd_upper {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph 3 □ pathGraph n).mbdNumber ≤
      (((4 * (n : ℤ) + gridModThreeOffset n) / 3).toNat : ℕ∞) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | hge5
    · rw [mbdNumber_pathGraph_three_boxProd_two]; decide
    · rw [mbdNumber_pathGraph_three_boxProd_three]; decide
    · rw [mbdNumber_pathGraph_three_boxProd_four]; decide
    · have hsub : n = (n - 3) + 3 := by omega
      have hsplit := mbdNumber_boxProd_pathGraph_add_le (pathGraph 3) (n - 3) 3
      rw [← hsub] at hsplit
      have hprev := ih (n - 3) (by omega) (by omega)
      have heq_nat :
          ((4 * ((n - 3 : ℕ) : ℤ) + gridModThreeOffset (n - 3)) / 3).toNat + 4 =
            ((4 * (n : ℤ) + gridModThreeOffset n) / 3).toNat := by
        unfold gridModThreeOffset; split_ifs <;> omega
      calc (pathGraph 3 □ pathGraph n).mbdNumber
          ≤ (pathGraph 3 □ pathGraph (n - 3)).mbdNumber +
              (pathGraph 3 □ pathGraph 3).mbdSecondNumber :=
            hsplit.trans (min_le_right _ _)
        _ ≤ (((4 * ((n - 3 : ℕ) : ℤ) + gridModThreeOffset (n - 3)) / 3).toNat : ℕ∞) + 4 := by
            rw [mbdSecondNumber_pathGraph_three_boxProd_three]
            exact add_le_add hprev le_rfl
        _ = (((4 * (n : ℤ) + gridModThreeOffset n) / 3).toNat : ℕ∞) := by
            rw [← heq_nat, Nat.cast_add]; rfl

/-- For every integer $n \ge 2$, the D-game Maker–Breaker domination number of
$P_3 \mathbin{\square} P_n$ satisfies
$\lfloor (3n + 4) / 4 \rfloor \le \gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n)
\le (4n + \sigma(n)) / 3$. -/
theorem mbdNumber_pathGraph_three_boxProd_bounds {n : ℕ} (hn : 2 ≤ n) :
    (((3 * n + 4) / 4 : ℕ) : ℕ∞) ≤ (pathGraph 3 □ pathGraph n).mbdNumber ∧
      (pathGraph 3 □ pathGraph n).mbdNumber ≤
        (((4 * (n : ℤ) + gridModThreeOffset n) / 3).toNat : ℕ∞) := by
  refine ⟨?_, mbdNumber_pathGraph_three_boxProd_upper hn⟩
  rw [← dominationNumber_pathGraph_three_boxProd (by omega)]
  exact (pathGraph 3 □ pathGraph n).dominationNumber_le_mbdNumber

/-- Cleared integer form of the bounds on $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n)$ for
$n \ge 2$: $\gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_n) = m$ for a natural number $m$
satisfying $\lfloor (3n + 4) / 4 \rfloor \le m$ and $3m \le 4n + \sigma(n)$. -/
theorem mbdNumber_pathGraph_three_boxProd_int_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, (pathGraph 3 □ pathGraph n).mbdNumber = (m : ℕ∞) ∧
      ((3 * n + 4) / 4 : ℤ) ≤ (m : ℤ) ∧
      3 * (m : ℤ) ≤ 4 * (n : ℤ) + gridModThreeOffset n := by
  obtain ⟨hlo, hhi⟩ := mbdNumber_pathGraph_three_boxProd_bounds hn
  have hne : (pathGraph 3 □ pathGraph n).mbdNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hhi
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨m, hm.symm, ?_, ?_⟩
  · rw [← hm] at hlo
    have hlo_nat : (3 * n + 4) / 4 ≤ m := Nat.cast_le.mp hlo
    omega
  · rw [← hm] at hhi
    have hhi_nat : m ≤ ((4 * (n : ℤ) + gridModThreeOffset n) / 3).toNat := Nat.cast_le.mp hhi
    have hnn := nonneg_four_mul_add_gridModThreeOffset (by omega : 1 ≤ n)
    have hdvd := dvd_four_mul_add_gridModThreeOffset n
    omega

/-- Concrete non-vacuity benchmark on the $3 \times 5$ grid $P_3 \mathbin{\square} P_5$:
$o(P_3 \mathbin{\square} P_5) = \mathcal{D}$, $\gamma(P_3 \mathbin{\square} P_5) = 4$, and
$4 \le \gamma_{\mathrm{MB}}(P_3 \mathbin{\square} P_5) \le 7$. -/
theorem mbdNumber_pathGraph_three_boxProd_five_bounds :
    (pathGraph 3 □ pathGraph 5).mbdOutcome = .D ∧
      (pathGraph 3 □ pathGraph 5).dominationNumber = 4 ∧
      (4 : ℕ∞) ≤ (pathGraph 3 □ pathGraph 5).mbdNumber ∧
      (pathGraph 3 □ pathGraph 5).mbdNumber ≤ 7 := by
  have hb := mbdNumber_pathGraph_three_boxProd_bounds (n := 5) (by omega)
  refine ⟨mbdOutcome_pathGraph_boxProd_of_le (by omega) (by omega),
    dominationNumber_pathGraph_three_boxProd (n := 5) (by omega), ?_, ?_⟩
  · exact le_trans (by decide) hb.1
  · exact hb.2.trans (by decide)

end Papers.arxiv_2310_04103
