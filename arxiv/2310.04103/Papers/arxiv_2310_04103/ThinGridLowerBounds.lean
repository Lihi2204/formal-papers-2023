module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v1),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.MakerBreaker
public import PaperLib.Combinatorics.SimpleGraph.MakerBreakerDomination
public import Papers.arxiv_2310_04103.ThinGridHypergraph

/-!
# Boundary Grid Hypergraphs and Staller Lower Bounds on $P_2 \mathbin{\square} P_n$

This module establishes the inductive Staller lower bounds for both the S-game and the D-game on
thin grids $P_2 \mathbin{\square} P_n$ used in `ThinGrids.lean` to prove Forcan and Qi's exact
Maker–Breaker domination number formulas in Pakanun Dokyeesun, *Maker-Breaker domination game on
Cartesian products of graphs* (`arXiv:2310.04103v1`), under standard Lean axioms.

Using boundary-truncated closed-neighborhood hypergraphs `bEdges` and `uEdges` together with
column-peeling reductions (`peel_col0`, `peel_01`, `peel_c2`, `peel_03`, `peel_13`, `peel_ge4`),
we prove that Dominator cannot win the S-game on $P_2 \mathbin{\square} P_n$ in $n - 1$ moves for
any $n \ge 1$ (`not_grid_stallerTurnDomWinsIn`), and cannot win the D-game on
$P_2 \mathbin{\square} P_n$ in $n - 3$ moves for any $n \ge 3$ (`not_grid_dominatorWinsIn`).

## Main declarations

- `Papers.«arxiv-2310.04103».gridGraph`, `Papers.«arxiv-2310.04103».gPt`,
  `Papers.«arxiv-2310.04103».mem_gridClosedNbh`
- `Papers.«arxiv-2310.04103».not_grid_stallerTurnDomWinsIn`
- `Papers.«arxiv-2310.04103».not_grid_dominatorWinsIn`

## Source correspondence

- `main.tex`, Section 2, lower-bound half of Theorem 2.10
  (`\label{thm:P2}`).
-/

@[expose] public section

namespace Papers.arxiv_2310_04103

/-- Thin grid graph $P_2 \mathbin{\square} P_n$ on `Fin 2 × Fin n`. -/
abbrev gridGraph (n : ℕ) : SimpleGraph (Fin 2 × Fin n) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n

/-- Coordinate constructor `(r, c)` for vertices of `gridGraph n`. -/
def gPt {n : ℕ} (r c : ℕ) (hr : r < 2 := by omega) (hc : c < n := by omega) :
    Fin 2 × Fin n :=
  (⟨r, hr⟩, ⟨c, hc⟩)

/-- Row coordinate of `gPt r c hr hc`. -/
@[simp] lemma gPt_fst {n r c : ℕ} (hr : r < 2) (hc : c < n) :
    (gPt r c hr hc).1 = ⟨r, hr⟩ := rfl

/-- Column coordinate of `gPt r c hr hc`. -/
@[simp] lemma gPt_snd {n r c : ℕ} (hr : r < 2) (hc : c < n) :
    (gPt r c hr hc).2 = ⟨c, hc⟩ := rfl

/-- Equality of two `gPt` vertices reduces to equality of their row and column indices. -/
@[simp] lemma gPt_mk_eq_iff {n r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < 2) (hc₁ : c₁ < n)
    (hr₂ : r₂ < 2) (hc₂ : c₂ < n) :
    gPt r₁ c₁ hr₁ hc₁ = gPt r₂ c₂ hr₂ hc₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  simp [gPt, Fin.ext_iff]

/-- Explicit coordinate characterization of closed neighborhoods in `gridGraph n`. -/
lemma mem_gridClosedNbh {n : ℕ} {u v : Fin 2 × Fin n} :
    u ∈ (gridGraph n).closedNeighborSet v ↔
      u.2.val = v.2.val ∨
      (u.1.val = v.1.val ∧ (v.2.val + 1 = u.2.val ∨ u.2.val + 1 = v.2.val)) := by
  simp only [SimpleGraph.mem_closedNeighborSet, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, Prod.ext_iff, Fin.ext_iff]
  have hu1 := u.1.isLt; have hv1 := v.1.isLt; omega

private def bEdges (n : ℕ) (dr : Bool) : Set (Set (Fin 2 × Fin n)) :=
  {e | ∃ v : Fin 2 × Fin n, ¬(v.1.val = 0 ∧ v.2.val = 0) ∧
    (dr = false ∨ v.2.val + 1 < n) ∧ e = (gridGraph n).closedNeighborSet v}

private def uEdges (n : ℕ) : Set (Set (Fin 2 × Fin n)) :=
  {e | ∃ v : Fin 2 × Fin n, 0 < v.2.val ∧ e = (gridGraph n).closedNeighborSet v}

private def locSet (n : ℕ) (L : List (ℕ × ℕ)) : Set (Fin 2 × Fin n) :=
  {u | (u.1.val, u.2.val) ∈ L}

private lemma locSet_nil (n : ℕ) : locSet n [] = ∅ := by ext; simp [locSet]

private lemma locSet_cons {n r c : ℕ} (hr : r < 2) (hc : c < n) (L : List (ℕ × ℕ)) :
    locSet n ((r, c) :: L) = insert (gPt r c hr hc) (locSet n L) := by
  ext ⟨⟨ru, hru⟩, ⟨cu, hcu⟩⟩; simp [locSet, gPt, Fin.ext_iff]

private def gridAdjB (rv cv r c : ℕ) : Bool :=
  c == cv || (r == rv && (cv + 1 == c || c + 1 == cv))

private lemma gridAdjB_iff {n : ℕ} {rv cv : ℕ} (hrv : rv < 2) (hcv : cv < n)
    (u : Fin 2 × Fin n) :
    gridAdjB rv cv u.1.val u.2.val = true ↔
      u ∈ (gridGraph n).closedNeighborSet (gPt rv cv hrv hcv) := by
  rw [mem_gridClosedNbh]; simp [gridAdjB, gPt]

private def pts4 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]

private lemma mem_pts4_of_lt {r c : ℕ} (hr : r < 2) (hc : c ≤ 3) : (r, c) ∈ pts4 := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide

private def unhitOkB (rv cv C : ℕ) (XL : List (ℕ × ℕ)) : Bool :=
  !(rv == 0 && cv == 0) && decide (rv < 2 ∧ cv + 2 ≤ C) &&
    XL.all fun p ↦ !gridAdjB rv cv p.1 p.2

private lemma not_hDom_of_unhitB {n : ℕ} {dr : Bool} {rv cv C : ℕ} {XL : List (ℕ × ℕ)}
    {Xfar : Set (Fin 2 × Fin n)} (hcv : cv < n) (hdr : dr = false ∨ cv + 1 < n)
    (hfar : ∀ z ∈ Xfar, C ≤ z.2.val) (hok : unhitOkB rv cv C XL = true) :
    ¬ hDom (bEdges n dr) (locSet n XL ∪ Xfar) := by
  simp only [unhitOkB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨hne0, hrv, hC⟩, hXL⟩ := hok
  intro hD
  obtain ⟨w, hwN, hwX⟩ := hD _ ⟨gPt rv cv hrv hcv,
    fun h ↦ by simp [gPt] at h; simp_all, hdr, rfl⟩
  rcases hwX with hwL | hwf
  · exact absurd ((gridAdjB_iff hrv hcv w).mpr hwN) (by simpa using hXL _ hwL)
  · have := hfar w hwf; rw [mem_gridClosedNbh] at hwN; simp [gPt] at hwN; omega

private lemma not_stalTurn_zero_of_unhitB {n : ℕ} {dr : Bool} {rv cv C : ℕ}
    {XL : List (ℕ × ℕ)} {Xfar Y : Set (Fin 2 × Fin n)} (hcv : cv < n)
    (hdr : dr = false ∨ cv + 1 < n) (hfar : ∀ z ∈ Xfar, C ≤ z.2.val)
    (hok : unhitOkB rv cv C XL = true) :
    ¬ hStalTurnWins (bEdges n dr) 0 (locSet n XL ∪ Xfar) Y := fun h ↦
  not_hDom_of_unhitB hcv hdr hfar hok (h.elim id fun ⟨_, ⟨s, hs⟩, hl⟩ ↦ hl s hs)

private def forceOkB (rv cv rs cs rd cd C : ℕ) (XL YL : List (ℕ × ℕ)) : Bool :=
  unhitOkB rv cv C XL &&
    decide (cv ≤ 2 ∧ rs < 2 ∧ cs ≤ 3 ∧ cs < C ∧
      rd < 2 ∧ cd ≤ 3 ∧ cd < C ∧ ¬(rs = rd ∧ cs = cd)) &&
    !XL.contains (rs, cs) && !YL.contains (rs, cs) &&
    !XL.contains (rd, cd) && !YL.contains (rd, cd) &&
    pts4.all fun p ↦
      (gridAdjB rv cv p.1 p.2 && !YL.contains p) == (p == (rs, cs) || p == (rd, cd))

private lemma locSet_force {n k : ℕ} {dr : Bool} {rv cv rs cs rd cd C : ℕ}
    {XL YL : List (ℕ × ℕ)} {Xfar : Set (Fin 2 × Fin n)}
    (hbound : cv < n ∧ cs < n ∧ cd < n) (hdr : dr = false ∨ cv + 1 < n)
    (hfar : ∀ z ∈ Xfar, C ≤ z.2.val) (hok : forceOkB rv cv rs cs rd cd C XL YL = true)
    (hwin : hStalTurnWins (bEdges n dr) (k + 1) (locSet n XL ∪ Xfar) (locSet n YL)) :
    hStalTurnWins (bEdges n dr) k
      (locSet n ((rd, cd) :: XL) ∪ Xfar) (locSet n ((rs, cs) :: YL)) := by
  simp only [forceOkB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨huok, hdims⟩, hsX⟩, hsY⟩, hdX⟩, hdY⟩, hres⟩ := hok
  obtain ⟨hcv2, hrs, hcs3, hcsC, hrd, hcd3, hcdC, hne_sd⟩ := hdims
  simp only [unhitOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, List.all_eq_true, decide_eq_true_eq] at huok
  obtain ⟨⟨hne0_or, hrv, hC⟩, hXL⟩ := huok
  have hne0 : ¬(rv = 0 ∧ cv = 0) := not_and_or.mpr hne0_or
  rw [locSet_cons hrd hbound.2.2, Set.insert_union, locSet_cons hrs hbound.2.1]
  refine hStalTurnWins_force (E := bEdges n dr)
    (e₀ := (gridGraph n).closedNeighborSet (gPt rv cv hrv hbound.1))
    ⟨gPt rv cv hrv hbound.1, fun h ↦ hne0 (by simpa [gPt] using h), hdr, rfl⟩
    (Set.disjoint_left.mpr fun w hwN hwX ↦ ?_)
    (s := gPt rs cs hrs hbound.2.1) (df := gPt rd cd hrd hbound.2.2) ?_ ?_
    (fun h ↦ hne_sd (by simpa [gPt, Fin.ext_iff] using h)) (Set.ext fun u ↦ ?_) hwin
  · rcases hwX with hwL | hwf
    · exact Bool.eq_false_iff.mp (hXL _ hwL) ((gridAdjB_iff hrv hbound.1 w).mpr hwN)
    · have := hfar w hwf; rw [mem_gridClosedNbh] at hwN; dsimp only [gPt] at hwN; omega
  · rintro ((hsL | hsf) | hsYL)
    · exact hsX hsL
    · have := hfar _ hsf; dsimp only [gPt] at this; omega
    · exact hsY hsYL
  · rintro ((hdL | hdf) | hdYL)
    · exact hdX hdL
    · have := hfar _ hdf; dsimp only [gPt] at this; omega
    · exact hdY hdYL
  · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hu3 : u.2.val ≤ 3
    · have hp := hres (u.1.val, u.2.val) (mem_pts4_of_lt u.1.isLt hu3)
      rw [← gridAdjB_iff hrv hbound.1 u]
      have hiff :
          (gridAdjB rv cv u.1.val u.2.val && !decide ((u.1.val, u.2.val) ∈ YL)) = true ↔
            ((u.1.val, u.2.val) == (rs, cs) || (u.1.val, u.2.val) == (rd, cd)) = true := by
        rw [hp]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
        decide_eq_false_iff_not, Prod.mk.injEq] at hiff
      simpa [locSet, gPt, Prod.ext_iff, Fin.ext_iff] using hiff
    · constructor
      · rintro ⟨huN, _⟩; rw [mem_gridClosedNbh] at huN; dsimp only [gPt] at huN; omega
      · rintro (rfl | rfl) <;> dsimp only [gPt] at hu3 <;> omega

private def dtOkB (r₁ c₁ r₂ c₂ rs cs ru₁ cu₁ ru₂ cu₂ C : ℕ) (XL YL : List (ℕ × ℕ)) : Bool :=
  unhitOkB r₁ c₁ C XL && unhitOkB r₂ c₂ C XL &&
    decide (c₁ ≤ 2 ∧ c₂ ≤ 2 ∧ rs < 2 ∧ cs ≤ 3 ∧ cs < C ∧ ru₁ < 2 ∧ cu₁ ≤ 3 ∧ cu₁ < C ∧
      ru₂ < 2 ∧ cu₂ ≤ 3 ∧ cu₂ < C ∧ ¬(rs = ru₁ ∧ cs = cu₁) ∧ ¬(rs = ru₂ ∧ cs = cu₂) ∧
      ¬(ru₁ = ru₂ ∧ cu₁ = cu₂)) &&
    !XL.contains (rs, cs) && !YL.contains (rs, cs) &&
    !XL.contains (ru₁, cu₁) && !YL.contains (ru₁, cu₁) &&
    !XL.contains (ru₂, cu₂) && !YL.contains (ru₂, cu₂) &&
    pts4.all (fun p ↦ (gridAdjB r₁ c₁ p.1 p.2 && !YL.contains p) ==
      (p == (rs, cs) || p == (ru₁, cu₁))) &&
    pts4.all (fun p ↦ (gridAdjB r₂ c₂ p.1 p.2 && !YL.contains p) ==
      (p == (rs, cs) || p == (ru₂, cu₂)))

private lemma locSet_double_threat {n : ℕ} {dr : Bool} (k : ℕ)
    {r₁ c₁ r₂ c₂ rs cs ru₁ cu₁ ru₂ cu₂ C : ℕ} {XL YL : List (ℕ × ℕ)}
    {Xfar : Set (Fin 2 × Fin n)}
    (hbound : c₁ < n ∧ c₂ < n ∧ cs < n ∧ cu₁ < n ∧ cu₂ < n)
    (hdr : dr = false ∨ (c₁ + 1 < n ∧ c₂ + 1 < n))
    (hfar : ∀ z ∈ Xfar, C ≤ z.2.val)
    (hok : dtOkB r₁ c₁ r₂ c₂ rs cs ru₁ cu₁ ru₂ cu₂ C XL YL = true) :
    ¬ hStalTurnWins (bEdges n dr) k (locSet n XL ∪ Xfar) (locSet n YL) := by
  have hu1 : unhitOkB r₁ c₁ C XL = true := by
    simp only [dtOkB, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1.1.1
  have hu2 : unhitOkB r₂ c₂ C XL = true := by
    simp only [dtOkB, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1.1.1.1.1.2
  simp only [dtOkB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hd⟩, hsX⟩, hsY⟩, h1X⟩, h1Y⟩, h2X⟩, h2Y⟩, hres1⟩, hres2⟩ := hok
  obtain ⟨hc12, hc22, hrs, hcs3, hcsC, hru1, hcu13, hcu1C, hru2, hcu23, hcu2C,
    hsu1, hsu2, hu12⟩ := hd
  have hr1 : r₁ < 2 := by
    simp only [unhitOkB, Bool.and_eq_true, decide_eq_true_eq] at hu1; exact hu1.1.2.1
  have hr2 : r₂ < 2 := by
    simp only [unhitOkB, Bool.and_eq_true, decide_eq_true_eq] at hu2; exact hu2.1.2.1
  have hne1 : ¬(r₁ = 0 ∧ c₁ = 0) := by
    simp only [unhitOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hu1
    exact not_and_or.mpr hu1.1.1
  have hne2 : ¬(r₂ = 0 ∧ c₂ = 0) := by
    simp only [unhitOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hu2
    exact not_and_or.mpr hu2.1.1
  have hC1 : c₁ + 2 ≤ C := by
    simp only [unhitOkB, Bool.and_eq_true, decide_eq_true_eq] at hu1; exact hu1.1.2.2
  have hC2 : c₂ + 2 ≤ C := by
    simp only [unhitOkB, Bool.and_eq_true, decide_eq_true_eq] at hu2; exact hu2.1.2.2
  have hXL1 : ∀ p ∈ XL, gridAdjB r₁ c₁ p.1 p.2 = false := by
    simp only [unhitOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hu1
    exact hu1.2
  have hXL2 : ∀ p ∈ XL, gridAdjB r₂ c₂ p.1 p.2 = false := by
    simp only [unhitOkB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hu2
    exact hu2.2
  refine not_hStalTurnWins_of_double_threat (E := bEdges n dr) k
    (e₁ := (gridGraph n).closedNeighborSet (gPt r₁ c₁ hr1 hbound.1))
    (e₂ := (gridGraph n).closedNeighborSet (gPt r₂ c₂ hr2 hbound.2.1))
    ⟨gPt r₁ c₁ hr1 hbound.1, fun h ↦ hne1 (by simpa [gPt] using h),
      hdr.imp_right And.left, rfl⟩
    ⟨gPt r₂ c₂ hr2 hbound.2.1, fun h ↦ hne2 (by simpa [gPt] using h),
      hdr.imp_right And.right, rfl⟩
    (Set.disjoint_left.mpr fun w hwN hwX ↦ hwX.elim
      (fun hwL ↦ Bool.eq_false_iff.mp (hXL1 _ hwL) ((gridAdjB_iff hr1 hbound.1 w).mpr hwN))
      (fun hwf ↦ by
        have := hfar w hwf; rw [mem_gridClosedNbh] at hwN; dsimp only [gPt] at hwN; omega))
    (Set.disjoint_left.mpr fun w hwN hwX ↦ hwX.elim
      (fun hwL ↦ Bool.eq_false_iff.mp (hXL2 _ hwL) ((gridAdjB_iff hr2 hbound.2.1 w).mpr hwN))
      (fun hwf ↦ by
        have := hfar w hwf; rw [mem_gridClosedNbh] at hwN; dsimp only [gPt] at hwN; omega))
    (s := gPt rs cs hrs hbound.2.2.1) (u₁ := gPt ru₁ cu₁ hru1 hbound.2.2.2.1)
    (u₂ := gPt ru₂ cu₂ hru2 hbound.2.2.2.2)
    (by rintro ((hL | hf) | hY); exacts [hsX hL,
      by have := hfar _ hf; dsimp only [gPt] at this; omega, hsY hY])
    (by rintro ((hL | hf) | hY); exacts [h1X hL,
      by have := hfar _ hf; dsimp only [gPt] at this; omega, h1Y hY])
    (by rintro ((hL | hf) | hY); exacts [h2X hL,
      by have := hfar _ hf; dsimp only [gPt] at this; omega, h2Y hY])
    (fun h ↦ hsu1 (by simpa [gPt, Fin.ext_iff] using h))
    (fun h ↦ hsu2 (by simpa [gPt, Fin.ext_iff] using h))
    (fun h ↦ hu12 (by simpa [gPt, Fin.ext_iff] using h))
    (Set.ext fun u ↦ ?_) (Set.ext fun u ↦ ?_)
  · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hu3 : u.2.val ≤ 3
    · have hp := hres1 (u.1.val, u.2.val) (mem_pts4_of_lt u.1.isLt hu3)
      rw [← gridAdjB_iff hr1 hbound.1 u]
      have hiff :
          (gridAdjB r₁ c₁ u.1.val u.2.val && !decide ((u.1.val, u.2.val) ∈ YL)) = true ↔
            ((u.1.val, u.2.val) == (rs, cs) || (u.1.val, u.2.val) == (ru₁, cu₁)) = true := by
        rw [hp]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
        decide_eq_false_iff_not, Prod.mk.injEq] at hiff
      simpa [locSet, gPt, Prod.ext_iff, Fin.ext_iff] using hiff
    · constructor
      · rintro ⟨huN, _⟩; rw [mem_gridClosedNbh] at huN; dsimp only [gPt] at huN; omega
      · rintro (rfl | rfl) <;> dsimp only [gPt] at hu3 <;> omega
  · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hu3 : u.2.val ≤ 3
    · have hp := hres2 (u.1.val, u.2.val) (mem_pts4_of_lt u.1.isLt hu3)
      rw [← gridAdjB_iff hr2 hbound.2.1 u]
      have hiff :
          (gridAdjB r₂ c₂ u.1.val u.2.val && !decide ((u.1.val, u.2.val) ∈ YL)) = true ↔
            ((u.1.val, u.2.val) == (rs, cs) || (u.1.val, u.2.val) == (ru₂, cu₂)) = true := by
        rw [hp]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
        decide_eq_false_iff_not, Prod.mk.injEq] at hiff
      simpa [locSet, gPt, Prod.ext_iff, Fin.ext_iff] using hiff
    · constructor
      · rintro ⟨huN, _⟩; rw [mem_gridClosedNbh] at huN; dsimp only [gPt] at huN; omega
      · rintro (rfl | rfl) <;> dsimp only [gPt] at hu3 <;> omega

private def shiftMap {n : ℕ} (sh : ℕ) (flip : Bool) (hsh : sh ≤ n)
    (u : Fin 2 × Fin (n - sh)) : Fin 2 × Fin n :=
  (if flip then ⟨1 - u.1.val, by omega⟩ else u.1, ⟨u.2.val + sh, by omega⟩)

private lemma shiftMap_injective {n sh : ℕ} {flip : Bool} (hsh : sh ≤ n) :
    Function.Injective (shiftMap sh flip hsh) := by
  rintro ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ h
  simp only [shiftMap, Prod.mk.injEq, Fin.ext_iff] at h
  ext <;> dsimp
  · cases flip <;> simp_all; omega
  · omega

private def shiftOkB (sh : ℕ) (flip : Bool) (XL YL : List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ sh) && XL.all (fun p ↦ decide (p.2 < sh) && !YL.contains p) &&
    YL.all (fun p ↦ decide (p.2 < sh)) && YL.contains (if flip then 0 else 1, sh - 1)

private lemma locSet_shift_pullback {n k sh : ℕ} {dr flip : Bool} (hsh : sh ≤ n)
    {XL YL : List (ℕ × ℕ)} {Xfar : Set (Fin 2 × Fin n)}
    (hfar : ∀ z ∈ Xfar, sh ≤ z.2.val) (hok : shiftOkB sh flip XL YL = true)
    (hwin : hStalTurnWins (bEdges n dr) k (locSet n XL ∪ Xfar) (locSet n YL)) :
    hStalTurnWins (bEdges (n - sh) dr) k (shiftMap sh flip hsh ⁻¹' Xfar) ∅ := by
  simp only [shiftOkB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at hok
  obtain ⟨⟨⟨hsh1, hXL⟩, hYL⟩, hcorner⟩ := hok
  have hXY : Disjoint (locSet n XL ∪ Xfar) (locSet n YL) := by
    refine Set.disjoint_left.mpr fun w hwX hwY ↦ hwX.elim (fun hwL ↦ (hXL _ hwL).2 hwY)
      (fun hwf ↦ by have := hfar w hwf; have := hYL _ hwY; omega)
  exact (hSimulation_pullback (shiftMap sh flip hsh) (shiftMap_injective hsh) k).2
    (X' := shiftMap sh flip hsh ⁻¹' Xfar) (Y' := ∅)
    (Set.disjoint_empty _) hXY
    (fun u' hu' hm ↦ by
      rcases hm with (hL | hf) | hy
      · have := (hXL _ hL).1; simp [shiftMap] at this
      · exact hu' (Or.inl (show u' ∈ shiftMap sh flip hsh ⁻¹' Xfar from hf))
      · have := hYL _ hy; simp [shiftMap] at this)
    (fun e' (he' : e' ∈ bEdges (n - sh) dr) hd' ↦ by
      rcases he' with ⟨v', hv'0, hv'dr, rfl⟩
      let v := shiftMap sh flip hsh v'
      refine ⟨(gridGraph n).closedNeighborSet v,
        ⟨v, fun h ↦ by dsimp only [v, shiftMap] at h; omega,
          hv'dr.imp_right fun hlt ↦ by dsimp only [v, shiftMap]; omega, rfl⟩, ?_, ?_⟩
      · refine Set.disjoint_left.mpr fun w hw hx ↦ ?_
        simp only [mem_gridClosedNbh, v, shiftMap] at hw
        by_cases hge : sh ≤ w.2.val
        · rcases hx with hL | hf
          · have := (hXL _ hL).1; omega
          · let w' : Fin 2 × Fin (n - sh) :=
              (if flip then ⟨1 - w.1.val, by have := w.1.isLt; omega⟩ else w.1,
               ⟨w.2.val - sh, by have := w.2.isLt; omega⟩)
            have hfw' : shiftMap sh flip hsh w' = w := by
              ext
              · dsimp only [w', shiftMap]; have := w.1.isLt; cases flip <;> dsimp; omega
              · dsimp only [w', shiftMap]; omega
            have hw'N : w' ∈ (gridGraph (n - sh)).closedNeighborSet v' := by
              rw [mem_gridClosedNbh]
              dsimp only [w']
              have := w.1.isLt; have := v'.1.isLt; have := w.2.isLt; have := v'.2.isLt
              cases flip <;> dsimp at hw ⊢ <;> omega
            have hmem_pre : w' ∈ shiftMap sh flip hsh ⁻¹' Xfar := by
              rw [Set.mem_preimage, hfw']; exact hf
            exact Set.disjoint_left.mp hd' hw'N hmem_pre
        · have hv'c : v'.2.val = 0 := by
            have := v'.2.isLt; have := w.2.isLt
            cases flip <;> dsimp at hw <;> omega
          have hwc : w.2.val = sh - 1 := by
            have := v'.2.isLt; have := w.2.isLt
            cases flip <;> dsimp at hw <;> omega
          have hwr : w.1.val = (if flip then 0 else 1) := by
            have := w.1.isLt; have := v'.1.isLt
            cases flip <;> dsimp at hw ⊢ <;> omega
          have hwY : w ∈ locSet n YL := by
            cases flip <;> simp_all [locSet]
          exact hXY.le_bot ⟨hx, hwY⟩
      · rintro w ⟨hwN, hwY⟩
        simp only [mem_gridClosedNbh, v, shiftMap] at hwN
        have hge : sh ≤ w.2.val := by
          by_contra hlt
          have hv'c : v'.2.val = 0 := by
            have := v'.2.isLt; have := w.2.isLt
            cases flip <;> dsimp at hwN <;> omega
          have hwc : w.2.val = sh - 1 := by
            have := v'.2.isLt; have := w.2.isLt
            cases flip <;> dsimp at hwN <;> omega
          have hwr : w.1.val = (if flip then 0 else 1) := by
            have := w.1.isLt; have := v'.1.isLt
            cases flip <;> dsimp at hwN ⊢ <;> omega
          exact hwY (by cases flip <;> simp_all [locSet])
        let w' : Fin 2 × Fin (n - sh) :=
          (if flip then ⟨1 - w.1.val, by have := w.1.isLt; omega⟩ else w.1,
           ⟨w.2.val - sh, by have := w.2.isLt; omega⟩)
        refine ⟨w', ⟨?_, Set.notMem_empty _⟩, ?_⟩
        · rw [mem_gridClosedNbh]
          dsimp only [w']
          have := w.1.isLt; have := v'.1.isLt; have := w.2.isLt; have := v'.2.isLt
          cases flip <;> dsimp at hwN ⊢ <;> omega
        · ext
          · dsimp only [w', shiftMap]; have := w.1.isLt; cases flip <;> dsimp; omega
          · dsimp only [w', shiftMap]; omega)
    hwin

private lemma uEdges_shift_pullback {n k sh : ℕ} (hsh : sh ≤ n)
    {X Y : Set (Fin 2 × Fin n)} (hXY : Disjoint X Y)
    (hX_lt : ∀ x ∈ X, x.2.val < sh) (hY_lt : ∀ y ∈ Y, y.2.val < sh)
    (hwin : hStalTurnWins (bEdges n false) k X Y) :
    hStalTurnWins (uEdges (n - sh)) k ∅ ∅ :=
  (hSimulation_pullback (shiftMap sh false hsh) (shiftMap_injective hsh) k).2
    (X' := ∅) (Y' := ∅) (Set.disjoint_empty _) hXY
    (fun u' _ hm ↦ by
      rcases hm with hx | hy
      · have := hX_lt _ hx; simp [shiftMap] at this
      · have := hY_lt _ hy; simp [shiftMap] at this)
    (fun e' (he' : e' ∈ uEdges (n - sh)) _ ↦ by
      rcases he' with ⟨v', hv'0, rfl⟩
      let v := shiftMap sh false hsh v'
      refine ⟨(gridGraph n).closedNeighborSet v,
        ⟨v, fun h ↦ by dsimp only [v, shiftMap] at h; omega, Or.inl rfl, rfl⟩,
        Set.disjoint_left.mpr fun w hw hx ↦ ?_, fun w ⟨hwN, _⟩ ↦ ?_⟩
      · have := hX_lt w hx; simp only [mem_gridClosedNbh, v, shiftMap] at hw; omega
      · simp only [mem_gridClosedNbh, v, shiftMap] at hwN
        have hw_sh : sh ≤ w.2.val := by
          rcases hwN with h | ⟨_, h | h⟩ <;> omega
        refine ⟨(w.1, ⟨w.2.val - sh, by have := w.2.isLt; omega⟩),
          ⟨by rw [mem_gridClosedNbh]; dsimp at hwN ⊢; omega, Set.notMem_empty _⟩, ?_⟩
        ext
        · simp [shiftMap]
        · dsimp only [shiftMap]; omega)
    hwin

/-- Unified 1-column swap peeling for `d = (0, 0)` (`flip = false`) and `d = (1, 0)`
(`flip = true`). -/
private lemma peel_col0 {n k : ℕ} {dr : Bool} (flip : Bool) (hn : 3 ≤ n)
    (hdr : dr = false ∨ 4 ≤ n) {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 3 ≤ z.2.val)
    (hwin : hStalTurnWins (bEdges n dr) k
      (locSet n [(if flip then 1 else 0, 0)] ∪ Xfar) (locSet n [(1, 1)])) :
    hDomWins (bEdges (n - 1) dr) k (shiftMap 1 flip (by omega) ⁻¹' Xfar)
      (locSet (n - 1) [(1, 1)]) := by
  let rs := if flip then 0 else 1
  have hrs : rs < 2 := by cases flip <;> decide
  have hnotDom : ¬ hDom (bEdges n dr) (locSet n [(if flip then 1 else 0, 0)] ∪ Xfar) :=
    not_hDom_of_unhitB (rv := rs) (cv := 1) (C := 3) (by omega)
      (hdr.imp_right (by omega)) hfar (by cases flip <;> decide)
  have hs2_un : gPt rs 2 hrs (by omega) ∉
      (locSet n [(if flip then 1 else 0, 0)] ∪ Xfar) ∪ locSet n [(1, 1)] := by
    rintro ((hL | hf) | hY)
    · dsimp only [rs] at hL; cases flip <;> simp [locSet, gPt] at hL
    · have := hfar _ hf; dsimp only [gPt] at this; omega
    · dsimp only [rs] at hY; cases flip <;> simp [locSet, gPt] at hY
  have hD_step : hDomWins (bEdges n dr) k (locSet n [(if flip then 1 else 0, 0)] ∪ Xfar)
      (insert (gPt rs 2 hrs (by omega)) (locSet n [(1, 1)])) :=
    hwin.elim (fun h ↦ absurd h hnotDom) fun ⟨_, _, hl⟩ ↦ hl _ hs2_un
  let sw : Fin 2 × Fin (n - 1) → Fin 2 × Fin n := fun u' ↦
    if u'.1.val = rs ∧ u'.2.val = 0 then gPt rs 0 hrs (by omega)
    else shiftMap 1 flip (by omega) u'
  have hsw_inj : Function.Injective sw := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ h
    dsimp only [sw, rs] at h
    cases flip
    · dsimp at h
      split_ifs at h with h1 h2 h2 <;>
        simp only [shiftMap, Bool.false_eq_true, ↓reduceIte, gPt, Prod.mk.injEq,
          Fin.ext_iff] at h <;>
        first | (exfalso; omega) | (ext <;> dsimp <;> omega)
    · dsimp at h
      split_ifs at h with h1 h2 h2 <;>
        simp only [shiftMap, ↓reduceIte, gPt, Prod.mk.injEq, Fin.ext_iff] at h <;>
        first | (exfalso; omega) | (ext <;> dsimp <;> omega)
  refine (hSimulation_pullback sw hsw_inj k).1
    (X' := shiftMap 1 flip (by omega) ⁻¹' Xfar) (Y' := locSet (n - 1) [(1, 1)])
    (Set.disjoint_left.mpr fun u' hX' hY' ↦ by
      have := hfar _ hX'
      dsimp only [Set.mem_preimage, shiftMap, locSet] at this hY'
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hY'
      omega)
    (Set.disjoint_left.mpr fun w hwX hwY ↦ by
      rcases hwY with rfl | hY1
      · rcases hwX with hL | hf
        · dsimp only [rs] at hL; cases flip <;> simp [locSet, gPt] at hL
        · have := hfar _ hf; dsimp only [gPt] at this; omega
      · rcases hwX with hL | hf
        · dsimp only [locSet] at hL hY1
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hL hY1
          cases flip <;> dsimp at hL <;> omega
        · have := hfar _ hf
          dsimp only [locSet] at hY1
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hY1
          omega)
    (fun u' hu' hm ↦ ?_) (fun e' (he' : e' ∈ bEdges (n - 1) dr) hd' ↦ ?_) hD_step
  · by_cases hc0 : u'.1.val = rs ∧ u'.2.val = 0
    · dsimp only [sw] at hm; rw [ite_eq_left hc0] at hm
      rcases hm with (hL | hf) | heq | hY1
      · dsimp only [rs] at hL; cases flip <;> simp [locSet, gPt] at hL
      · have := hfar _ hf; dsimp only [gPt] at this; omega
      · simp [gPt] at heq
      · simp [locSet, gPt] at hY1
    · dsimp only [sw] at hm; rw [ite_eq_right hc0] at hm
      rcases hm with (hL | hf) | heq | hY1
      · cases flip <;> simp [locSet, shiftMap] at hL
      · exact hu' (Or.inl (by change shiftMap 1 flip (by omega) u' ∈ Xfar at hf; exact hf))
      · exact hu' (Or.inr (by
          have := u'.1.isLt
          dsimp only [rs, locSet, shiftMap, gPt] at heq ⊢
          simp only [Prod.mk.injEq, Fin.ext_iff, Set.mem_ofPred_eq, List.mem_cons,
            List.not_mem_nil, or_false] at heq ⊢
          cases flip <;> dsimp at heq <;> omega))
      · exfalso
        have := u'.1.isLt
        dsimp only [rs, locSet, shiftMap] at hY1 hc0
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hY1
        cases flip <;> dsimp at hY1 hc0 <;> omega
  · rcases he' with ⟨v', hv'0, hv'dr, rfl⟩
    let v := shiftMap 1 flip (by omega) v'
    refine ⟨(gridGraph n).closedNeighborSet v, ⟨v, fun h ↦ by simp [v, shiftMap] at h,
      hv'dr.imp_right fun hlt ↦ by dsimp only [v, shiftMap]; omega, rfl⟩, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun w hwN hwX ↦ ?_
      simp only [mem_gridClosedNbh, v, shiftMap] at hwN
      rcases hwX with hL | hf
      · have := v'.1.isLt
        dsimp only [locSet] at hL
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hL
        cases flip <;> dsimp at hwN hL <;> omega
      · have h3 := hfar w hf
        let w' : Fin 2 × Fin (n - 1) :=
          (if flip then ⟨1 - w.1.val, by have := w.1.isLt; omega⟩ else w.1,
           ⟨w.2.val - 1, by have := w.2.isLt; omega⟩)
        have hfw' : shiftMap 1 flip (by omega) w' = w := by
          ext
          · dsimp only [w', shiftMap]; have := w.1.isLt; cases flip <;> dsimp; omega
          · dsimp only [w', shiftMap]; omega
        have hw'N : w' ∈ (gridGraph (n - 1)).closedNeighborSet v' := by
          rw [mem_gridClosedNbh]
          dsimp only [w']
          have := w.1.isLt; have := v'.1.isLt
          cases flip <;> dsimp at hwN ⊢ <;> omega
        have hmem_pre : w' ∈ shiftMap 1 flip (by omega) ⁻¹' Xfar := by
          rw [Set.mem_preimage, hfw']; exact hf
        exact Set.disjoint_left.mp hd' hw'N hmem_pre
    · rintro w ⟨hwN, hwY⟩
      simp only [mem_gridClosedNbh, v, shiftMap] at hwN
      simp only [Set.mem_insert_iff, not_or] at hwY
      by_cases hrc0 : w.1.val = rs ∧ w.2.val = 0
      · refine ⟨gPt rs 0 hrs (by omega), ⟨?_, ?_⟩, ?_⟩
        · rw [mem_gridClosedNbh]
          dsimp only [gPt, rs] at hrc0 ⊢
          have := v'.1.isLt
          cases flip <;> dsimp at hrc0 hwN ⊢ <;> omega
        · simp [locSet, gPt]
        · ext <;> simp [sw, gPt, hrc0]
      · have hpos : 1 ≤ w.2.val := by
          dsimp only [rs] at hrc0
          have := w.1.isLt; have := v'.1.isLt
          cases flip <;> dsimp at hrc0 hwN <;> omega
        have hnot11 : ¬(w.1.val = 1 ∧ w.2.val = 1) := fun h ↦ hwY.2 (by simp [locSet, h])
        have hnots2 : ¬(w.1.val = rs ∧ w.2.val = 2) := fun h ↦
          hwY.1 (by ext <;> simp [gPt, h])
        let w' : Fin 2 × Fin (n - 1) :=
          (if flip then ⟨1 - w.1.val, by have := w.1.isLt; omega⟩ else w.1,
           ⟨w.2.val - 1, by have := w.2.isLt; omega⟩)
        refine ⟨w', ⟨?_, ?_⟩, ?_⟩
        · rw [mem_gridClosedNbh]
          dsimp only [w']
          have := w.1.isLt; have := v'.1.isLt
          cases flip <;> dsimp at hwN ⊢ <;> omega
        · dsimp only [locSet, w', rs] at hnots2 ⊢
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq]
          have := w.1.isLt
          cases flip <;> dsimp at hnots2 ⊢ <;> omega
        · have hw1 := w.1.isLt
          have hnot_sw : ¬(w'.1.val = rs ∧ w'.2.val = 0) := by
            dsimp only [w', rs]; cases flip <;> dsimp <;> omega
          dsimp only [sw]; rw [ite_eq_right hnot_sw]
          ext
          · dsimp only [shiftMap, w']; cases flip <;> dsimp; omega
          · dsimp only [shiftMap, w']; omega

private lemma peel_01 {n k : ℕ} {dr : Bool} (hn : 2 ≤ n) (hdr : dr = false ∨ 2 ≤ n)
    {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 2 ≤ z.2.val)
    (hwin : hStalTurnWins (bEdges n dr) k (locSet n [(0, 1)] ∪ Xfar) (locSet n [(1, 1)])) :
    ∃ k', k = k' + 1 ∧
      hStalTurnWins (bEdges (n - 2) dr) k' (shiftMap 2 false (by omega) ⁻¹' Xfar) ∅ := by
  cases k with
  | zero =>
    exact absurd hwin (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 0) (C := 2)
      (by omega) (hdr.imp_right (by omega)) hfar (by decide))
  | succ k' =>
    have hf1 := locSet_force (rv := 1) (cv := 0) (rs := 0) (cs := 0) (rd := 1) (cd := 0) (C := 2)
      ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hwin
    exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf1⟩

private lemma peel_c2 {n k : ℕ} {dr : Bool} (flip : Bool) (hn : 3 ≤ n) (hdr : dr = false ∨ 3 ≤ n)
    {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 3 ≤ z.2.val)
    (hwin : hStalTurnWins (bEdges n dr) k
      (locSet n [(if flip then 1 else 0, 2)] ∪ Xfar) (locSet n [(1, 1)])) :
    ∃ k', k = k' + 2 ∧
      hStalTurnWins (bEdges (n - 3) dr) k' (shiftMap 3 flip (by omega) ⁻¹' Xfar) ∅ := by
  cases k with
  | zero =>
    exact absurd hwin (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 0) (C := 3)
      (by omega) (hdr.imp_right (by omega)) hfar (by cases flip <;> decide))
  | succ k₁ =>
    cases flip
    · have hf1 := locSet_force (rv := 1) (cv := 0) (rs := 1) (cs := 0) (rd := 0) (cd := 0)
        (C := 3) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hwin
      cases k₁ with
      | zero =>
        exact absurd hf1 (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 1) (C := 3)
          (by omega) (hdr.imp_right (by omega)) hfar (by decide))
      | succ k' =>
        have hf2 := locSet_force (rv := 1) (cv := 1) (rs := 1) (cs := 2) (rd := 0) (cd := 1)
          (C := 3) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hf1
        exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf2⟩
    · have hf1 := locSet_force (rv := 1) (cv := 0) (rs := 0) (cs := 0) (rd := 1) (cd := 0)
        (C := 3) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hwin
      cases k₁ with
      | zero =>
        exact absurd hf1 (not_stalTurn_zero_of_unhitB (rv := 0) (cv := 1) (C := 3)
          (by omega) (hdr.imp_right (by omega)) hfar (by decide))
      | succ k' =>
        have hf2 := locSet_force (rv := 0) (cv := 1) (rs := 0) (cs := 2) (rd := 0) (cd := 1)
          (C := 3) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hf1
        exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf2⟩

private lemma peel_03 {n k : ℕ} {dr : Bool} (hn : 4 ≤ n) (hdr : dr = false ∨ 4 ≤ n)
    {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 4 ≤ z.2.val)
    (hwin : hStalTurnWins (bEdges n dr) k (locSet n [(0, 3)] ∪ Xfar) (locSet n [(1, 1)])) :
    ∃ k', k = k' + 3 ∧
      hStalTurnWins (bEdges (n - 4) dr) k' (shiftMap 4 false (by omega) ⁻¹' Xfar) ∅ := by
  cases k with
  | zero =>
    exact absurd hwin (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 0) (C := 4)
      (by omega) (hdr.imp_right (by omega)) hfar (by decide))
  | succ k₁ =>
    have hf1 := locSet_force (rv := 1) (cv := 0) (rs := 1) (cs := 0) (rd := 0) (cd := 0) (C := 4)
      ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hwin
    cases k₁ with
    | zero =>
      exact absurd hf1 (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 1) (C := 4)
        (by omega) (hdr.imp_right (by omega)) hfar (by decide))
    | succ k₂ =>
      have hf2 := locSet_force (rv := 1) (cv := 1) (rs := 1) (cs := 2) (rd := 0) (cd := 1) (C := 4)
        ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hf1
      cases k₂ with
      | zero =>
        exact absurd hf2 (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 2) (C := 4)
          (by omega) (hdr.imp_right (by omega)) hfar (by decide))
      | succ k' =>
        have hf3 := locSet_force (rv := 1) (cv := 2) (rs := 1) (cs := 3) (rd := 0) (cd := 2)
          (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar (by decide) hf2
        exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf3⟩

private lemma peel_13 {n k : ℕ} {dr : Bool} (hn : 4 ≤ n) (hdr : dr = false ∨ 4 ≤ n)
    {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 4 ≤ z.2.val)
    (hwin : hStalTurnWins (bEdges n dr) k (locSet n [(1, 3)] ∪ Xfar) (locSet n [(1, 1)])) :
    ∃ k', k = k' + 3 ∧
      hStalTurnWins (bEdges (n - 4) dr) k' (shiftMap 4 true (by omega) ⁻¹' Xfar) ∅ := by
  have hnotDom := not_hDom_of_unhitB (rv := 1) (cv := 0) (C := 4)
    (by omega) (hdr.imp_right (by omega)) hfar (XL := [(1, 3)]) (by decide)
  have hs2_un : gPt 0 1 (by omega) (by omega) ∉
      (locSet n [(1, 3)] ∪ Xfar) ∪ locSet n [(1, 1)] := by
    rintro ((hL | hf) | hY)
    · simp [locSet, gPt] at hL
    · have := hfar _ hf; simp [gPt] at this
    · simp [locSet, gPt] at hY
  rcases hwin with hDX | ⟨_, _, hl⟩
  · exact absurd hDX hnotDom
  · have hD1 := hl _ hs2_un
    cases k with
    | zero => exact absurd hD1 hnotDom
    | succ k₁ =>
      rcases hD1 with hDX | ⟨_, d₂, hd₂, hnext⟩
      · exact absurd hDX hnotDom
      · rw [← locSet_cons (by omega) (by omega) [(1, 1)]] at hnext hd₂
        have ins_loc : ∀ r c : ℕ, d₂.1.val = r → d₂.2.val = c →
            insert d₂ (locSet n [(1, 3)] ∪ Xfar) = locSet n [(r, c), (1, 3)] ∪ Xfar := by
          intro r c hr hc
          have hr' : r < 2 := hr ▸ d₂.1.isLt
          have hc' : c < n := hc ▸ d₂.2.isLt
          have hd_eq : d₂ = gPt r c hr' hc' := by ext <;> simp [gPt, hr, hc]
          rw [hd_eq, locSet_cons hr' hc', Set.insert_union]
        by_cases hd2_00 : (d₂.1.val, d₂.2.val) = (0, 0)
        · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_00
          rw [ins_loc 0 0 hr hc] at hnext
          cases k₁ with
          | zero =>
            exact absurd hnext (not_stalTurn_zero_of_unhitB (rv := 1) (cv := 1) (C := 4)
              (by omega) (hdr.imp_right (by omega)) hfar (by decide))
          | succ k₂ =>
            have hf2 := locSet_force (rv := 1) (cv := 1) (rs := 1) (cs := 2) (rd := 1) (cd := 0)
              (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
              (by decide) hnext
            cases k₂ with
            | zero =>
              exact absurd hf2 (not_stalTurn_zero_of_unhitB (rv := 0) (cv := 2) (C := 4)
                (by omega) (hdr.imp_right (by omega)) hfar (by decide))
            | succ k' =>
              have hf3 := locSet_force (rv := 0) (cv := 2) (rs := 0) (cs := 3) (rd := 0) (cd := 2)
                (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
                (by decide) hf2
              exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf3⟩
        · by_cases hd2_10 : (d₂.1.val, d₂.2.val) = (1, 0)
          · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_10
            rw [ins_loc 1 0 hr hc] at hnext
            cases k₁ with
            | zero =>
              exact absurd hnext (not_stalTurn_zero_of_unhitB (rv := 0) (cv := 1) (C := 4)
                (by omega) (hdr.imp_right (by omega)) hfar (by decide))
            | succ k₂ =>
              have hf2 := locSet_force (rv := 0) (cv := 1) (rs := 0) (cs := 2) (rd := 0) (cd := 0)
                (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
                (by decide) hnext
              cases k₂ with
              | zero =>
                exact absurd hf2 (not_stalTurn_zero_of_unhitB (rv := 0) (cv := 2) (C := 4)
                  (by omega) (hdr.imp_right (by omega)) hfar (by decide))
              | succ k' =>
                have hf3 := locSet_force (rv := 0) (cv := 2) (rs := 0) (cs := 3) (rd := 1) (cd := 2)
                  (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
                  (by decide) hf2
                exact ⟨k', rfl, locSet_shift_pullback (by omega) hfar (by decide) hf3⟩
          · exfalso
            by_cases hd2_02 : (d₂.1.val, d₂.2.val) = (0, 2)
            · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_02
              rw [ins_loc 0 2 hr hc] at hnext
              exact locSet_double_threat k₁
                (r₁ := 1) (c₁ := 0) (r₂ := 1) (c₂ := 1) (rs := 1) (cs := 0)
                (ru₁ := 0) (cu₁ := 0) (ru₂ := 1) (cu₂ := 2) (C := 4)
                ⟨by omega, by omega, by omega, by omega, by omega⟩
                (hdr.imp_right fun _ ↦ ⟨by omega, by omega⟩) hfar (by decide) hnext
            · have hd2_col : 2 ≤ d₂.2.val ∧ (d₂.1.val, d₂.2.val) ≠ (0, 2) := by
                have hr := d₂.1.isLt
                have hnotY : (d₂.1.val, d₂.2.val) ∉ [(0, 1), (1, 1)] :=
                  fun hm ↦ hd₂ (Or.inr hm)
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
                  at hnotY hd2_00 hd2_10
                exact ⟨by omega, hd2_02⟩
              have hmono := (hNoSkip (bEdges n dr) k₁).2.2
                (show insert d₂ (locSet n [(1, 3)] ∪ Xfar) ⊆
                  locSet n [(1, 3)] ∪ insert d₂ Xfar by simp [Set.union_insert])
                Set.Subset.rfl hnext
              exact not_hStalTurnWins_of_double_threat (E := bEdges n dr) k₁
                (e₁ := (gridGraph n).closedNeighborSet (gPt 1 0))
                (e₂ := (gridGraph n).closedNeighborSet (gPt 0 1))
                ⟨gPt 1 0 (by omega) (by omega), by simp [gPt],
                  hdr.imp_right (by simp [gPt]; omega), rfl⟩
                ⟨gPt 0 1 (by omega) (by omega), by simp [gPt],
                  hdr.imp_right (by simp [gPt]; omega), rfl⟩
                (Set.disjoint_left.mpr fun w hwN hwX ↦ by
                  rw [mem_gridClosedNbh] at hwN
                  rcases hwX with hL | hd | hf
                  · simp [locSet] at hL; simp [hL.1, hL.2, gPt] at hwN
                  · subst hd; simp [gPt] at hwN; omega
                  · have := hfar _ hf; simp [gPt] at hwN; omega)
                (Set.disjoint_left.mpr fun w hwN hwX ↦ by
                  rw [mem_gridClosedNbh] at hwN
                  rcases hwX with hL | hd | hf
                  · simp [locSet] at hL; simp [hL.1, hL.2, gPt] at hwN
                  · subst hd; simp [gPt] at hwN
                    exact hd2_col.2 (Prod.ext (by omega) (by omega))
                  · have := hfar _ hf; simp [gPt] at hwN; omega)
                (s := gPt 0 0 (by omega) (by omega))
                (u₁ := gPt 1 0 (by omega) (by omega))
                (u₂ := gPt 0 2 (by omega) (by omega))
                (by rintro ((hL | hs | hf) | hY)
                    · simp [locSet, gPt] at hL
                    · have h0 := congrArg (fun x ↦ x.2.val) hs; simp [gPt] at h0; omega
                    · have := hfar _ hf; simp [gPt] at this
                    · simp [locSet, gPt] at hY)
                (by rintro ((hL | hs | hf) | hY)
                    · simp [locSet, gPt] at hL
                    · have h0 := congrArg (fun x ↦ x.2.val) hs; simp [gPt] at h0; omega
                    · have := hfar _ hf; simp [gPt] at this
                    · simp [locSet, gPt] at hY)
                (by rintro ((hL | hs | hf) | hY)
                    · simp [locSet, gPt] at hL
                    · have h0 : (d₂.1.val, d₂.2.val) = (0, 2) :=
                        Prod.ext (congrArg (fun x ↦ x.1.val) hs).symm
                          (congrArg (fun x ↦ x.2.val) hs).symm
                      exact hd2_col.2 h0
                    · have := hfar _ hf; simp [gPt] at this
                    · simp [locSet, gPt] at hY)
                (by simp [gPt]) (by simp [gPt, Fin.ext_iff])
                (by simp [gPt, Fin.ext_iff])
                (Set.ext fun u ↦ by
                  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                    mem_gridClosedNbh, locSet, gPt, Set.mem_ofPred_eq, List.mem_cons,
                    List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
                  have := u.1.isLt; omega)
                (Set.ext fun u ↦ by
                  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                    mem_gridClosedNbh, locSet, gPt, Set.mem_ofPred_eq, List.mem_cons,
                    List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
                  have := u.1.isLt; omega) hmono

private lemma peel_ge4 {n k : ℕ} {dr : Bool} (hn : 4 ≤ n) (hdr : dr = false ∨ 4 ≤ n)
    {Xfar : Set (Fin 2 × Fin n)} (hfar : ∀ z ∈ Xfar, 4 ≤ z.2.val) :
    ¬ hStalTurnWins (bEdges n dr) k Xfar (locSet n [(1, 1)]) := by
  intro hwin
  rw [← Set.empty_union Xfar, ← locSet_nil n] at hwin
  have hnotDom := not_hDom_of_unhitB (rv := 1) (cv := 0) (C := 4)
    (by omega) (hdr.imp_right (by omega)) hfar (XL := []) (by decide)
  have hs2_un : gPt 0 1 (by omega) (by omega) ∉
      (locSet n [] ∪ Xfar) ∪ locSet n [(1, 1)] := by
    rintro ((hL | hf) | hY)
    · simp [locSet] at hL
    · have := hfar _ hf; dsimp only [gPt] at this; omega
    · simp [locSet, gPt] at hY
  rcases hwin with hDX | ⟨_, _, hl⟩
  · exact hnotDom hDX
  · have hD1 := hl _ hs2_un
    cases k with
    | zero => exact hnotDom hD1
    | succ k₁ =>
      rcases hD1 with hDX | ⟨_, d₂, hd₂, hnext⟩
      · exact hnotDom hDX
      · rw [← locSet_cons (by omega) (by omega) [(1, 1)]] at hnext hd₂
        have ins_loc : ∀ r c : ℕ, d₂.1.val = r → d₂.2.val = c →
            insert d₂ (locSet n [] ∪ Xfar) = locSet n [(r, c)] ∪ Xfar := by
          intro r c hr hc
          have hr' : r < 2 := hr ▸ d₂.1.isLt
          have hc' : c < n := hc ▸ d₂.2.isLt
          have hd_eq : d₂ = gPt r c hr' hc' := by ext <;> simp [gPt, hr, hc]
          rw [hd_eq, locSet_cons hr' hc', Set.insert_union]
        by_cases hd2_00 : (d₂.1.val, d₂.2.val) = (0, 0)
        · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_00
          rw [ins_loc 0 0 hr hc] at hnext
          cases k₁ with
          | zero =>
            exact not_stalTurn_zero_of_unhitB (rv := 1) (cv := 1) (C := 4)
              (by omega) (hdr.imp_right (by omega)) hfar (by decide) hnext
          | succ k₂ =>
            have hf2 := locSet_force (rv := 1) (cv := 1) (rs := 1) (cs := 2) (rd := 1) (cd := 0)
              (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
              (by decide) hnext
            exact locSet_double_threat k₂
              (r₁ := 0) (c₁ := 2) (r₂ := 1) (c₂ := 2) (rs := 0) (cs := 2)
              (ru₁ := 0) (cu₁ := 3) (ru₂ := 1) (cu₂ := 3) (C := 4)
              ⟨by omega, by omega, by omega, by omega, by omega⟩
              (hdr.imp_right fun _ ↦ ⟨by omega, by omega⟩) hfar (by decide) hf2
        · by_cases hd2_10 : (d₂.1.val, d₂.2.val) = (1, 0)
          · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_10
            rw [ins_loc 1 0 hr hc] at hnext
            cases k₁ with
            | zero =>
              exact not_stalTurn_zero_of_unhitB (rv := 0) (cv := 1) (C := 4)
                (by omega) (hdr.imp_right (by omega)) hfar (by decide) hnext
            | succ k₂ =>
              have hf2 := locSet_force (rv := 0) (cv := 1) (rs := 0) (cs := 2) (rd := 0) (cd := 0)
                (C := 4) ⟨by omega, by omega, by omega⟩ (hdr.imp_right (by omega)) hfar
                (by decide) hnext
              exact locSet_double_threat k₂
                (r₁ := 0) (c₁ := 2) (r₂ := 1) (c₂ := 2) (rs := 1) (cs := 2)
                (ru₁ := 0) (cu₁ := 3) (ru₂ := 1) (cu₂ := 3) (C := 4)
                ⟨by omega, by omega, by omega, by omega, by omega⟩
                (hdr.imp_right fun _ ↦ ⟨by omega, by omega⟩) hfar (by decide) hf2
          · by_cases hd2_02 : (d₂.1.val, d₂.2.val) = (0, 2)
            · obtain ⟨hr, hc⟩ := Prod.mk.inj hd2_02
              rw [ins_loc 0 2 hr hc] at hnext
              exact locSet_double_threat k₁
                (r₁ := 1) (c₁ := 0) (r₂ := 1) (c₂ := 1) (rs := 1) (cs := 0)
                (ru₁ := 0) (cu₁ := 0) (ru₂ := 1) (cu₂ := 2) (C := 4)
                ⟨by omega, by omega, by omega, by omega, by omega⟩
                (hdr.imp_right fun _ ↦ ⟨by omega, by omega⟩) hfar (by decide) hnext
            · have hd2_col : 2 ≤ d₂.2.val ∧ (d₂.1.val, d₂.2.val) ≠ (0, 2) := by
                have hr := d₂.1.isLt
                have hnotY : (d₂.1.val, d₂.2.val) ∉ [(0, 1), (1, 1)] :=
                  fun hm ↦ hd₂ (Or.inr hm)
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
                  at hnotY hd2_00 hd2_10
                exact ⟨by omega, hd2_02⟩
              exact not_hStalTurnWins_of_double_threat (E := bEdges n dr) k₁
                (e₁ := (gridGraph n).closedNeighborSet (gPt 1 0))
                (e₂ := (gridGraph n).closedNeighborSet (gPt 0 1))
                ⟨gPt 1 0 (by omega) (by omega), fun h ↦ by simp [gPt] at h,
                  hdr.imp_right (by dsimp only [gPt]; omega), rfl⟩
                ⟨gPt 0 1 (by omega) (by omega), fun h ↦ by simp [gPt] at h,
                  hdr.imp_right (by dsimp only [gPt]; omega), rfl⟩
                (Set.disjoint_left.mpr fun w hwN hwX ↦ by
                  rw [mem_gridClosedNbh] at hwN
                  rcases hwX with hd | hL | hf
                  · subst hd; dsimp only [gPt] at hwN; omega
                  · simp [locSet] at hL
                  · have := hfar _ hf; dsimp only [gPt] at hwN; omega)
                (Set.disjoint_left.mpr fun w hwN hwX ↦ by
                  rw [mem_gridClosedNbh] at hwN
                  rcases hwX with hd | hL | hf
                  · subst hd; dsimp only [gPt] at hwN
                    exact hd2_col.2 (Prod.ext (by omega) (by omega))
                  · simp [locSet] at hL
                  · have := hfar _ hf; dsimp only [gPt] at hwN; omega)
                (s := gPt 0 0 (by omega) (by omega))
                (u₁ := gPt 1 0 (by omega) (by omega))
                (u₂ := gPt 0 2 (by omega) (by omega))
                (by rintro ((hs | hL | hf) | hY)
                    · have h0 := congrArg (fun x ↦ x.2.val) hs; dsimp only [gPt] at h0; omega
                    · simp [locSet] at hL
                    · have := hfar _ hf; dsimp only [gPt] at this; omega
                    · simp [locSet, gPt] at hY)
                (by rintro ((hs | hL | hf) | hY)
                    · have h0 := congrArg (fun x ↦ x.2.val) hs; dsimp only [gPt] at h0; omega
                    · simp [locSet] at hL
                    · have := hfar _ hf; dsimp only [gPt] at this; omega
                    · simp [locSet, gPt] at hY)
                (by rintro ((hs | hL | hf) | hY)
                    · have h0 : (d₂.1.val, d₂.2.val) = (0, 2) :=
                        Prod.ext (congrArg (fun x ↦ x.1.val) hs).symm
                          (congrArg (fun x ↦ x.2.val) hs).symm
                      exact hd2_col.2 h0
                    · simp [locSet] at hL
                    · have := hfar _ hf; dsimp only [gPt] at this; omega
                    · simp [locSet, gPt] at hY)
                (by simp [gPt]) (by simp [gPt, Fin.ext_iff])
                (by simp [gPt, Fin.ext_iff])
                (Set.ext fun u ↦ by
                  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                    mem_gridClosedNbh, locSet, gPt, Set.mem_ofPred_eq, List.mem_cons,
                    List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
                  have := u.1.isLt; omega)
                (Set.ext fun u ↦ by
                  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                    mem_gridClosedNbh, locSet, gPt, Set.mem_ofPred_eq, List.mem_cons,
                    List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
                  have := u.1.isLt; omega) hnext

/-- Exact S-game lower bound on `bEdges n dr`: `¬ hStalTurnWins (bEdges n false) (n - 1) ∅ ∅`
for `1 ≤ n`, and `¬ hStalTurnWins (bEdges n true) (n - 2) ∅ ∅` for `2 ≤ n`. -/
private theorem not_stalTurnWins_bEdges (dr : Bool) (n : ℕ) :
    ((if dr then 2 ≤ n else 1 ≤ n) →
      ¬ hStalTurnWins (bEdges n dr) (n - if dr then 2 else 1) ∅ ∅) ∧
    ((if dr then 3 ≤ n else 2 ≤ n) →
      ¬ hDomWins (bEdges n dr) (n - if dr then 2 else 1) ∅ (locSet n [(1, 1)])) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h2 : (if dr then 3 ≤ n else 2 ≤ n) →
        ¬ hDomWins (bEdges n dr) (n - if dr then 2 else 1) ∅ (locSet n [(1, 1)]) := by
      intro hn_min hD
      have hn2 : 2 ≤ n := by
        cases dr
        · exact hn_min
        · simp at hn_min; omega
      have hdr1 : dr = false ∨ 1 + 1 < n := by
        cases dr
        · exact Or.inl rfl
        · simp at hn_min; exact Or.inr (by omega)
      have hnotDom0 : ¬ hDom (bEdges n dr) ∅ := fun h ↦ by
        have hdr10 : dr = false ∨ 0 + 1 < n := by
          cases dr
          · exact Or.inl rfl
          · simp at hn_min; exact Or.inr (by omega)
        obtain ⟨_, _, hw⟩ := h _ ⟨gPt 1 0, by simp [gPt], hdr10, rfl⟩
        exact hw
      have hk_pos : ∃ m, n - (if dr then 2 else 1) = m + 1 :=
        ⟨n - (if dr then 2 else 1) - 1, by cases dr <;> simp_all <;> omega⟩
      obtain ⟨m, hm⟩ := hk_pos; rw [hm] at hD
      rcases hD with hDX | ⟨_, d₁, hd₁, hnext⟩
      · exact hnotDom0 hDX
      · by_cases hn_base : if dr then n = 3 else n = 2
        · have hm0 : m = 0 := by cases dr <;> simp_all
          rw [hm0] at hnext
          have hd1_in : hDom (bEdges n dr) {d₁} := by
            simpa using (hnext.elim id fun ⟨_, ⟨s, hs⟩, hl⟩ ↦ hl s hs)
          have he10 : (gridGraph n).closedNeighborSet (gPt 1 0) ∈ bEdges n dr :=
            ⟨gPt 1 0, by simp [gPt], by cases dr <;> simp_all [gPt], rfl⟩
          have he01 : (gridGraph n).closedNeighborSet (gPt 0 1) ∈ bEdges n dr :=
            ⟨gPt 0 1, by simp [gPt], hdr1, rfl⟩
          have he11 : (gridGraph n).closedNeighborSet (gPt 1 1) ∈ bEdges n dr :=
            ⟨gPt 1 1, by simp [gPt], hdr1, rfl⟩
          obtain ⟨w1, hN10, hw1⟩ := hd1_in _ he10
          obtain ⟨w2, hN01, hw2⟩ := hd1_in _ he01
          obtain ⟨w3, hN11, hw3⟩ := hd1_in _ he11
          rw [Set.mem_singleton_iff] at hw1 hw2 hw3
          subst hw1; rw [hw2] at hN01; rw [hw3] at hN11
          rw [mem_gridClosedNbh] at hN10 hN01 hN11
          have hd1_not11 : ¬(w1.1.val = 1 ∧ w1.2.val = 1) := fun h ↦ by
            apply hd₁; right; simp [locSet, h]
          have := w1.1.isLt; simp [gPt] at hN10 hN01 hN11; omega
        · have hn_big : if dr then 4 ≤ n else 3 ≤ n := by cases dr <;> simp_all <;> omega
          have hn3 : 3 ≤ n := by cases dr <;> simp_all
          have hdr4 : dr = false ∨ 4 ≤ n := by cases dr <;> simp_all
          have hr1 := d₁.1.isLt
          by_cases hc4 : 4 ≤ d₁.2.val
          · have hn4 : 4 ≤ n := by have := d₁.2.isLt; omega
            have hfar_d : ∀ z ∈ ({d₁} : Set (Fin 2 × Fin n)), 4 ≤ z.2.val := by simp [hc4]
            rw [← Set.singleton_union, Set.union_empty] at hnext
            exact peel_ge4 hn4 hdr4 hfar_d hnext
          · have ins_one : ∀ r c : ℕ, d₁.1.val = r → d₁.2.val = c →
                insert d₁ (∅ : Set (Fin 2 × Fin n)) = locSet n [(r, c)] ∪ ∅ := by
              intro r c hr hc
              have hr' : r < 2 := hr ▸ d₁.1.isLt
              have hc' : c < n := hc ▸ d₁.2.isLt
              have hd_eq : d₁ = gPt r c hr' hc' := by ext <;> simp [gPt, hr, hc]
              rw [hd_eq, Set.union_empty, locSet_cons hr' hc', locSet_nil]
            rcases (by omega : d₁.2.val = 0 ∨ d₁.2.val = 1 ∨ d₁.2.val = 2 ∨ d₁.2.val = 3) with
              hc | hc | hc | hc
            · rcases (by omega : d₁.1.val = 0 ∨ d₁.1.val = 1) with hr | hr
              · rw [ins_one 0 0 hr hc] at hnext
                have hsub := peel_col0 false hn3 hdr4 (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                exact (ih (n - 1) (by omega)).2 (by cases dr <;> simp_all; omega)
                  (by convert hsub using 2; cases dr <;> simp_all; omega)
              · rw [ins_one 1 0 hr hc] at hnext
                have hsub := peel_col0 true hn3 hdr4 (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                exact (ih (n - 1) (by omega)).2 (by cases dr <;> simp_all; omega)
                  (by convert hsub using 2; cases dr <;> simp_all; omega)
            · have hr0 : d₁.1.val = 0 := by
                by_contra h1; exact hd₁ (Or.inr (by simp [locSet]; omega))
              rw [ins_one 0 1 hr0 hc] at hnext
              obtain ⟨k', rfl, hsub⟩ :=
                peel_01 (by omega) (hdr4.imp_right (by omega)) (by simp) hnext
              simp only [Set.preimage_empty] at hsub
              exact (ih (n - 2) (by omega)).1 (by cases dr <;> simp_all)
                (by convert hsub using 2; cases dr <;> simp_all)
            · rcases (by omega : d₁.1.val = 0 ∨ d₁.1.val = 1) with hr | hr
              · rw [ins_one 0 2 hr hc] at hnext
                obtain ⟨k', rfl, hsub⟩ :=
                  peel_c2 false hn3 (hdr4.imp_right (by omega)) (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                by_cases hbase3 : (if dr then 2 ≤ n - 3 else 1 ≤ n - 3)
                · exact (ih (n - 3) (by omega)).1 hbase3
                    (by convert hsub using 2; cases dr <;> simp_all; omega)
                · cases dr <;> simp_all; omega
              · rw [ins_one 1 2 hr hc] at hnext
                obtain ⟨k', rfl, hsub⟩ :=
                  peel_c2 true hn3 (hdr4.imp_right (by omega)) (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                by_cases hbase3 : (if dr then 2 ≤ n - 3 else 1 ≤ n - 3)
                · exact (ih (n - 3) (by omega)).1 hbase3
                    (by convert hsub using 2; cases dr <;> simp_all; omega)
                · cases dr <;> simp_all; omega
            · have hn4 : 4 ≤ n := by have := d₁.2.isLt; omega
              rcases (by omega : d₁.1.val = 0 ∨ d₁.1.val = 1) with hr | hr
              · rw [ins_one 0 3 hr hc] at hnext
                obtain ⟨k', rfl, hsub⟩ := peel_03 hn4 hdr4 (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                by_cases hbase4 : (if dr then 2 ≤ n - 4 else 1 ≤ n - 4)
                · exact (ih (n - 4) (by omega)).1 hbase4
                    (by convert hsub using 2; cases dr <;> simp_all; omega)
                · cases dr <;> simp_all; omega
              · rw [ins_one 1 3 hr hc] at hnext
                obtain ⟨k', rfl, hsub⟩ := peel_13 hn4 hdr4 (by simp) hnext
                simp only [Set.preimage_empty] at hsub
                by_cases hbase4 : (if dr then 2 ≤ n - 4 else 1 ≤ n - 4)
                · exact (ih (n - 4) (by omega)).1 hbase4
                    (by convert hsub using 2; cases dr <;> simp_all; omega)
                · cases dr <;> simp_all; omega
    refine ⟨fun hn_s hS ↦ ?_, h2⟩
    by_cases hn_s_big : if dr then 3 ≤ n else 2 ≤ n
    · have hn2 : 2 ≤ n := by cases dr <;> simp_all
      have hnotDom0 : ¬ hDom (bEdges n dr) ∅ := fun h ↦ by
        have hdr10 : dr = false ∨ 0 + 1 < n := by cases dr <;> simp_all; omega
        obtain ⟨_, _, hw⟩ := h _ ⟨gPt 1 0, by simp [gPt], hdr10, rfl⟩
        exact hw
      rcases hS with hDX | ⟨_, _, hl⟩
      · exact hnotDom0 hDX
      · have hd11 := hl (gPt 1 1 (by omega) (by omega)) (by simp)
        have h11_eq : insert (gPt 1 1 (by omega) (by omega)) (∅ : Set (Fin 2 × Fin n)) =
            locSet n [(1, 1)] := by
          rw [locSet_cons (by omega) (by omega), locSet_nil]
        exact h2 hn_s_big (h11_eq ▸ hd11)
    · have hk0 : n - (if dr then 2 else 1) = 0 := by cases dr <;> simp_all; omega
      rw [hk0] at hS
      have hD0 : hDom (bEdges n dr) ∅ := hS.elim id fun ⟨_, ⟨s, hs⟩, hl⟩ ↦ hl s hs
      have hn1 : 1 ≤ n := by cases dr <;> simp_all; omega
      obtain ⟨_, _, hw⟩ := hD0 _
        ⟨gPt 1 0 (by omega) (by omega), by simp [gPt],
          by cases dr <;> simp_all [gPt]; omega, rfl⟩
      exact hw

/-- Exact S-game lower bound on `uEdges m`: `¬ hStalTurnWins (uEdges m) (m - 2) ∅ ∅`
for `2 ≤ m`. -/
private lemma not_stalTurnWins_uEdges {m : ℕ} (hm : 2 ≤ m) :
    ¬ hStalTurnWins (uEdges m) (m - 2) ∅ ∅ := by
  intro hwin
  let rev : Fin 2 × Fin m → Fin 2 × Fin m := fun u ↦ (u.1, ⟨m - 1 - u.2.val, by omega⟩)
  have hrev_inj : Function.Injective rev := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩ h
    simp only [rev, Prod.mk.injEq, Fin.ext_iff] at h; ext <;> dsimp <;> omega
  have hpull := (hSimulation_pullback rev hrev_inj (m - 2)).2 (X' := ∅) (X := ∅)
    (Set.disjoint_empty _) (Set.disjoint_empty _) (by simp)
    (fun e' (he' : e' ∈ bEdges m true) _ ↦ by
      rcases he' with ⟨v', hv'0, hv'dr, rfl⟩
      have hv'lt : v'.2.val + 1 < m := hv'dr.resolve_left Bool.noConfusion
      refine ⟨(gridGraph m).closedNeighborSet (rev v'), ⟨rev v', by simp [rev]; omega, rfl⟩,
        Set.disjoint_empty _, ?_⟩
      rintro w ⟨hwN, _⟩
      refine ⟨rev w, ⟨?_, Set.notMem_empty _⟩, by ext <;> simp [rev]; have := w.2.isLt; omega⟩
      rw [mem_gridClosedNbh] at hwN ⊢
      have := w.2.isLt; simp [rev] at hwN ⊢; omega) hwin
  exact (not_stalTurnWins_bEdges true m).1 (by simp [hm]) hpull

/-- Exact D-game lower bound on `bEdges n false` (`W_n`): for all `3 ≤ n`, Dominator cannot win
`W_n` in `n - 3` moves. -/
private theorem not_domWins_wEdges (n : ℕ) :
    (3 ≤ n → ¬ hDomWins (bEdges n false) (n - 3) ∅ ∅) ∧
    (4 ≤ n → ∀ d₁ : Fin 2 × Fin n, 2 ≤ d₁.2.val →
      ¬ hDomWins (bEdges n false) (n - 4) {d₁} (locSet n [(1, 1)])) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h_from_d1 : ∀ {m : ℕ}, 3 ≤ m → m < n → ∀ z : Fin 2 × Fin m,
        ¬ hStalTurnWins (bEdges m false) (m - 4) {z} ∅ := by
      intro m hm hmn z hz_win
      by_cases hm3 : m = 3
      · subst hm3
        have hD : hDom (bEdges 3 false) {z} := hz_win.elim id fun ⟨_, ⟨s, hs⟩, hl⟩ ↦ hl s hs
        obtain ⟨_, hN10, rfl⟩ := hD _ ⟨gPt 1 0, by simp [gPt], Or.inl rfl, rfl⟩
        obtain ⟨_, hN02, heq⟩ := hD _ ⟨gPt 0 2, by simp [gPt], Or.inl rfl, rfl⟩
        rw [Set.mem_singleton_iff] at heq; subst heq
        rw [mem_gridClosedNbh] at hN10 hN02; simp [gPt] at hN10 hN02; omega
      · have hm4 : 4 ≤ m := by omega
        have hD : hDomWins (bEdges m false) (m - 3) ∅ ∅ := by
          rw [show m - 3 = (m - 4) + 1 by omega]
          have hno : ¬ hStal (bEdges m false) ∅ := fun ⟨_, ⟨v, _, _, rfl⟩, hsub⟩ ↦
            hsub ((SimpleGraph.mem_closedNeighborSet (gridGraph m) v v).mpr (Or.inl rfl))
          refine Or.inr ⟨hno, z, by simp, ?_⟩
          rcases hz_win with hX | ⟨_, _, hl⟩
          · exact Or.inl (hDom_mono_set (by simp) hX)
          · have hex : ∃ s, s ∉ insert z (∅ : Set (Fin 2 × Fin m)) ∪ ∅ := by
              by_cases hz10 : z = gPt 1 0 (by omega) (by omega)
              · refine ⟨gPt 0 0 (by omega) (by omega), fun hmem ↦ ?_⟩
                simp only [Set.union_empty, Set.mem_insert_iff, hz10, gPt, Prod.ext_iff,
                  Fin.ext_iff] at hmem
                rcases hmem with ⟨h1, _⟩ | h0
                · omega
                · exact h0
              · refine ⟨gPt 1 0 (by omega) (by omega), fun hmem ↦ ?_⟩
                simp only [Set.union_empty, Set.mem_insert_iff] at hmem
                exact hmem.elim (fun heq ↦ hz10 heq.symm) id
            refine Or.inr ⟨hno, hex, fun s hs ↦ ?_⟩
            have hs' : s ∉ ({z} : Set (Fin 2 × Fin m)) ∪ ∅ := by simpa using hs
            exact (hNoSkip (bEdges m false) (m - 4)).2.1 (by simp) Set.Subset.rfl (hl s hs')
        exact (ih m hmn).1 hm hD
    have h2 : 4 ≤ n → ∀ d₁ : Fin 2 × Fin n, 2 ≤ d₁.2.val →
        ¬ hDomWins (bEdges n false) (n - 4) {d₁} (locSet n [(1, 1)]) := by
      intro hn4 d₁ hc1 hD
      have hnotDom1 : ¬ hDom (bEdges n false) {d₁} := by
        have hfar1 : ∀ z ∈ ({d₁} : Set (Fin 2 × Fin n)), 2 ≤ z.2.val := by simp [hc1]
        simpa [locSet_nil] using not_hDom_of_unhitB (rv := 1) (cv := 0) (C := 2)
          (by omega) (Or.inl rfl) hfar1 (XL := []) (by decide)
      by_cases hn4_eq : n = 4
      · subst hn4_eq; exact hnotDom1 hD
      · have hn5 : 5 ≤ n := by omega
        rw [show n - 4 = (n - 5) + 1 by omega] at hD
        rcases hD with hDX | ⟨_, d₂, hd₂, hnext⟩
        · exact hnotDom1 hDX
        · by_cases hmax2 : d₁.2.val ≤ 2 ∧ d₂.2.val ≤ 2
          · have hu := uEdges_shift_pullback (sh := 3) (by omega)
              (Set.disjoint_left.mpr fun w hwX hwY ↦ by
                rcases hwX with rfl | rfl
                · exact hd₂ (Or.inr hwY)
                · simp [locSet] at hwY; omega)
              (by rintro x (rfl | rfl) <;> omega)
              (by intro y hy; simp [locSet] at hy; omega) hnext
            exact not_stalTurnWins_uEdges (m := n - 3) (by omega) (by convert hu using 2)
          · by_cases hboth23 : d₁.2.val ≤ 3 ∧ 2 ≤ d₂.2.val ∧ d₂.2.val ≤ 3
            · have hfar2 : ∀ z ∈ ({d₂, d₁} : Set (Fin 2 × Fin n)), 2 ≤ z.2.val := by
                rintro z (rfl | rfl) <;> omega
              rw [← Set.empty_union {d₂, d₁}, ← locSet_nil n] at hnext
              cases hk5 : n - 5 with
              | zero =>
                rw [hk5] at hnext
                exact not_stalTurn_zero_of_unhitB (rv := 1) (cv := 0) (C := 2)
                  (by omega) (Or.inl rfl) hfar2 (by decide) hnext
              | succ k' =>
                rw [hk5] at hnext
                have hf1 := locSet_force (rv := 1) (cv := 0) (rs := 0) (cs := 0)
                  (rd := 1) (cd := 0) (C := 2) ⟨by omega, by omega, by omega⟩
                  (Or.inl rfl) hfar2 (by decide) hnext
                have hu := uEdges_shift_pullback (sh := 4) (by omega)
                  (Set.disjoint_left.mpr fun w hwX hwY ↦ by
                    rcases hwX with hL | rfl | rfl
                    · simp [locSet] at hL hwY; omega
                    · simp [locSet] at hwY; omega
                    · simp [locSet] at hwY; omega)
                  (by rintro x (hL | rfl | rfl)
                      · simp [locSet] at hL; omega
                      · omega
                      · omega)
                  (by intro y hy; simp [locSet] at hy; omega) hf1
                exact not_stalTurnWins_uEdges (m := n - 4) (by omega)
                  (by convert hu using 2; omega)
            · by_cases hboth4 : 4 ≤ d₁.2.val ∧ 4 ≤ d₂.2.val
              · exact peel_ge4 (by omega) (Or.inl rfl)
                  (by rintro z (rfl | rfl) <;> omega) hnext
              · have hsplit : ∃ u z : Fin 2 × Fin n,
                    ({d₂, d₁} : Set (Fin 2 × Fin n)) = {u, z} ∧ u ∉ locSet n [(1, 1)] ∧
                    ((u.2.val ≤ 1 ∧ 3 ≤ z.2.val) ∨
                     ((u.2.val = 2 ∨ u.2.val = 3) ∧ 4 ≤ z.2.val)) := by
                  by_cases hc2_le1 : d₂.2.val ≤ 1
                  · exact ⟨d₂, d₁, rfl, fun hm ↦ hd₂ (Or.inr hm), Or.inl ⟨hc2_le1, by omega⟩⟩
                  · by_cases hc2_ge4 : 4 ≤ d₂.2.val
                    · exact ⟨d₁, d₂, Set.pair_comm _ _,
                        by simp [locSet]; omega, Or.inr ⟨by omega, hc2_ge4⟩⟩
                    · exact ⟨d₂, d₁, rfl, fun hm ↦ hd₂ (Or.inr hm), Or.inr ⟨by omega, by omega⟩⟩
                obtain ⟨u, z, hpair_eq, hu_not11, hcases⟩ := hsplit
                rw [hpair_eq] at hnext
                have ins_uz : ∀ r c : ℕ, u.1.val = r → u.2.val = c →
                    ({u, z} : Set (Fin 2 × Fin n)) = locSet n [(r, c)] ∪ {z} := by
                  intro r c hr hc
                  have hr' : r < 2 := hr ▸ u.1.isLt
                  have hc' : c < n := hc ▸ u.2.isLt
                  have hu_eq : u = gPt r c hr' hc' := by ext <;> simp [gPt, hr, hc]
                  rw [hu_eq, locSet_cons hr' hc', locSet_nil]
                  ext x; simp [or_comm]
                have hru := u.1.isLt
                have preimage_singleton : ∀ (sh : ℕ) (fl : Bool) (hsh : sh ≤ n)
                    (_hz_sh : sh ≤ z.2.val),
                    shiftMap sh fl hsh ⁻¹' ({z} : Set (Fin 2 × Fin n)) =
                      {(if fl then ⟨1 - z.1.val, by have := z.1.isLt; omega⟩ else z.1,
                        ⟨z.2.val - sh, by have := z.2.isLt; omega⟩)} := by
                  intro sh fl hsh _hz_sh; ext w'
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, shiftMap,
                    Prod.ext_iff, Fin.ext_iff]
                  cases fl
                  · simp only [Bool.false_eq_true, ↓reduceIte, and_congr_right_iff]
                    intro _; have := z.2.isLt; omega
                  · simp only [↓reduceIte]
                    have := w'.1.isLt; have := z.1.isLt; omega
                rcases hcases with ⟨hu01, hz3⟩ | ⟨hu23, hz4⟩
                · rcases (by omega : u.2.val = 0 ∨ u.2.val = 1) with huc | huc
                  · rcases (by omega : u.1.val = 0 ∨ u.1.val = 1) with hur | hur
                    · rw [ins_uz 0 0 hur huc] at hnext
                      have hsub := peel_col0 false (by omega) (Or.inl rfl) (by simp [hz3]) hnext
                      rw [preimage_singleton 1 false (by omega) (by omega)] at hsub
                      exact (ih (n - 1) (by omega)).2 (by omega) _ (by simp; omega) hsub
                    · rw [ins_uz 1 0 hur huc] at hnext
                      have hsub := peel_col0 true (by omega) (Or.inl rfl) (by simp [hz3]) hnext
                      rw [preimage_singleton 1 true (by omega) (by omega)] at hsub
                      exact (ih (n - 1) (by omega)).2 (by omega) _ (by simp; omega) hsub
                  · have hur0 : u.1.val = 0 := by simp [locSet, huc] at hu_not11; omega
                    rw [ins_uz 0 1 hur0 huc] at hnext
                    obtain ⟨k', hk', hsub⟩ := peel_01 (by omega) (Or.inl rfl)
                      (by simp; omega) hnext
                    rw [preimage_singleton 2 false (by omega) (by omega)] at hsub
                    let z2 : Fin 2 × Fin (n - 2) :=
                      (z.1, ⟨z.2.val - 2, by have := z.2.isLt; omega⟩)
                    have hk_eq : k' = (n - 2) - 4 := by omega
                    rw [hk_eq] at hsub
                    exact h_from_d1 (m := n - 2) (by omega) (by omega) z2 hsub
                · rcases hu23 with huc | huc <;>
                    rcases (by omega : u.1.val = 0 ∨ u.1.val = 1) with hur | hur
                  · rw [ins_uz 0 2 hur huc] at hnext
                    obtain ⟨k', hk', hsub⟩ := peel_c2 false (by omega) (Or.inl rfl)
                      (by simp; omega) hnext
                    rw [preimage_singleton 3 false (by omega) (by omega)] at hsub
                    let z3 : Fin 2 × Fin (n - 3) :=
                      (z.1, ⟨z.2.val - 3, by have := z.2.isLt; omega⟩)
                    have hk_eq : k' = (n - 3) - 4 := by omega
                    rw [hk_eq] at hsub
                    exact h_from_d1 (m := n - 3) (by omega) (by omega) z3 hsub
                  · rw [ins_uz 1 2 hur huc] at hnext
                    obtain ⟨k', hk', hsub⟩ := peel_c2 true (by omega) (Or.inl rfl)
                      (by simp; omega) hnext
                    rw [preimage_singleton 3 true (by omega) (by omega)] at hsub
                    let z3 : Fin 2 × Fin (n - 3) :=
                      (⟨1 - z.1.val, by have := z.1.isLt; omega⟩,
                       ⟨z.2.val - 3, by have := z.2.isLt; omega⟩)
                    have hk_eq : k' = (n - 3) - 4 := by omega
                    rw [hk_eq] at hsub
                    exact h_from_d1 (m := n - 3) (by omega) (by omega) z3 hsub
                  · rw [ins_uz 0 3 hur huc] at hnext
                    obtain ⟨k', hk', hsub⟩ := peel_03 (by omega) (Or.inl rfl)
                      (by simp [hz4]) hnext
                    rw [preimage_singleton 4 false (by omega) hz4] at hsub
                    let z4 : Fin 2 × Fin (n - 4) :=
                      (z.1, ⟨z.2.val - 4, by have := z.2.isLt; omega⟩)
                    have hk_eq : k' = (n - 4) - 4 := by omega
                    rw [hk_eq] at hsub
                    exact h_from_d1 (m := n - 4) (by omega) (by omega) z4 hsub
                  · rw [ins_uz 1 3 hur huc] at hnext
                    obtain ⟨k', hk', hsub⟩ := peel_13 (by omega) (Or.inl rfl)
                      (by simp [hz4]) hnext
                    rw [preimage_singleton 4 true (by omega) hz4] at hsub
                    let z4 : Fin 2 × Fin (n - 4) :=
                      (⟨1 - z.1.val, by have := z.1.isLt; omega⟩,
                       ⟨z.2.val - 4, by have := z.2.isLt; omega⟩)
                    have hk_eq : k' = (n - 4) - 4 := by omega
                    rw [hk_eq] at hsub
                    exact h_from_d1 (m := n - 4) (by omega) (by omega) z4 hsub
    refine ⟨fun hn3 hD ↦ ?_, h2⟩
    have hnotDom0 : ¬ hDom (bEdges n false) ∅ := fun h ↦ by
      obtain ⟨_, _, hw⟩ := h _ ⟨gPt 1 0, by simp [gPt], Or.inl rfl, rfl⟩; exact hw
    by_cases hn3_eq : n = 3
    · subst hn3_eq; exact hnotDom0 hD
    · have hn4 : 4 ≤ n := by omega
      rw [show n - 3 = (n - 4) + 1 by omega] at hD
      rcases hD with hDX | ⟨_, d₁, _, hnext⟩
      · exact hnotDom0 hDX
      · have hsing : insert d₁ (∅ : Set (Fin 2 × Fin n)) = ({d₁} : Set (Fin 2 × Fin n)) := by
          ext; simp
        rw [hsing] at hnext
        by_cases hc1 : 2 ≤ d₁.2.val
        · rcases hnext with hDX | ⟨_, _, hl⟩
          · have hfar1 : ∀ z ∈ ({d₁} : Set (Fin 2 × Fin n)), 2 ≤ z.2.val := by simp [hc1]
            exact not_hDom_of_unhitB (rv := 1) (cv := 0) (C := 2)
              (by omega) (Or.inl rfl) hfar1 (XL := []) (by decide)
              (by simpa [locSet_nil] using hDX)
          · have hs1_un : gPt 1 1 (by omega) (by omega) ∉ ({d₁} : Set _) ∪ ∅ := by
              rintro (h | h)
              · have := congrArg (fun x ↦ x.2.val) h; simp [gPt] at this; omega
              · exact Set.notMem_empty _ h
            have hd11 := hl _ hs1_un
            have h11_eq : insert (gPt 1 1 (by omega) (by omega)) (∅ : Set (Fin 2 × Fin n)) =
                locSet n [(1, 1)] := by
              rw [locSet_cons (by omega) (by omega), locSet_nil]
            exact h2 hn4 d₁ hc1 (h11_eq ▸ hd11)
        · have hd1_lt : d₁.2.val ≤ 1 := by omega
          have hu := uEdges_shift_pullback (sh := 2) (by omega) (Set.disjoint_empty _)
            (fun x hx ↦ by simp only [Set.mem_singleton_iff] at hx; subst hx; omega)
            (by simp) hnext
          rw [show n - 4 = (n - 2) - 2 by omega] at hu
          exact not_stalTurnWins_uEdges (m := n - 2) (by omega) hu

/-- Staller S-game lower bound on thin grids: for every $n \ge 1$, Dominator cannot win the S-game
on $P_2 \mathbin{\square} P_n$ within $n - 1$ moves. -/
theorem not_grid_stallerTurnDomWinsIn {n : ℕ} (hn : 1 ≤ n) :
    ¬ (gridGraph n).StallerTurnDomWinsIn (n - 1) ∅ ∅ := by
  intro hwin; rw [← graph_hStalTurnWins_iff] at hwin
  have hpull := (hSimulation_pullback id Function.injective_id (n - 1)).2 (X' := ∅) (X := ∅)
    (Set.disjoint_empty _) (Set.disjoint_empty _) (by simp)
    (fun e' (he' : e' ∈ bEdges n false) _ ↦ by
      rcases he' with ⟨v, _, _, rfl⟩
      exact ⟨(gridGraph n).closedNeighborSet v, ⟨v, rfl⟩, Set.disjoint_empty _, by simp⟩) hwin
  exact (not_stalTurnWins_bEdges false n).1 (by simp [hn]) hpull

/-- Staller D-game lower bound on thin grids: for every $n \ge 3$, Dominator cannot win the D-game
on $P_2 \mathbin{\square} P_n$ within $n - 3$ moves. -/
theorem not_grid_dominatorWinsIn {n : ℕ} (hn : 3 ≤ n) :
    ¬ (gridGraph n).DominatorWinsIn (n - 3) ∅ ∅ := by
  intro hwin; rw [← graph_hDomWins_iff] at hwin
  have hpull := (hSimulation_pullback id Function.injective_id (n - 3)).1 (X' := ∅) (X := ∅)
    (Set.disjoint_empty _) (Set.disjoint_empty _) (by simp)
    (fun e' (he' : e' ∈ bEdges n false) _ ↦ by
      rcases he' with ⟨v, _, _, rfl⟩
      exact ⟨(gridGraph n).closedNeighborSet v, ⟨v, rfl⟩, Set.disjoint_empty _, by simp⟩) hwin
  exact (not_domWins_wEdges n).1 hn hpull

end Papers.arxiv_2310_04103
