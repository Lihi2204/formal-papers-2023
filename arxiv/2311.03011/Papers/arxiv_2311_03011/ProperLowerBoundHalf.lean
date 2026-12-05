module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.LatticeCycles

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper $\theta = 1/2$ Comb Construction: Vertices and Interior Strips

Defines the explicit $n^2$-vertex proper simple grid polygon `properHalfVertices n` /
`properHalfPolygon n` for $n \ge 12$ (Section 4 of Ališauskas, Alkauskas, and Dičiūnas,
`full-grid.tex`, lines 334–339), establishes `properHalfVertices_length`, and verifies all
structural, primitivity, non-crossing, and squared edge-length lower bound properties of the
interior $\theta = 1/2$ comb region `properHalfM n`.

## Main declarations

* `Papers.arxiv_2311_03011.properHalfK`, `properHalfStrip`, `properHalfM`,
  `properHalfVertices`, `properHalfPolygon`: explicit $\theta = 1/2$ vertex cycle for $n \ge 12$.
* `Papers.arxiv_2311_03011.properHalfVertices_length`: vertex count equals `n * n`.
* `Papers.arxiv_2311_03011.properHalfM_edges_spec`, `properHalfM_nocross`,
  `properHalfM_chainSqSum_ge`: interior comb properties and squared-length lower bound.

## Source correspondence

* `full-grid.tex` Section 4 (`\section{The second sequence}`,
  lines 334–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Translation helpers and explicit $\theta = 1/2$ vertex construction -/

/-- Translate a lattice point `(x, y)` by `(a, b)`. -/
def shiftPt (a b : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + a, p.2 + b)

lemma shiftPt_def (a b : ℤ) (p : ℤ × ℤ) : shiftPt a b p = (p.1 + a, p.2 + b) := by rfl

/-- Translate every lattice point in a list by `(a, b)`. -/
def shiftList (a b : ℤ) (xs : List (ℤ × ℤ)) : List (ℤ × ℤ) := xs.map (shiftPt a b)

lemma shiftList_def (a b : ℤ) (xs : List (ℤ × ℤ)) :
    shiftList a b xs = xs.map (shiftPt a b) := by rfl

/-- Half-width parameter $k = \lfloor (n - 2)/2 \rfloor$ for the $\theta = 1/2$ comb. -/
def properHalfK (n : ℕ) : ℕ := (n - 2 - n % 2) / 2

lemma properHalfK_def (n : ℕ) : properHalfK n = (n - 2 - n % 2) / 2 := by rfl

/-- One $\theta = 1/2$ comb strip across $x \in \{1, \dots, 2k\}$ between rows `y` and `y - 1`. -/
def properHalfStrip (k y : ℕ) : List (ℤ × ℤ) :=
  (List.range k).flatMap fun j : ℕ ↦ [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)]

lemma properHalfStrip_def (k y : ℕ) :
    properHalfStrip k y =
      (List.range k).flatMap fun j : ℕ ↦
        [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)] := by rfl

/-- Interior $\theta = 1/2$ comb region covering rows `y = 6` through `y = n - 4`. -/
def properHalfM (n : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - 10)).flatMap fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i)

lemma properHalfM_def (n : ℕ) :
    properHalfM n =
      (List.range (n - 10)).flatMap fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i) :=
  by rfl

/-- Bottom sawtooth along rows `y = 5, 6` from `x = k` down to `x = 3`. -/
def properHalfBotSaw (n : ℕ) : List (ℤ × ℤ) :=
  (List.range (properHalfK n - 2)).flatMap fun i : ℕ ↦
    [((properHalfK n : ℤ) - i, 6), ((properHalfK n : ℤ) - i, 5)]

lemma properHalfBotSaw_def (n : ℕ) :
    properHalfBotSaw n =
      (List.range (properHalfK n - 2)).flatMap fun i : ℕ ↦
        [((properHalfK n : ℤ) - i, 6), ((properHalfK n : ℤ) - i, 5)] := by rfl

/-- Bottom-left corner gadget on `{1, 2} × {1, ..., 6}` avoiding `(2, 4)`. -/
def properHalfBotBL : List (ℤ × ℤ) :=
  [(2, 6), (1, 6), (1, 5), (2, 5), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 2), (2, 1)]

lemma properHalfBotBL_def :
    properHalfBotBL =
      [(2, 6), (1, 6), (1, 5), (2, 5), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 2), (2, 1)] :=
  by rfl

/-- Bottom height-4 periodic strip for `t = 2, ..., k - 2`. -/
def properHalfBotH4 (n : ℕ) : List (ℤ × ℤ) :=
  (List.range' 2 (properHalfK n - 3)).flatMap fun t : ℕ ↦
    [((t : ℤ) + 1, 1), ((t : ℤ) + 1, 2), ((t : ℤ), 4), ((t : ℤ) + 1, 3)]

lemma properHalfBotH4_def (n : ℕ) :
    properHalfBotH4 n =
      (List.range' 2 (properHalfK n - 3)).flatMap fun t : ℕ ↦
        [((t : ℤ) + 1, 1), ((t : ℤ) + 1, 2), ((t : ℤ), 4), ((t : ℤ) + 1, 3)] := by rfl

/-- Bottom-middle transition gadget between height-4 and height-5 strips. -/
def properHalfMidBot (n : ℕ) : List (ℤ × ℤ) :=
  shiftList (properHalfK n) 0
    [(-1, 4), (0, 1), (0, 2), (1, 1), (0, 3), (1, 2), (0, 4), (1, 3), (1, 4)]

lemma properHalfMidBot_def (n : ℕ) :
    properHalfMidBot n =
      shiftList (properHalfK n) 0
        [(-1, 4), (0, 1), (0, 2), (1, 1), (0, 3), (1, 2), (0, 4), (1, 3), (1, 4)] := by rfl

/-- Bottom height-5 periodic strip for `t = k + 1, ..., 2k - 1`. -/
def properHalfBotH5 (n : ℕ) : List (ℤ × ℤ) :=
  (List.range' (properHalfK n + 1) (properHalfK n - 1)).flatMap fun t : ℕ ↦
    [((t : ℤ) + 1, 1), ((t : ℤ) + 1, 2), ((t : ℤ), 5), ((t : ℤ) + 1, 3), ((t : ℤ) + 1, 4)]

lemma properHalfBotH5_def (n : ℕ) :
    properHalfBotH5 n =
      (List.range' (properHalfK n + 1) (properHalfK n - 1)).flatMap fun t : ℕ ↦
        [((t : ℤ) + 1, 1), ((t : ℤ) + 1, 2), ((t : ℤ), 5), ((t : ℤ) + 1, 3), ((t : ℤ) + 1, 4)] :=
  by rfl

/-- Bottom-right corner gadget depending on the parity of `n`. -/
def properHalfBotBR (n : ℕ) : List (ℤ × ℤ) :=
  if n % 2 = 0 then
    shiftList (2 * (properHalfK n : ℤ)) 0
      [(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (2, 2), (2, 3), (1, 5), (2, 4), (2, 5)]
  else
    shiftList (2 * (properHalfK n : ℤ)) 0
      [(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (1, 5), (2, 2), (2, 3), (3, 1), (2, 4),
        (3, 2), (3, 3), (2, 5), (3, 4), (3, 5)]

lemma properHalfBotBR_def (n : ℕ) :
    properHalfBotBR n =
      if n % 2 = 0 then
        shiftList (2 * (properHalfK n : ℤ)) 0
          [(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (2, 2), (2, 3), (1, 5), (2, 4), (2, 5)]
      else
        shiftList (2 * (properHalfK n : ℤ)) 0
          [(1, 1), (0, 5), (1, 2), (1, 3), (2, 1), (1, 4), (1, 5), (2, 2), (2, 3), (3, 1),
            (2, 4), (3, 2), (3, 3), (2, 5), (3, 4), (3, 5)] := by rfl

/-- Right vertical border strip covering rows `y = 6, ..., n - 4`. -/
def properHalfRight (n : ℕ) : List (ℤ × ℤ) :=
  if n % 2 = 0 then
    (List.range' 6 (n - 9)).flatMap fun y : ℕ ↦
      [(2 * (properHalfK n : ℤ) + 1, (y : ℤ)), (2 * (properHalfK n : ℤ) + 2, (y : ℤ))]
  else
    (List.range ((n - 9) / 2)).flatMap fun j : ℕ ↦
      let y : ℤ := 6 + 2 * j
      [(2 * (properHalfK n : ℤ) + 1, y), (2 * (properHalfK n : ℤ) + 2, y),
        (2 * (properHalfK n : ℤ) + 1, y + 1), (2 * (properHalfK n : ℤ) + 3, y),
        (2 * (properHalfK n : ℤ) + 2, y + 1), (2 * (properHalfK n : ℤ) + 3, y + 1)]

lemma properHalfRight_def (n : ℕ) :
    properHalfRight n =
      if n % 2 = 0 then
        (List.range' 6 (n - 9)).flatMap fun y : ℕ ↦
          [(2 * (properHalfK n : ℤ) + 1, (y : ℤ)), (2 * (properHalfK n : ℤ) + 2, (y : ℤ))]
      else
        (List.range ((n - 9) / 2)).flatMap fun j : ℕ ↦
          let y : ℤ := 6 + 2 * j
          [(2 * (properHalfK n : ℤ) + 1, y), (2 * (properHalfK n : ℤ) + 2, y),
            (2 * (properHalfK n : ℤ) + 1, y + 1), (2 * (properHalfK n : ℤ) + 3, y),
            (2 * (properHalfK n : ℤ) + 2, y + 1), (2 * (properHalfK n : ℤ) + 3, y + 1)] := by rfl

/-- Top-right corner gadget depending on the parity of `n`. -/
def properHalfTopTR (n : ℕ) : List (ℤ × ℤ) :=
  if n % 2 = 0 then
    shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3), (2, 4), (1, 4), (0, 3),
        (0, 4)]
  else
    shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
      [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (2, 3), (3, 3), (3, 4),
        (1, 3), (2, 4), (1, 4), (0, 3), (0, 4)]

lemma properHalfTopTR_def (n : ℕ) :
    properHalfTopTR n =
      if n % 2 = 0 then
        shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
          [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (2, 3), (2, 4), (1, 4),
            (0, 3), (0, 4)]
      else
        shiftList (2 * (properHalfK n : ℤ)) ((n : ℤ) - 4)
          [(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (2, 3), (3, 3),
            (3, 4), (1, 3), (2, 4), (1, 4), (0, 3), (0, 4)] := by rfl

/-- Top height-5 periodic strip for `t = 2k - 1` down to `k + 1`. -/
def properHalfTopH5 (n : ℕ) : List (ℤ × ℤ) :=
  (List.range (properHalfK n - 1)).flatMap fun j : ℕ ↦
    let t : ℤ := 2 * properHalfK n - 1 - j
    [(t, (n : ℤ)), (t, (n : ℤ) - 1), (t + 1, (n : ℤ) - 4), (t, (n : ℤ) - 2), (t, (n : ℤ) - 3)]

lemma properHalfTopH5_def (n : ℕ) :
    properHalfTopH5 n =
      (List.range (properHalfK n - 1)).flatMap fun j : ℕ ↦
        let t : ℤ := 2 * properHalfK n - 1 - j
        [(t, (n : ℤ)), (t, (n : ℤ) - 1), (t + 1, (n : ℤ) - 4), (t, (n : ℤ) - 2),
          (t, (n : ℤ) - 3)] := by rfl

/-- Top-middle upper transition vertex `(k, n)`. -/
def properHalfMidTopA (n : ℕ) : List (ℤ × ℤ) := [((properHalfK n : ℤ), (n : ℤ))]

lemma properHalfMidTopA_def (n : ℕ) :
    properHalfMidTopA n = [((properHalfK n : ℤ), (n : ℤ))] := by rfl

/-- Top-upper sawtooth along rows `y = n - 1, n` from `x = k - 1` down to `x = 3`. -/
def properHalfTopSawHi (n : ℕ) : List (ℤ × ℤ) :=
  (List.range (properHalfK n - 3)).flatMap fun j : ℕ ↦
    let x : ℤ := properHalfK n - 1 - j
    [(x, (n : ℤ)), (x, (n : ℤ) - 1)]

lemma properHalfTopSawHi_def (n : ℕ) :
    properHalfTopSawHi n =
      (List.range (properHalfK n - 3)).flatMap fun j : ℕ ↦
        let x : ℤ := properHalfK n - 1 - j
        [(x, (n : ℤ)), (x, (n : ℤ) - 1)] := by rfl

/-- Top-left corner gadget on `{1, 2} × {n - 3, ..., n}`. -/
def properHalfTopTL (n : ℕ) : List (ℤ × ℤ) :=
  shiftList 0 ((n : ℤ) - 4) [(2, 4), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 1), (2, 2)]

lemma properHalfTopTL_def (n : ℕ) :
    properHalfTopTL n =
      shiftList 0 ((n : ℤ) - 4)
        [(2, 4), (1, 4), (1, 3), (2, 3), (1, 2), (1, 1), (2, 1), (2, 2)] := by rfl

/-- Top-lower sawtooth along rows `y = n - 3, n - 2` from `x = 3` up to `x = k - 1`. -/
def properHalfTopSawLo (n : ℕ) : List (ℤ × ℤ) :=
  (List.range' 3 (properHalfK n - 3)).flatMap fun x : ℕ ↦
    [((x : ℤ), (n : ℤ) - 3), ((x : ℤ), (n : ℤ) - 2)]

lemma properHalfTopSawLo_def (n : ℕ) :
    properHalfTopSawLo n =
      (List.range' 3 (properHalfK n - 3)).flatMap fun x : ℕ ↦
        [((x : ℤ), (n : ℤ) - 3), ((x : ℤ), (n : ℤ) - 2)] := by rfl

/-- Top-middle lower transition closing back to the head `(k, n - 4)` of `properHalfM`. -/
def properHalfMidTopB (n : ℕ) : List (ℤ × ℤ) :=
  shiftList (properHalfK n) ((n : ℤ) - 4) [(0, 2), (0, 3), (1, 0), (0, 1)]

lemma properHalfMidTopB_def (n : ℕ) :
    properHalfMidTopB n =
      shiftList (properHalfK n) ((n : ℤ) - 4) [(0, 2), (0, 3), (1, 0), (0, 1)] := by rfl

/-- Complete vertex list of the proper $\theta = 1/2$ polygon on $\mathcal{A}_n$ ($n \ge 12$). -/
def properHalfVertices (n : ℕ) : List (ℤ × ℤ) :=
  properHalfM n ++ properHalfBotSaw n ++ properHalfBotBL ++ properHalfBotH4 n ++
    properHalfMidBot n ++ properHalfBotH5 n ++ properHalfBotBR n ++ properHalfRight n ++
    properHalfTopTR n ++ properHalfTopH5 n ++ properHalfMidTopA n ++ properHalfTopSawHi n ++
    properHalfTopTL n ++ properHalfTopSawLo n ++ properHalfMidTopB n

lemma properHalfVertices_def (n : ℕ) :
    properHalfVertices n =
      properHalfM n ++ properHalfBotSaw n ++ properHalfBotBL ++ properHalfBotH4 n ++
        properHalfMidBot n ++ properHalfBotH5 n ++ properHalfBotBR n ++ properHalfRight n ++
        properHalfTopTR n ++ properHalfTopH5 n ++ properHalfMidTopA n ++ properHalfTopSawHi n ++
        properHalfTopTL n ++ properHalfTopSawLo n ++ properHalfMidTopB n := by rfl

/-- Embedded proper $\theta = 1/2$ `Polygon` on $\mathcal{A}_n$. -/
noncomputable def properHalfPolygon (n : ℕ) (hlen : (properHalfVertices n).length = n * n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (n * n) :=
  gridPolygon (listToCycle (properHalfVertices n) hlen)

lemma properHalfPolygon_def (n : ℕ) (hlen : (properHalfVertices n).length = n * n) :
    properHalfPolygon n hlen = gridPolygon (listToCycle (properHalfVertices n) hlen) := by rfl

/-! ### Translation, flatMap, and `chainSqSum` utilities -/

/-- `shiftPt a b` is injective. -/
lemma shiftPt_injective (a b : ℤ) : Function.Injective (shiftPt a b) := fun _ _ h ↦ by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shiftPt_def] at h1 h2
  ext <;> omega

/-- Shifting a list preserves `Nodup`. -/
lemma nodup_shiftList (a b : ℤ) (xs : List (ℤ × ℤ)) : (shiftList a b xs).Nodup ↔ xs.Nodup :=
  shiftList_def a b xs ▸ List.nodup_map_iff (shiftPt_injective a b)

/-- Shifting preserves `IsPrimitiveStep`. -/
lemma isPrimitiveStep_shiftPt (a b : ℤ) (u w : ℤ × ℤ) :
    IsPrimitiveStep (shiftPt a b u) (shiftPt a b w) ↔ IsPrimitiveStep u w := by
  simp [isPrimitiveStep_def, shiftPt_def]

/-- Shifting preserves `latticeCross`. -/
lemma latticeCross_shiftPt (a b : ℤ) (p q r : ℤ × ℤ) :
    latticeCross (shiftPt a b p) (shiftPt a b q) (shiftPt a b r) = latticeCross p q r := by
  simp only [latticeCross_def, shiftPt_def]; ring

/-- Shifting preserves `LatticeSegmentsCross`. -/
lemma latticeSegmentsCross_shiftPt (a b : ℤ) (p q r s : ℤ × ℤ) :
    LatticeSegmentsCross (shiftPt a b p) (shiftPt a b q) (shiftPt a b r) (shiftPt a b s) ↔
      LatticeSegmentsCross p q r s := by
  simp [latticeSegmentsCross_def, latticeCross_shiftPt]

/-- `chainEdges` commutes with `shiftList`. -/
lemma chainEdges_shiftList (a b : ℤ) :
    ∀ xs : List (ℤ × ℤ),
      chainEdges (shiftList a b xs) =
        (chainEdges xs).map fun e ↦ (shiftPt a b e.1, shiftPt a b e.2)
  | [] => by simp [shiftList_def]
  | [_] => by simp [shiftList_def]
  | u :: v :: t => by
    have ih := chainEdges_shiftList a b (v :: t)
    simp only [shiftList_def, List.map_cons, chainEdges_cons_cons] at ih ⊢; rw [ih]

/-- Uniform tile length determines `(xs.flatMap f).length`. -/
lemma flatMap_length_eq_const {α β : Type*} (f : α → List β) (xs : List α) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
    ring

/-- Monotonicity of `chainSqSum` under right list append. -/
lemma chainSqSum_le_append_left (A B : List (ℤ × ℤ)) : chainSqSum A ≤ chainSqSum (A ++ B) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      rw [chainSqSum_append _ _ (List.cons_ne_nil a A') (List.cons_ne_nil b B')]; omega

/-- Superadditivity of `chainSqSum` under list append. -/
lemma chainSqSum_add_le_append (A B : List (ℤ × ℤ)) :
    chainSqSum A + chainSqSum B ≤ chainSqSum (A ++ B) := by
  cases A with
  | nil => simp
  | cons a A' =>
    cases B with
    | nil => simp
    | cons b B' =>
      rw [chainSqSum_append _ _ (List.cons_ne_nil a A') (List.cons_ne_nil b B')]; omega

private lemma head_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.head h₁ = L₂.head h₂ := by subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.getLast h₁ = L₂.getLast h₂ := by subst h; rfl

/-- `chainEdges` membership decomposition for `xs.flatMap f` with non-empty tiles. -/
lemma mem_chainEdges_flatMap_tiles {α : Type*} (f : α → List (ℤ × ℤ)) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≠ []) →
      ∀ {e : (ℤ × ℤ) × (ℤ × ℤ)}, e ∈ chainEdges (xs.flatMap f) →
        (∃ x ∈ xs, e ∈ chainEdges (f x)) ∨
        (∃ i : ℕ, ∃ hi : i + 1 < xs.length, ∃ h1 : f xs[i] ≠ [], ∃ h2 : f xs[i + 1] ≠ [],
          e = ((f xs[i]).getLast h1, (f xs[i + 1]).head h2))
  | [], _, _, he => by simp at he
  | [x], _, _, he => Or.inl ⟨x, List.mem_cons_self, by simpa using he⟩
  | x :: y :: t, hne, e, he => by
    have hx : f x ≠ [] := hne x List.mem_cons_self
    have hy : f y ≠ [] := hne y (List.mem_cons_of_mem x List.mem_cons_self)
    have ht : (y :: t).flatMap f ≠ [] := by
      rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil hy _
    rw [List.flatMap_cons, chainEdges_append _ _ hx ht] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact Or.inl ⟨x, List.mem_cons_self, he⟩
    · refine Or.inr ⟨0, by simp, hx, hy, Prod.ext rfl ?_⟩
      simp only [List.flatMap_cons]; exact List.head_append_of_ne_nil hy
    · rcases mem_chainEdges_flatMap_tiles f (y :: t)
        (fun z hz ↦ hne z (List.mem_cons_of_mem x hz)) he with ⟨z, hz, he'⟩ | ⟨i, hi, h1, h2, rfl⟩
      · exact Or.inl ⟨z, List.mem_cons_of_mem x hz, he'⟩
      · exact Or.inr ⟨i + 1, by simpa using hi, h1, h2, rfl⟩

/-! ### Arithmetic facts on `properHalfK` and interior strips `properHalfM` -/

/-- Basic inequalities on `properHalfK n` for `12 ≤ n`. -/
lemma properHalfK_spec {n : ℕ} (hn : 12 ≤ n) :
    5 ≤ properHalfK n ∧ 2 * properHalfK n + 2 + n % 2 = n := by
  rw [properHalfK_def]; omega

private def stripPrefix (k y m : ℕ) : List (ℤ × ℤ) :=
  (List.range m).flatMap fun j : ℕ ↦ [((k : ℤ) - j, (y : ℤ)), ((2 * k : ℤ) - j, (y : ℤ) - 1)]

private lemma stripPrefix_length (k y m : ℕ) : (stripPrefix k y m).length = 2 * m := by
  rw [stripPrefix, flatMap_length_eq_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]

private lemma stripPrefix_ne_nil {k y m : ℕ} (hm : 1 ≤ m) : stripPrefix k y m ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, stripPrefix_length]; omega

private lemma stripPrefix_props (k y : ℕ) (hk : 1 ≤ k) (hy : 1 ≤ y) :
    ∀ m : ℕ, (hm1 : 1 ≤ m) → m ≤ k →
      (stripPrefix k y m).head (stripPrefix_ne_nil hm1) = ((k : ℤ), (y : ℤ)) ∧
      (stripPrefix k y m).getLast (stripPrefix_ne_nil hm1) =
        ((2 * (k : ℤ) - ((m - 1 : ℕ) : ℤ)), (y : ℤ) - 1) ∧
      (2 * m - 1) * k ^ 2 ≤ chainSqSum (stripPrefix k y m) ∧
      (∀ e ∈ chainEdges (stripPrefix k y m),
        (e.2.2 - e.1.2).natAbs = 1 ∧
        -2 * e.1.1 - (2 * (k : ℤ) + 1) * e.1.2 ≤ -2 * e.2.1 - (2 * (k : ℤ) + 1) * e.2.2)
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, _ => by
    have hL : stripPrefix k y 1 = [((k : ℤ), (y : ℤ)), ((2 * k : ℤ), (y : ℤ) - 1)] := by
      simp [stripPrefix]
    refine ⟨by simp [hL], by simp [hL], ?_, ?_⟩
    · rw [hL]; simp only [chainSqSum_cons_cons, chainSqSum_singleton, add_zero, edgeSqLen_def]
      have hdx : ((2 * (k : ℤ)) - (k : ℤ)).natAbs = k := by omega
      rw [hdx]; nlinarith
    · intro e he
      rw [hL, chainEdges_cons_cons, chainEdges_singleton, List.mem_singleton] at he; subst he
      exact ⟨by simp, by dsimp; linarith⟩
  | m + 2, _, hm => by
    set pair : List (ℤ × ℤ) :=
      [((k : ℤ) - (m + 1 : ℕ), (y : ℤ)), ((2 * k : ℤ) - (m + 1 : ℕ), (y : ℤ) - 1)]
    have hneP := stripPrefix_ne_nil (k := k) (y := y) (m := m + 1) (by omega)
    have hne_pair : pair ≠ [] := List.cons_ne_nil _ _
    have hEq : stripPrefix k y (m + 2) = stripPrefix k y (m + 1) ++ pair := by
      simp [stripPrefix, List.range_succ, pair]
    obtain ⟨hheadP, hlastP, hsumP, hedgesP⟩ :=
      stripPrefix_props k y hk hy (m + 1) (by omega) (by omega)
    have hpair_sq : k ^ 2 ≤ chainSqSum pair := by
      simp only [pair, chainSqSum_cons_cons, chainSqSum_singleton, add_zero, edgeSqLen_def]
      have hdx : (((2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ)) - ((k : ℤ) - ((m + 1 : ℕ) : ℤ))).natAbs) =
          k := by omega
      rw [hdx]; omega
    have hbridge_sq : k ^ 2 ≤ edgeSqLen ((stripPrefix k y (m + 1)).getLast hneP,
        pair.head hne_pair) := by
      rw [hlastP]; simp only [pair, List.head_cons, edgeSqLen_def]
      have hdx : ((((k : ℤ) - ((m + 1 : ℕ) : ℤ)) -
          (2 * (k : ℤ) - ((m + 1 - 1 : ℕ) : ℤ))).natAbs) = k + 1 := by omega
      rw [hdx]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (head_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _)).trans
        ((List.head_append_of_ne_nil hneP).trans hheadP)
    · rw [getLast_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _),
        List.getLast_append_of_ne_nil _ hne_pair]
      simp [pair, show m + 2 - 1 = m + 1 by omega]
    · rw [hEq, chainSqSum_append _ _ hneP hne_pair]
      have hmul : (2 * (m + 2) - 1) * k ^ 2 = (2 * (m + 1) - 1) * k ^ 2 + k ^ 2 + k ^ 2 := by
        rw [show 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 by omega]; ring
      linarith
    · intro e he
      rw [hEq, chainEdges_append _ _ hneP hne_pair] at he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (he | rfl) | he
      · exact hedgesP e he
      · rw [hlastP]; simp only [pair, List.head_cons]
        exact ⟨by omega, by dsimp; linarith⟩
      · simp only [pair, chainEdges_cons_cons, chainEdges_singleton, List.mem_singleton] at he
        subst he; exact ⟨by dsimp; omega, by dsimp; linarith⟩

/-- Length of `properHalfStrip k y`. -/
lemma properHalfStrip_length (k y : ℕ) : (properHalfStrip k y).length = 2 * k :=
  stripPrefix_length k y k

/-- `properHalfStrip k y` is non-empty when `1 ≤ k`. -/
lemma properHalfStrip_ne_nil {k y : ℕ} (hk : 1 ≤ k) : properHalfStrip k y ≠ [] :=
  stripPrefix_ne_nil hk

/-- Head of `properHalfStrip k y` when `1 ≤ k`. -/
lemma properHalfStrip_head {k y : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) (h : properHalfStrip k y ≠ []) :
    (properHalfStrip k y).head h = ((k : ℤ), (y : ℤ)) :=
  (stripPrefix_props k y hk hy k hk le_rfl).1

/-- Last vertex of `properHalfStrip k y` when `1 ≤ k`. -/
lemma properHalfStrip_getLast {k y : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) (h : properHalfStrip k y ≠ []) :
    (properHalfStrip k y).getLast h = ((k : ℤ) + 1, (y : ℤ) - 1) := by
  have hL := (stripPrefix_props k y hk hy k hk le_rfl).2.1
  change (stripPrefix k y k).getLast (stripPrefix_ne_nil hk) = _ at hL
  rw [show (stripPrefix k y k).getLast (stripPrefix_ne_nil hk) =
      (properHalfStrip k y).getLast h from rfl] at hL
  rw [hL]; exact Prod.ext (by dsimp; omega) rfl

/-- Coordinate specification of `properHalfStrip k y`. -/
lemma mem_properHalfStrip_iff {k y : ℕ} (hk : 1 ≤ k) {p : ℤ × ℤ} :
    p ∈ properHalfStrip k y ↔
      (1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 = y) ∨
        ((k : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 * k ∧ p.2 = y - 1) := by
  rw [properHalfStrip_def, List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hp⟩
    rw [List.mem_range] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · left; exact ⟨by omega, by omega, rfl⟩
    · right; exact ⟨by omega, by omega, rfl⟩
  · rintro (⟨hx1, hxk, hy⟩ | ⟨hxk, hx2k, hy⟩)
    · refine ⟨(k - p.1).toNat, List.mem_range.mpr (by omega), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      left; ext <;> dsimp <;> omega
    · refine ⟨(2 * k - p.1).toNat, List.mem_range.mpr (by omega), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      right; ext <;> dsimp <;> omega

/-- `properHalfStrip k y` has no duplicate vertices. -/
lemma properHalfStrip_nodup (k y : ℕ) : (properHalfStrip k y).Nodup := by
  rw [properHalfStrip_def, List.nodup_flatMap]
  refine ⟨fun j _ ↦ ?_, ?_⟩
  · simp [Prod.mk.injEq]; omega
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hpi hpj
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hpi hpj
    rcases hpi with rfl | rfl <;> rcases hpj with heq | heq <;>
      [have h1 := congrArg Prod.fst heq; have h1 := congrArg Prod.snd heq;
       have h1 := congrArg Prod.snd heq; have h1 := congrArg Prod.fst heq] <;>
      dsimp at h1 <;> omega

/-- Every edge in `properHalfStrip k y` has `|Δy| = 1`, lies inside `[1, 2k] × [y - 1, y]`,
and is monotone along `(-2, -(2k + 1))`. -/
lemma properHalfStrip_edge_props {k y : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ chainEdges (properHalfStrip k y)) :
    IsPrimitiveStep e.1 e.2 ∧
      1 ≤ e.1.1 ∧ e.1.1 ≤ 2 * k ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * k ∧
      (y : ℤ) - 1 ≤ e.1.2 ∧ e.1.2 ≤ y ∧ (y : ℤ) - 1 ≤ e.2.2 ∧ e.2.2 ≤ y ∧
      -2 * e.1.1 - (2 * (k : ℤ) + 1) * e.1.2 ≤ -2 * e.2.1 - (2 * (k : ℤ) + 1) * e.2.2 := by
  have h1 := (stripPrefix_props k y hk hy k hk le_rfl).2.2.2 e he
  have hmem := chainEdges_mem he
  have hm1 := (mem_properHalfStrip_iff hk).mp hmem.1
  have hm2 := (mem_properHalfStrip_iff hk).mp hmem.2
  refine ⟨isPrimitiveStep_of_abs_dy_eq_one h1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1.2⟩ <;>
    rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;> omega

/-- Every `properHalfStrip k y` has squared edge-length sum at least `(2 * k - 1) * k ^ 2`. -/
lemma properHalfStrip_chainSqSum_ge {k y : ℕ} (hk : 1 ≤ k) (hy : 1 ≤ y) :
    (2 * k - 1) * k ^ 2 ≤ chainSqSum (properHalfStrip k y) :=
  (stripPrefix_props k y hk hy k hk le_rfl).2.2.1

/-- Length of `properHalfM n`. -/
lemma properHalfM_length (n : ℕ) :
    (properHalfM n).length = (n - 10) * (2 * properHalfK n) := by
  rw [properHalfM_def, flatMap_length_eq_const _ _ (2 * properHalfK n)
    (fun _ _ ↦ properHalfStrip_length _ _), List.length_range]
  ring

/-- `properHalfM n` is non-empty for `12 ≤ n`. -/
lemma properHalfM_ne_nil {n : ℕ} (hn : 12 ≤ n) : properHalfM n ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, properHalfM_length]
  have hk := (properHalfK_spec hn).1
  have h10 : 0 < n - 10 := by omega
  nlinarith

/-- Head of `properHalfM n` for `12 ≤ n`. -/
lemma properHalfM_head {n : ℕ} (hn : 12 ≤ n) (h : properHalfM n ≠ []) :
    (properHalfM n).head h = ((properHalfK n : ℤ), (n : ℤ) - 4) := by
  have hk := (properHalfK_spec hn).1
  have hM : properHalfM n =
      properHalfStrip (properHalfK n) (n - 4) ++
        (List.range (n - 11)).flatMap fun j : ℕ ↦
          properHalfStrip (properHalfK n) (n - 4 - (j + 1)) := by
    rw [properHalfM_def, show n - 10 = (n - 11) + 1 by omega, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]; simp
  have hne0 := properHalfStrip_ne_nil (y := n - 4) (by omega : 1 ≤ properHalfK n)
  rw [head_eq_of_eq hM h (List.append_ne_nil_of_left_ne_nil hne0 _),
    List.head_append_of_ne_nil hne0, properHalfStrip_head (by omega) (by omega) hne0]
  exact Prod.ext rfl (by dsimp; omega)

/-- Last vertex of `properHalfM n` for `12 ≤ n`. -/
lemma properHalfM_getLast {n : ℕ} (hn : 12 ≤ n) (h : properHalfM n ≠ []) :
    (properHalfM n).getLast h = ((properHalfK n : ℤ) + 1, 6) := by
  have hk := (properHalfK_spec hn).1
  have hM : properHalfM n =
      ((List.range (n - 11)).flatMap fun i : ℕ ↦
        properHalfStrip (properHalfK n) (n - 4 - i)) ++ properHalfStrip (properHalfK n) 7 := by
    rw [properHalfM_def, show n - 10 = (n - 11) + 1 by omega, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, show n - 4 - (n - 11) = 7 by omega]
  have hneL := properHalfStrip_ne_nil (y := 7) (by omega : 1 ≤ properHalfK n)
  rw [getLast_eq_of_eq hM h (List.append_ne_nil_of_right_ne_nil _ hneL),
    List.getLast_append_of_ne_nil _ hneL, properHalfStrip_getLast (by omega) (by omega) hneL]
  norm_num

/-- Coordinate specification of `properHalfM n` for `12 ≤ n`. -/
lemma mem_properHalfM_iff {n : ℕ} (hn : 12 ≤ n) {p : ℤ × ℤ} :
    p ∈ properHalfM n ↔
      (1 ≤ p.1 ∧ p.1 ≤ properHalfK n ∧ 7 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 4) ∨
        ((properHalfK n : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 * properHalfK n ∧
          6 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 5) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfM_def, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [List.mem_range] at hi
    rcases (mem_properHalfStrip_iff (by omega : 1 ≤ properHalfK n)).mp hp with h1 | h2
    · left; exact ⟨h1.1, h1.2.1, by omega, by omega⟩
    · right; exact ⟨h2.1, h2.2.1, by omega, by omega⟩
  · rintro (⟨hx1, hxk, hy7, hyn⟩ | ⟨hxk, hx2k, hy6, hyn⟩)
    · refine ⟨((n : ℤ) - 4 - p.2).toNat, List.mem_range.mpr (by omega), ?_⟩
      exact (mem_properHalfStrip_iff (by omega)).mpr (Or.inl ⟨hx1, hxk, by omega⟩)
    · refine ⟨((n : ℤ) - 5 - p.2).toNat, List.mem_range.mpr (by omega), ?_⟩
      exact (mem_properHalfStrip_iff (by omega)).mpr (Or.inr ⟨hxk, hx2k, by omega⟩)

/-- `properHalfM n` has no duplicate vertices for `12 ≤ n`. -/
lemma properHalfM_nodup {n : ℕ} (hn : 12 ≤ n) : (properHalfM n).Nodup := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfM_def, List.nodup_flatMap]
  refine ⟨fun _ _ ↦ properHalfStrip_nodup _ _, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij p hpi hpj
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range] at hpi hpj
  rcases (mem_properHalfStrip_iff (by omega : 1 ≤ properHalfK n)).mp hpi with h1 | h1 <;>
    rcases (mem_properHalfStrip_iff (by omega : 1 ≤ properHalfK n)).mp hpj with h2 | h2 <;>
    omega

/-- Every edge of `properHalfM n` is primitive, stays in `[1, 2k] × [6, n - 4]`, and either
belongs to a single strip `i` or is the horizontal bridge `((k + 1, n - 5 - i), (k, n - 5 - i))`. -/
lemma properHalfM_edges_spec {n : ℕ} (hn : 12 ≤ n) {e : (ℤ × ℤ) × (ℤ × ℤ)}
    (he : e ∈ chainEdges (properHalfM n)) :
    IsPrimitiveStep e.1 e.2 ∧
      1 ≤ e.1.1 ∧ e.1.1 ≤ 2 * properHalfK n ∧ 1 ≤ e.2.1 ∧ e.2.1 ≤ 2 * properHalfK n ∧
      6 ≤ e.1.2 ∧ e.1.2 ≤ (n : ℤ) - 4 ∧ 6 ≤ e.2.2 ∧ e.2.2 ≤ (n : ℤ) - 4 ∧
      ((∃ i, i < n - 10 ∧ e ∈ chainEdges (properHalfStrip (properHalfK n) (n - 4 - i))) ∨
        (∃ i, i + 1 < n - 10 ∧
          e = (((properHalfK n : ℤ) + 1, ((n - 4 - i : ℕ) : ℤ) - 1),
            ((properHalfK n : ℤ), ((n - 4 - i : ℕ) : ℤ) - 1)))) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfM_def] at he
  rcases mem_chainEdges_flatMap_tiles (fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i))
    (List.range (n - 10)) (fun _ _ ↦ properHalfStrip_ne_nil (by omega)) he with
    ⟨i, hi, hei⟩ | ⟨i, hi, h1, h2, rfl⟩
  · rw [List.mem_range] at hi
    have hsp := properHalfStrip_edge_props (by omega : 1 ≤ properHalfK n) (by omega) hei
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1,
      by omega, by omega, by omega, by omega, Or.inl ⟨i, hi, hei⟩⟩
  · simp only [List.length_range, List.getElem_range] at hi h1 h2 ⊢
    rw [properHalfStrip_getLast (by omega) (by omega) h1,
      properHalfStrip_head (by omega) (by omega) h2]
    have hy : ((n - 4 - (i + 1) : ℕ) : ℤ) = ((n - 4 - i : ℕ) : ℤ) - 1 := by omega
    rw [hy]
    refine ⟨isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega), by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, Or.inr ⟨i, hi, rfl⟩⟩

/-- No two edges in `properHalfM n` cross strictly in their interiors. -/
lemma properHalfM_nocross {n : ℕ} (hn : 12 ≤ n)
    {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)} (he₁ : e₁ ∈ chainEdges (properHalfM n))
    (he₂ : e₂ ∈ chainEdges (properHalfM n)) : ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  have hk := (properHalfK_spec hn).1
  have h1 := (properHalfM_edges_spec hn he₁).2.2.2.2.2.2.2.2.2
  have h2 := (properHalfM_edges_spec hn he₂).2.2.2.2.2.2.2.2.2
  rcases h1 with ⟨i, hi, hei⟩ | ⟨i, hi, rfl⟩ <;> rcases h2 with ⟨j, hj, hej⟩ | ⟨j, hj, rfl⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · have hsi := properHalfStrip_edge_props (y := n - 4 - i) (by omega) (by omega) hei
      have hsj := properHalfStrip_edge_props (y := n - 4 - j) (by omega) (by omega) hej
      exact not_latticeSegmentsCross_of_y_ge (by omega)
    · refine chainEdges_noncrossing_of_linear_mono (-2) (-(2 * (properHalfK n : ℤ) + 1))
        (Or.inl (by decide)) (properHalfStrip (properHalfK n) (n - 4 - i)) (fun e he ↦ ?_)
        e₁ hei e₂ hej
      have hp := (properHalfStrip_edge_props (by omega) (by omega) he).2.2.2.2.2.2.2.2.2
      linarith
    · have hsi := properHalfStrip_edge_props (y := n - 4 - i) (by omega) (by omega) hei
      have hsj := properHalfStrip_edge_props (y := n - 4 - j) (by omega) (by omega) hej
      exact not_latticeSegmentsCross_of_y_le (by omega)
  · have hsi := properHalfStrip_edge_props (y := n - 4 - i) (by omega) (by omega) hei
    by_cases hij : i ≤ j
    · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
  · have hsj := properHalfStrip_edge_props (y := n - 4 - j) (by omega) (by omega) hej
    by_cases hij : j ≤ i
    · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_shared (Or.inl rfl)
    · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)

/-- Interior comb squared edge-length lower bound:
`(n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤ chainSqSum (properHalfM n)`. -/
lemma properHalfM_chainSqSum_ge {n : ℕ} (hn : 12 ≤ n) :
    (n - 10) * (2 * properHalfK n - 1) * (properHalfK n) ^ 2 ≤ chainSqSum (properHalfM n) := by
  have hk := (properHalfK_spec hn).1
  rw [properHalfM_def]
  have hgen : ∀ m : ℕ, m ≤ n - 10 →
      m * ((2 * properHalfK n - 1) * (properHalfK n) ^ 2) ≤
        chainSqSum
          ((List.range m).flatMap fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hsub := ih (by omega)
      have hstrip := properHalfStrip_chainSqSum_ge (k := properHalfK n) (y := n - 4 - m)
        (by omega) (by omega)
      have hadd := chainSqSum_add_le_append
        ((List.range m).flatMap fun i : ℕ ↦ properHalfStrip (properHalfK n) (n - 4 - i))
        (properHalfStrip (properHalfK n) (n - 4 - m))
      calc (m + 1) * ((2 * properHalfK n - 1) * (properHalfK n) ^ 2)
          = m * ((2 * properHalfK n - 1) * (properHalfK n) ^ 2) +
              (2 * properHalfK n - 1) * (properHalfK n) ^ 2 := by ring
        _ ≤ _ := Nat.add_le_add hsub hstrip |>.trans hadd
  simpa [Nat.mul_assoc] using hgen (n - 10) le_rfl

private lemma block_length_eq {n : ℕ} (hn : 12 ≤ n) :
    (properHalfBotSaw n).length = 2 * (properHalfK n - 2) ∧
    properHalfBotBL.length = 11 ∧
    (properHalfBotH4 n).length = 4 * (properHalfK n - 3) ∧
    (properHalfMidBot n).length = 9 ∧
    (properHalfBotH5 n).length = 5 * (properHalfK n - 1) ∧
    (properHalfBotBR n).length = (if n % 2 = 0 then 11 else 16) ∧
    (properHalfRight n).length = (if n % 2 = 0 then 2 * (n - 9) else 3 * (n - 9)) ∧
    (properHalfTopTR n).length = (if n % 2 = 0 then 12 else 16) ∧
    (properHalfTopH5 n).length = 5 * (properHalfK n - 1) ∧
    (properHalfMidTopA n).length = 1 ∧
    (properHalfTopSawHi n).length = 2 * (properHalfK n - 3) ∧
    (properHalfTopTL n).length = 8 ∧
    (properHalfTopSawLo n).length = 2 * (properHalfK n - 3) ∧
    (properHalfMidTopB n).length = 4 := by
  have hk := (properHalfK_spec hn).1
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [properHalfBotSaw_def, flatMap_length_eq_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]
  · rw [properHalfBotH4_def, flatMap_length_eq_const _ _ 4 (fun _ _ ↦ rfl), List.length_range']
  · simp [properHalfMidBot_def, shiftList_def]
  · rw [properHalfBotH5_def, flatMap_length_eq_const _ _ 5 (fun _ _ ↦ rfl), List.length_range']
  · rw [properHalfBotBR_def]; split_ifs <;> simp [shiftList_def]
  · rw [properHalfRight_def]; split_ifs
    · rw [flatMap_length_eq_const _ _ 2 (fun _ _ ↦ rfl), List.length_range']
    · rw [flatMap_length_eq_const _ _ 6 (fun _ _ ↦ rfl), List.length_range]; omega
  · rw [properHalfTopTR_def]; split_ifs <;> simp [shiftList_def]
  · rw [properHalfTopH5_def, flatMap_length_eq_const _ _ 5 (fun _ _ ↦ rfl), List.length_range]
  · rw [properHalfTopSawHi_def, flatMap_length_eq_const _ _ 2 (fun _ _ ↦ rfl), List.length_range]
  · simp [properHalfTopTL_def, shiftList_def]
  · rw [properHalfTopSawLo_def, flatMap_length_eq_const _ _ 2 (fun _ _ ↦ rfl), List.length_range']
  · simp [properHalfMidTopB_def, shiftList_def]

/-- Total vertex count of `properHalfVertices n` equals `n * n` for `12 ≤ n`. -/
theorem properHalfVertices_length {n : ℕ} (hn : 12 ≤ n) :
    (properHalfVertices n).length = n * n := by
  have hk := properHalfK_spec hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := block_length_eq hn
  have hM := properHalfM_length n
  rw [properHalfVertices_def]
  simp only [List.length_append, hM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte]
    zify [hk.1, show 10 ≤ n by omega, show 9 ≤ n by omega, show 2 ≤ properHalfK n by omega,
      show 3 ≤ properHalfK n by omega, show 1 ≤ properHalfK n by omega]
    have hnk : (n : ℤ) = 2 * (properHalfK n : ℤ) + 2 := by omega
    rw [hnk]; ring
  · simp only [he, ↓reduceIte]
    zify [hk.1, show 10 ≤ n by omega, show 9 ≤ n by omega, show 2 ≤ properHalfK n by omega,
      show 3 ≤ properHalfK n by omega, show 1 ≤ properHalfK n by omega]
    have hnk : (n : ℤ) = 2 * (properHalfK n : ℤ) + 3 := by omega
    rw [hnk]; ring

end Papers.arxiv_2311_03011

