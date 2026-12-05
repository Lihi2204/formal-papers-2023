module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.GridFamilies
public import Papers.arxiv_2301_01696.TreePrimrec

import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Section 4.2 (Unbounded Star Number): Quotient Pattern `Q_star`, Certificate, and Finder

This module defines the Section 4.2 quotient pattern `starQ k d` (`def:Qstar`,
`Pictures/QStars.pdf`) built from `hexWall k` (`N = 4 * k^2` vertices, `3`-edge-coloured by
`hexWallNbr`), its valid `k × k` grid-minor certificate `starQCert k d`, the core substitution map
`def:taustar` (`Pictures/Fracture_Stars.pdf`, with the source typo `i ∈ {2,4,5}` corrected to
`i ∈ {2,4,6}`), and the primitive-recursive witness finder `findCaseStar`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Vertex Addressing and Pattern Graph `starQ k d` (`def:Qstar`) -/

section StarPattern

/-- Horizontal spine stride `3 * (d - 1) + 1` per `hexWall` vertex (`d ≥ 3`). -/
@[expose]
def starSpineStride (d : ℕ) : ℕ := 3 * (d - 1) + 1

theorem starSpineStride_def (d : ℕ) :
    starSpineStride d = (3 * (d - 1) + 1) := rfl

/-- Spine vertex `t ∈ [0, 3*(d - 1)]` of the gadget for `v < (2k)^2`. -/
@[expose]
def starSpineVert (d v t : ℕ) : ℕ := v * starSpineStride d + t

theorem starSpineVert_def (d v t : ℕ) :
    starSpineVert d v t = (v * starSpineStride d + t) := rfl

/-- Internal leg vertex `t ∈ [1, d - 2]` on leg `i ∈ {0, 1, 2}` of gadget `v < (2k)^2`. -/
@[expose]
def starLegVert (k d v i t : ℕ) : ℕ :=
  2 * k * (2 * k) * starSpineStride d + (3 * v + i) * (d - 2) + (t - 1)

theorem starLegVert_def (k d v i t : ℕ) :
    starLegVert k d v i t = (
      2 * k * (2 * k) * starSpineStride d + (3 * v + i) * (d - 2) + (t - 1)) := rfl

/-- Shared edge-midpoint vertex for edge `{v, hexWallNbr k v i}` of colour `i ∈ {0, 1, 2}`
(taking `i : ℕ`, defaulting `i ≥ 3` to `0` for clean `Primrec` manipulation). -/
@[expose]
def starMidVertNat (k d v i : ℕ) : ℕ :=
  let N := 2 * k * (2 * k)
  let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
  let u := hexWallNbr k v fi
  N * starSpineStride d + 3 * N * (d - 2) + 3 * min v u + i

theorem starMidVertNat_eq {k d v i : ℕ} (hi : i < 3) :
    starMidVertNat k d v i =
      2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2) +
        3 * min v (hexWallNbr k v ⟨i, hi⟩) + i := by
  simp [starMidVertNat, hi]

theorem starMidVertNat_symm {k d v i : ℕ} (hk : 2 ≤ k) (hv : v < 2 * k * (2 * k)) (hi : i < 3) :
    starMidVertNat k d (hexWallNbr k v ⟨i, hi⟩) i = starMidVertNat k d v i := by
  rw [starMidVertNat_eq hi, starMidVertNat_eq hi, hexWallNbr_invol hk hv ⟨i, hi⟩, Nat.min_comm]

theorem starMidVertNat_eq_iff {k d v₁ v₂ i₁ i₂ : ℕ} (hk : 2 ≤ k)
    (hv₁ : v₁ < 2 * k * (2 * k)) (hv₂ : v₂ < 2 * k * (2 * k)) (hi₁ : i₁ < 3) (hi₂ : i₂ < 3) :
    starMidVertNat k d v₁ i₁ = starMidVertNat k d v₂ i₂ ↔
      i₁ = i₂ ∧ (v₁ = v₂ ∨ v₁ = hexWallNbr k v₂ ⟨i₂, hi₂⟩) := by
  rw [starMidVertNat_eq hi₁, starMidVertNat_eq hi₂]
  constructor
  · intro heq
    have hrem : (3 * min v₁ (hexWallNbr k v₁ ⟨i₁, hi₁⟩) + i₁) % 3 =
        (3 * min v₂ (hexWallNbr k v₂ ⟨i₂, hi₂⟩) + i₂) % 3 := by
      have : 3 * min v₁ (hexWallNbr k v₁ ⟨i₁, hi₁⟩) + i₁ =
          3 * min v₂ (hexWallNbr k v₂ ⟨i₂, hi₂⟩) + i₂ := by omega
      rw [this]
    have hi : i₁ = i₂ := by omega
    subst hi
    have hmin : min v₁ (hexWallNbr k v₁ ⟨i₁, hi₁⟩) = min v₂ (hexWallNbr k v₂ ⟨i₁, hi₁⟩) := by omega
    refine ⟨rfl, ?_⟩
    rcases min_choice v₁ (hexWallNbr k v₁ ⟨i₁, hi₁⟩) with h1 | h1 <;>
      rcases min_choice v₂ (hexWallNbr k v₂ ⟨i₁, hi₁⟩) with h2 | h2
    · left; omega
    · right; omega
    · right
      have : hexWallNbr k v₁ ⟨i₁, hi₁⟩ = v₂ := by omega
      rw [← this, hexWallNbr_invol hk hv₁ ⟨i₁, hi₁⟩]
    · left
      have : hexWallNbr k v₁ ⟨i₁, hi₁⟩ = hexWallNbr k v₂ ⟨i₁, hi₁⟩ := by omega
      have := congrArg (fun x => hexWallNbr k x ⟨i₁, hi₁⟩) this
      simpa only [hexWallNbr_invol hk hv₁, hexWallNbr_invol hk hv₂] using this
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · rw [hexWallNbr_invol hk hv₂ ⟨i₁, hi₁⟩, Nat.min_comm]

/-- Quotient pattern graph `Q_star(k, d)` (`def:Qstar`, `Pictures/QStars.pdf`) for `k ≥ 2`,
`d ≥ 3`. -/
@[expose]
def starQ (k d : ℕ) : Graph :=
  let N := 2 * k * (2 * k)
  let H := starSpineStride d
  let spineVerts := (List.range N).flatMap fun v =>
    (List.range H).map fun t => starSpineVert d v t
  let legVerts := (List.range N).flatMap fun v =>
    (List.range 3).flatMap fun i =>
      (List.range (d - 2)).map fun s => starLegVert k d v i (s + 1)
  let midVerts := (List.range N).flatMap fun v =>
    (List.range 3).filterMap fun i =>
      let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
      if v < hexWallNbr k v fi then some (starMidVertNat k d v i) else none
  let spineEdges := (List.range N).flatMap fun v =>
    (List.range (3 * (d - 1))).map fun t => (starSpineVert d v t, starSpineVert d v (t + 1))
  let legEdges := (List.range N).flatMap fun v =>
    (List.range 3).flatMap fun i =>
      [(starSpineVert d v (i * (d - 1) + 1), starLegVert k d v i 1)] ++
      ((List.range (d - 3)).map fun s =>
        (starLegVert k d v i (s + 1), starLegVert k d v i (s + 2))) ++
      [(starLegVert k d v i (d - 2), starMidVertNat k d v i)]
  ⟨spineVerts ++ legVerts ++ midVerts, spineEdges ++ legEdges⟩

/-- Valid `k × k` grid-minor certificate inside `starQ k d` (`k ≥ 2`, `d ≥ 3`). -/
@[expose]
def starQCert (k d : ℕ) : GridMinorCert :=
  let m := 2 * k
  let H := starSpineStride d
  let bagOf (v : ℕ) (coord : ℕ × ℕ) : List (ℕ × (ℕ × ℕ)) :=
    ((List.range H).map fun t => (starSpineVert d v t, coord)) ++
    ((List.range 3).flatMap fun i =>
      (List.range (d - 2)).map fun s => (starLegVert k d v i (s + 1), coord)) ++
    ((List.range 3).filterMap fun i =>
      let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
      let u := hexWallNbr k v fi
      if v < u || decide (k ≤ u / m) then some (starMidVertNat k d v i, coord) else none)
  let cells := (List.range k).flatMap fun r =>
    (List.range k).flatMap fun c =>
      bagOf (r * m + 2 * c) (r, c) ++ bagOf (r * m + (2 * c + 1)) (r, c)
  ⟨starQ k d, k, cells⟩

/-- The `6 * N` length-`d` rays of `T` mapped to `starQ k d` (`def:gamma_gammaE_stars`).
Here `rays` has length `6 * N`, where `rays[6 * v + m]` is `[s, r^1, ..., r^d]` (`d + 1` vertices);
`starCoreMap` drops `s` and maps `r^1, ..., r^d` onto path `P_v^{m+1}` of `starQ k d`. -/
@[expose]
def starRayImg (k d v m step : ℕ) : ℕ :=
  if m = 0 then starSpineVert d v step
  else if m = 1 then
    if step = 0 then starSpineVert d v 1
    else if step + 1 < d then starLegVert k d v 0 step
    else starMidVertNat k d v 0
  else if m = 2 then starSpineVert d v (d - 1 + step)
  else if m = 3 then
    if step = 0 then starSpineVert d v d
    else if step + 1 < d then starLegVert k d v 1 step
    else starMidVertNat k d v 1
  else if m = 4 then starSpineVert d v (2 * (d - 1) + step)
  else
    if step = 0 then starSpineVert d v (2 * (d - 1) + 1)
    else if step + 1 < d then starLegVert k d v 2 step
    else starMidVertNat k d v 2

theorem starRayImg_def (k d v m step : ℕ) :
    starRayImg k d v m step = (
      if m = 0 then starSpineVert d v step
      else if m = 1 then
        if step = 0 then starSpineVert d v 1
        else if step + 1 < d then starLegVert k d v 0 step
        else starMidVertNat k d v 0
      else if m = 2 then starSpineVert d v (d - 1 + step)
      else if m = 3 then
        if step = 0 then starSpineVert d v d
        else if step + 1 < d then starLegVert k d v 1 step
        else starMidVertNat k d v 1
      else if m = 4 then starSpineVert d v (2 * (d - 1) + step)
      else
        if step = 0 then starSpineVert d v (2 * (d - 1) + 1)
        else if step + 1 < d then starLegVert k d v 2 step
        else starMidVertNat k d v 2) := rfl

/-- Core substitution map `coreMap : List (ℕ × ℕ)` for Section 4.2 (`def:gamma_gammaE_stars`). -/
@[expose]
def starCoreMap (k d : ℕ) (rays : List (List ℕ)) : List (ℕ × ℕ) :=
  let N := 2 * k * (2 * k)
  (List.range N).flatMap fun v =>
    (List.range 6).flatMap fun m =>
      let r := rays.getD (6 * v + m) []
      (List.range d).map fun step => (r.getD (step + 1) 0, starRayImg k d v m step)

theorem starCoreMap_def (k d : ℕ) (rays : List (List ℕ)) :
    starCoreMap k d rays = (
      let N := 2 * k * (2 * k)
      (List.range N).flatMap fun v =>
        (List.range 6).flatMap fun m =>
          let r := rays.getD (6 * v + m) []
          (List.range d).map fun step => (r.getD (step + 1) 0, starRayImg k d v m step)) := rfl

/-- Witness finder for Section 4.2: searches `d ∈ [3, |V(T)|]` and `s ∈ graphVerts T` for a source
with at least `6 * (2k)^2` rays of length `d`, returning `(starQCert k d, starCoreMap k d rays)`. -/
@[expose]
def findCaseStar (p : ℕ × Graph) : Option (GridMinorCert × List (ℕ × ℕ)) :=
  let k := p.1
  let T := p.2
  let N := 2 * k * (2 * k)
  let need := 6 * N
  let n := (graphVerts T).length
  if decide (2 ≤ k) then
    (List.range (n + 1)).findSome? fun d =>
      if decide (3 ≤ d) then
        (graphVerts T).findSome? fun s =>
          let rays := (treeNbrs T s).filterMap fun w =>
            match rayEndLen T s w with
            | some path => if path.length = d + 1 then some path else none
            | none => none
          if decide (need ≤ rays.length) then
            some (starQCert k d, starCoreMap k d rays)
          else none
      else none
  else none

theorem findCaseStar_def (p : ℕ × Graph) :
    findCaseStar p = (
      let k := p.1
      let T := p.2
      let N := 2 * k * (2 * k)
      let need := 6 * N
      let n := (graphVerts T).length
      if decide (2 ≤ k) then
        (List.range (n + 1)).findSome? fun d =>
          if decide (3 ≤ d) then
            (graphVerts T).findSome? fun s =>
              let rays := (treeNbrs T s).filterMap fun w =>
                match rayEndLen T s w with
                | some path => if path.length = d + 1 then some path else none
                | none => none
              if decide (need ≤ rays.length) then
                some (starQCert k d, starCoreMap k d rays)
              else none
          else none
      else none) := rfl

end StarPattern

/-! ### 2. Structure of `starQ k d` and Validity of `starQCert k d` -/

section StarQProps

theorem starSpineVert_lt {k d v t : ℕ} (hv : v < 2 * k * (2 * k)) (ht : t < starSpineStride d) :
    starSpineVert d v t < 2 * k * (2 * k) * starSpineStride d := by
  unfold starSpineVert
  have h1 : v + 1 ≤ 2 * k * (2 * k) := hv
  have h2 : (v + 1) * starSpineStride d ≤ 2 * k * (2 * k) * starSpineStride d :=
    Nat.mul_le_mul_right _ h1
  nlinarith

theorem starLegVert_bounds {k d v i t : ℕ} (_hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hi : i < 3) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2) :
    2 * k * (2 * k) * starSpineStride d ≤ starLegVert k d v i t ∧
    starLegVert k d v i t <
      2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2) := by
  unfold starLegVert
  have h1 : 3 * v + i + 1 ≤ 3 * (2 * k * (2 * k)) := by omega
  have h2 : (3 * v + i + 1) * (d - 2) ≤ 3 * (2 * k * (2 * k)) * (d - 2) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (3 * v + i + 1) * (d - 2) = (3 * v + i) * (d - 2) + (d - 2) := by ring
  constructor
  · omega
  · omega

theorem starMidVertNat_ge (k d v i : ℕ) :
    2 * k * (2 * k) * starSpineStride d + 3 * (2 * k * (2 * k)) * (d - 2) ≤
      starMidVertNat k d v i := by
  unfold starMidVertNat; dsimp only; omega

theorem starSpineVert_inj {d v₁ v₂ t₁ t₂ : ℕ}
    (ht₁ : t₁ < starSpineStride d) (ht₂ : t₂ < starSpineStride d)
    (heq : starSpineVert d v₁ t₁ = starSpineVert d v₂ t₂) : v₁ = v₂ ∧ t₁ = t₂ := by
  unfold starSpineVert at heq
  have hS : 0 < starSpineStride d := by unfold starSpineStride; omega
  have hd1 : (v₁ * starSpineStride d + t₁) / starSpineStride d = v₁ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt ht₁, zero_add]
  have hd2 : (v₂ * starSpineStride d + t₂) / starSpineStride d = v₂ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt ht₂, zero_add]
  have hv : v₁ = v₂ := by rw [← hd1, ← hd2, heq]
  subst hv
  exact ⟨rfl, by omega⟩

theorem starLegVert_inj {k d v₁ v₂ i₁ i₂ t₁ t₂ : ℕ} (_hd : 3 ≤ d)
    (hi₁ : i₁ < 3) (hi₂ : i₂ < 3) (ht₁1 : 1 ≤ t₁) (ht₁2 : t₁ ≤ d - 2)
    (ht₂1 : 1 ≤ t₂) (ht₂2 : t₂ ≤ d - 2)
    (heq : starLegVert k d v₁ i₁ t₁ = starLegVert k d v₂ i₂ t₂) :
    v₁ = v₂ ∧ i₁ = i₂ ∧ t₁ = t₂ := by
  unfold starLegVert at heq
  have hsub : (3 * v₁ + i₁) * (d - 2) + (t₁ - 1) = (3 * v₂ + i₂) * (d - 2) + (t₂ - 1) := by omega
  have hD : 0 < d - 2 := by omega
  have hd1 : ((3 * v₁ + i₁) * (d - 2) + (t₁ - 1)) / (d - 2) = 3 * v₁ + i₁ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_of_lt (by omega : t₁ - 1 < d - 2), zero_add]
  have hd2 : ((3 * v₂ + i₂) * (d - 2) + (t₂ - 1)) / (d - 2) = 3 * v₂ + i₂ := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hD,
      Nat.div_eq_of_lt (by omega : t₂ - 1 < d - 2), zero_add]
  have hvi : 3 * v₁ + i₁ = 3 * v₂ + i₂ := by rw [← hd1, ← hd2, hsub]
  have h1 : v₁ = v₂ ∧ i₁ = i₂ := ⟨by omega, by omega⟩
  rcases h1 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, by omega⟩

theorem hexWallNbr_lt {k u : ℕ} (hk : 2 ≤ k) (hu : u < 2 * k * (2 * k)) (i : Fin 3) :
    hexWallNbr k u i < 2 * k * (2 * k) :=
  ((hexWall_adj_iff hk).mp (hexWallNbr_adj hk hu i)).2.1

theorem hexWallNbr_ne {k u : ℕ} (hk : 2 ≤ k) (hu : u < 2 * k * (2 * k)) (i : Fin 3) :
    hexWallNbr k u i ≠ u :=
  ((hexWall k).toSimpleGraph.ne_of_adj (hexWallNbr_adj hk hu i)).symm

theorem starQ_mem_vertices_iff {k d q : ℕ} (hk : 2 ≤ k) (_hd : 3 ≤ d) :
    q ∈ (starQ k d).vertices ↔
      (∃ v < 2 * k * (2 * k), ∃ t < starSpineStride d, q = starSpineVert d v t) ∨
      (∃ v < 2 * k * (2 * k), ∃ i < 3, ∃ t, 1 ≤ t ∧ t ≤ d - 2 ∧ q = starLegVert k d v i t) ∨
      (∃ v < 2 * k * (2 * k), ∃ i < 3, q = starMidVertNat k d v i) := by
  unfold starQ
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ((⟨v, hv, t, ht, rfl⟩ | ⟨v, hv, i, hi, s, hs, rfl⟩) | ⟨v, hv, i, hi, hmid⟩)
    · exact Or.inl ⟨v, hv, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hv, i, hi, s + 1, by omega, by omega, rfl⟩)
    · split_ifs at hmid
      simp only [Option.some.injEq] at hmid
      exact Or.inr (Or.inr ⟨v, hv, i, hi, hmid.symm⟩)
  · rintro (⟨v, hv, t, ht, rfl⟩ | ⟨v, hv, i, hi, t, ht1, ht2, rfl⟩ | ⟨v, hv, i, hi, rfl⟩)
    · exact Or.inl (Or.inl ⟨v, hv, t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, i, hi, t - 1, by omega, by
        rw [Nat.sub_add_cancel ht1]⟩)
    · right
      set u := hexWallNbr k v ⟨i, hi⟩
      have hu : u < 2 * k * (2 * k) := hexWallNbr_lt hk hv ⟨i, hi⟩
      have hne : u ≠ v := hexWallNbr_ne hk hv ⟨i, hi⟩
      rcases lt_or_gt_of_ne hne.symm with hlt | hgt
      · refine ⟨v, hv, i, hi, ?_⟩
        simp [hi, u, hlt]
      · refine ⟨u, hu, i, hi, ?_⟩
        have hinv : hexWallNbr k u ⟨i, hi⟩ = v := hexWallNbr_invol hk hv ⟨i, hi⟩
        simp only [hi, ↓reduceDIte, hinv, hgt, ↓reduceIte, Option.some.injEq]
        exact starMidVertNat_symm hk hv hi

/-- Direct-edge membership in `(starQ k d).edges`. -/
theorem starQ_mem_edges_iff {k d a b : ℕ} (hd : 3 ≤ d) :
    (a, b) ∈ (starQ k d).edges ↔
      (∃ v < 2 * k * (2 * k), ∃ t < 3 * (d - 1),
        a = starSpineVert d v t ∧ b = starSpineVert d v (t + 1)) ∨
      (∃ v < 2 * k * (2 * k), ∃ i < 3,
        (a = starSpineVert d v (i * (d - 1) + 1) ∧ b = starLegVert k d v i 1) ∨
        (∃ t, 1 ≤ t ∧ t + 1 ≤ d - 2 ∧
          a = starLegVert k d v i t ∧ b = starLegVert k d v i (t + 1)) ∨
        (a = starLegVert k d v i (d - 2) ∧ b = starMidVertNat k d v i)) := by
  unfold starQ
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro (⟨v, hv, t, ht, ha, hb⟩ | ⟨v, hv, i, hi, (⟨ha, hb⟩ | ⟨s, hs, ha, hb⟩) | ⟨ha, hb⟩⟩)
    · exact Or.inl ⟨v, hv, t, ht, ha.symm, hb.symm⟩
    · exact Or.inr ⟨v, hv, i, hi, Or.inl ⟨ha, hb⟩⟩
    · exact Or.inr ⟨v, hv, i, hi, Or.inr (Or.inl ⟨s + 1, by omega, by omega, ha.symm, hb.symm⟩)⟩
    · exact Or.inr ⟨v, hv, i, hi, Or.inr (Or.inr ⟨ha, hb⟩)⟩
  · rintro (⟨v, hv, t, ht, rfl, rfl⟩ |
      ⟨v, hv, i, hi, ⟨rfl, rfl⟩ | ⟨t, ht1, ht2, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨v, hv, t, ht, rfl, rfl⟩
    · exact Or.inr ⟨v, hv, i, hi, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · refine Or.inr ⟨v, hv, i, hi, Or.inl (Or.inr ⟨t - 1, by omega, ?_, ?_⟩)⟩
      · rw [Nat.sub_add_cancel ht1]
      · rw [show t - 1 + 2 = t + 1 by omega]
    · exact Or.inr ⟨v, hv, i, hi, Or.inr ⟨rfl, rfl⟩⟩

theorem starQ_adj_spine {k d v t : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (ht : t < 3 * (d - 1)) :
    (starQ k d).toSimpleGraph.Adj (starSpineVert d v t) (starSpineVert d v (t + 1)) := by
  refine ⟨?_, Or.inl ((starQ_mem_edges_iff hd).mpr (Or.inl ⟨v, hv, t, ht, rfl, rfl⟩))⟩
  unfold starSpineVert; omega

theorem starQ_adj_spine_leg {k d v i : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hi : i < 3) :
    (starQ k d).toSimpleGraph.Adj (starSpineVert d v (i * (d - 1) + 1))
      (starLegVert k d v i 1) := by
  have hmul : i * (d - 1) ≤ 2 * (d - 1) := Nat.mul_le_mul_right _ (by omega)
  have h1 := starSpineVert_lt hv
    (by unfold starSpineStride; omega : i * (d - 1) + 1 < starSpineStride d)
  have h2 := (starLegVert_bounds hd hv hi le_rfl (by omega)).1
  exact ⟨by omega, Or.inl ((starQ_mem_edges_iff hd).mpr
    (Or.inr ⟨v, hv, i, hi, Or.inl ⟨rfl, rfl⟩⟩))⟩

theorem starQ_adj_leg_step {k d v i t : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hi : i < 3) (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ d - 2) :
    (starQ k d).toSimpleGraph.Adj (starLegVert k d v i t) (starLegVert k d v i (t + 1)) := by
  refine ⟨?_, Or.inl ((starQ_mem_edges_iff hd).mpr
    (Or.inr ⟨v, hv, i, hi, Or.inr (Or.inl ⟨t, ht1, ht2, rfl, rfl⟩)⟩))⟩
  unfold starLegVert; omega

theorem starQ_adj_leg_mid {k d v i : ℕ} (hd : 3 ≤ d)
    (hv : v < 2 * k * (2 * k)) (hi : i < 3) :
    (starQ k d).toSimpleGraph.Adj (starLegVert k d v i (d - 2)) (starMidVertNat k d v i) := by
  have h1 := (starLegVert_bounds hd hv hi (by omega) le_rfl).2
  have h2 := starMidVertNat_ge k d v i
  exact ⟨by omega, Or.inl ((starQ_mem_edges_iff hd).mpr
    (Or.inr ⟨v, hv, i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))⟩

theorem starQ_noIso {k d : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d) :
    NoIsolated (starQ k d).induced := by
  rintro ⟨q, hq⟩
  rcases (starQ_mem_vertices_iff hk hd).mp hq with
    ⟨v, hv, t, ht, rfl⟩ | ⟨v, hv, i, hi, t, ht1, ht2, rfl⟩ | ⟨v, hv, i, hi, rfl⟩
  · by_cases hlt : t < 3 * (d - 1)
    · exact ⟨⟨starSpineVert d v (t + 1), (starQ_mem_vertices_iff hk hd).mpr
        (Or.inl ⟨v, hv, t + 1, by unfold starSpineStride at *; omega, rfl⟩)⟩,
        starQ_adj_spine hd hv hlt⟩
    · have htpos : 1 ≤ t := by unfold starSpineStride at ht; omega
      exact ⟨⟨starSpineVert d v (t - 1), (starQ_mem_vertices_iff hk hd).mpr
        (Or.inl ⟨v, hv, t - 1, by omega, rfl⟩)⟩,
        by
          have h := starQ_adj_spine (k := k) hd hv (t := t - 1)
            (by unfold starSpineStride at ht; omega)
          rw [Nat.sub_add_cancel htpos] at h
          exact h.symm⟩
  · by_cases hlt : t + 1 ≤ d - 2
    · exact ⟨⟨starLegVert k d v i (t + 1), (starQ_mem_vertices_iff hk hd).mpr
        (Or.inr (Or.inl ⟨v, hv, i, hi, t + 1, by omega, hlt, rfl⟩))⟩,
        starQ_adj_leg_step hd hv hi ht1 hlt⟩
    · have hteq : t = d - 2 := by omega
      subst hteq
      exact ⟨⟨starMidVertNat k d v i, (starQ_mem_vertices_iff hk hd).mpr
        (Or.inr (Or.inr ⟨v, hv, i, hi, rfl⟩))⟩, starQ_adj_leg_mid hd hv hi⟩
  · exact ⟨⟨starLegVert k d v i (d - 2), (starQ_mem_vertices_iff hk hd).mpr
      (Or.inr (Or.inl ⟨v, hv, i, hi, d - 2, by omega, le_rfl, rfl⟩))⟩,
      (starQ_adj_leg_mid hd hv hi).symm⟩

private theorem starQCert_mem_cell_iff {k d q r c : ℕ} (_hk : 2 ≤ k) (_hd : 3 ≤ d) :
    (q, (r, c)) ∈ (starQCert k d).cell ↔
      r < k ∧ c < k ∧
      ∃ v, (v = r * (2 * k) + 2 * c ∨ v = r * (2 * k) + (2 * c + 1)) ∧
        ((∃ t < starSpineStride d, q = starSpineVert d v t) ∨
         (∃ i < 3, ∃ t, 1 ≤ t ∧ t ≤ d - 2 ∧ q = starLegVert k d v i t) ∨
         (∃ (i : ℕ) (hi : i < 3), (v < hexWallNbr k v ⟨i, hi⟩ ∨
            k ≤ hexWallNbr k v ⟨i, hi⟩ / (2 * k)) ∧
            q = starMidVertNat k d v i)) := by
  unfold starQCert
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c', hc', hbag | hbag⟩
    · rcases hbag with (⟨t, ht, hq, rfl, rfl⟩ | ⟨i, hi, s, hs, hq, rfl, rfl⟩) | ⟨i, hi, hmid⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl, Or.inl ⟨t, ht, hq.symm⟩⟩
      · exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl,
          Or.inr (Or.inl ⟨i, hi, s + 1, by omega, by omega, hq.symm⟩)⟩
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨hq, rfl, rfl⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact ⟨hr', hc', r' * (2 * k) + 2 * c', Or.inl rfl, Or.inr (Or.inr ⟨i, hi, hcnd, hq.symm⟩)⟩
    · rcases hbag with (⟨t, ht, hq, rfl, rfl⟩ | ⟨i, hi, s, hs, hq, rfl, rfl⟩) | ⟨i, hi, hmid⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl, Or.inl ⟨t, ht, hq.symm⟩⟩
      · exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inl ⟨i, hi, s + 1, by omega, by omega, hq.symm⟩)⟩
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq, Prod.mk.injEq] at hmid
        rcases hmid with ⟨hq, rfl, rfl⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact ⟨hr', hc', r' * (2 * k) + (2 * c' + 1), Or.inr rfl,
          Or.inr (Or.inr ⟨i, hi, hcnd, hq.symm⟩)⟩
  · rintro ⟨hr, hc, v, rfl | rfl, ⟨t, ht, rfl⟩ | ⟨i, hi, t, ht1, ht2, rfl⟩ | ⟨i, hi, hcnd, rfl⟩⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inl ⟨t, ht, rfl, rfl, rfl⟩))⟩
    · exact ⟨r, hr, c, hc, Or.inl (Or.inl (Or.inr ⟨i, hi, t - 1, by omega,
        by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))⟩
    · refine ⟨r, hr, c, hc, Or.inl (Or.inr ⟨i, hi, ?_⟩)⟩
      have hb : (decide (r * (2 * k) + 2 * c < hexWallNbr k (r * (2 * k) + 2 * c) ⟨i, hi⟩) ||
          decide (k ≤ hexWallNbr k (r * (2 * k) + 2 * c) ⟨i, hi⟩ / (2 * k))) = true := by
        simp [Bool.or_eq_true, hcnd]
      simp [hi, hb]
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inl ⟨t, ht, rfl, rfl, rfl⟩))⟩
    · exact ⟨r, hr, c, hc, Or.inr (Or.inl (Or.inr ⟨i, hi, t - 1, by omega,
        by rw [Nat.sub_add_cancel ht1], rfl, rfl⟩))⟩
    · refine ⟨r, hr, c, hc, Or.inr (Or.inr ⟨i, hi, ?_⟩)⟩
      set v' := r * (2 * k) + (2 * c + 1)
      have hb : (decide (v' < hexWallNbr k v' ⟨i, hi⟩) ||
          decide (k ≤ hexWallNbr k v' ⟨i, hi⟩ / (2 * k))) = true := by
        simp [Bool.or_eq_true, hcnd]
      simp [hi, hb]

private theorem bag_v_lt {k r c : ℕ} (hr : r < k) (hc : c < k) :
    r * (2 * k) + 2 * c < 2 * k * (2 * k) ∧ r * (2 * k) + (2 * c + 1) < 2 * k * (2 * k) := by
  constructor <;> nlinarith

/-- `starQCert k d` is a valid `k × k` grid-minor certificate for all `k ≥ 2`, `d ≥ 3`. -/
theorem starQCert_valid {k d : ℕ} (hk : 2 ≤ k) (hd : 3 ≤ d) : (starQCert k d).IsValid := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hcoord_div : ∀ r t, t < m → (r * m + t) / m = r := fun r t ht => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt ht, zero_add]
  have hcoord_mod : ∀ r t, t < m → (r * m + t) % m = t := fun r t ht => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hbag_v_lt : ∀ r c v, r < k → c < k →
      (v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)) → v < m * m ∧ v / m = r ∧ v % m / 2 = c := by
    rintro r c v hr hc (rfl | rfl)
    · exact ⟨(bag_v_lt hr hc).1, hcoord_div r (2 * c) (by omega),
        by rw [hcoord_mod r (2 * c) (by omega)]; omega⟩
    · exact ⟨(bag_v_lt hr hc).2, hcoord_div r (2 * c + 1) (by omega),
        by rw [hcoord_mod r (2 * c + 1) (by omega)]; omega⟩
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Nodup` on `Prod.fst` via disjointness of `bagOf v` across distinct `v` in `hexWallCert k`.
    let bagFst (v : ℕ) : List ℕ :=
      ((List.range (starSpineStride d)).map fun t => starSpineVert d v t) ++
      ((List.range 3).flatMap fun i =>
        (List.range (d - 2)).map fun s => starLegVert k d v i (s + 1)) ++
      ((List.range 3).filterMap fun i =>
        let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
        let u := hexWallNbr k v fi
        if v < u || decide (k ≤ u / m) then some (starMidVertNat k d v i) else none)
    let vs : List ℕ := (List.range k).flatMap fun r =>
      (List.range k).flatMap fun c => [r * m + 2 * c, r * m + (2 * c + 1)]
    have hmap_eq : (starQCert k d).cell.map Prod.fst = vs.flatMap bagFst := by
      unfold starQCert
      simp only [List.map_flatMap, List.flatMap_assoc, List.map_append, List.map_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, vs, bagFst, ← hm]
      refine List.flatMap_congr fun r _ => List.flatMap_congr fun c _ => ?_
      have hfm : ∀ v (coord : ℕ × ℕ),
          (((List.range 3).filterMap fun i =>
            let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
            let u := hexWallNbr k v fi
            if v < u || decide (k ≤ u / m) then some (starMidVertNat k d v i, coord) else none).map
              Prod.fst) =
          (List.range 3).filterMap fun i =>
            let fi : Fin 3 := if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩
            let u := hexWallNbr k v fi
            if v < u || decide (k ≤ u / m) then some (starMidVertNat k d v i) else none := by
        intro v coord
        rw [List.map_filterMap]
        refine List.filterMap_congr fun i _ => ?_
        dsimp only; split_ifs <;> rfl
      congr 1 <;> simp only [Function.comp_def, hfm]
    rw [hmap_eq, List.nodup_flatMap]
    have hvs_mem : ∀ v ∈ vs, v < m * m ∧ v / m < k := by
      intro v hv
      simp only [vs, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with ⟨r, hr, c, hc, hveq⟩
      have h := hbag_v_lt r c v hr hc hveq
      exact ⟨h.1, by omega⟩
    have hbag_mem : ∀ v q, q ∈ bagFst v →
        (∃ t < starSpineStride d, q = starSpineVert d v t) ∨
        (∃ i < 3, ∃ t, 1 ≤ t ∧ t ≤ d - 2 ∧ q = starLegVert k d v i t) ∨
        (∃ (i : ℕ) (hi : i < 3), (v < hexWallNbr k v ⟨i, hi⟩ ∨
            k ≤ hexWallNbr k v ⟨i, hi⟩ / m) ∧ q = starMidVertNat k d v i) := by
      intro v q hq
      simp only [bagFst, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
        List.mem_range] at hq
      rcases hq with (⟨t, ht, rfl⟩ | ⟨i, hi, s, hs, rfl⟩) | ⟨i, hi, hmid⟩
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨i, hi, s + 1, by omega, by omega, rfl⟩)
      · simp only [hi, ↓reduceDIte] at hmid
        split_ifs at hmid with hcnd
        simp only [Option.some.injEq] at hmid
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcnd
        exact Or.inr (Or.inr ⟨i, hi, hcnd, hmid.symm⟩)
    refine ⟨fun v hv => ?_, ?_⟩
    · have hvlt := (hvs_mem v hv).1
      rw [show bagFst v = _ from rfl, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · exact (List.nodup_range).map fun t₁ t₂ heq => by unfold starSpineVert at heq; omega
        · rw [List.nodup_flatMap]
          refine ⟨fun i _ => (List.nodup_range).map fun s₁ s₂ heq => by
              unfold starLegVert at heq; omega,
            List.Pairwise.imp_of_mem (fun {i₁ i₂} hi₁ hi₂ hne => by
              rw [List.mem_range] at hi₁ hi₂
              intro x hx₁ hx₂
              simp only [List.mem_map, List.mem_range] at hx₁ hx₂
              rcases hx₁ with ⟨s₁, hs₁, rfl⟩; rcases hx₂ with ⟨s₂, hs₂, heq⟩
              exact hne (starLegVert_inj hd hi₁ hi₂ (by omega) (by omega)
                (by omega) (by omega) heq.symm).2.1) List.nodup_range⟩
        · intro a ha b hb heq
          subst heq
          simp only [List.mem_map, List.mem_range] at ha
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb
          rcases ha with ⟨t, ht, rfl⟩; rcases hb with ⟨i, hi, s, hs, heq⟩
          have h1 := starSpineVert_lt hvlt ht
          have h2 := (starLegVert_bounds hd hvlt hi (t := s + 1) (by omega) (by omega)).1
          rw [heq] at h2; omega
      · have hne01 : starMidVertNat k d v 0 ≠ starMidVertNat k d v 1 := fun h => by
          have := ((starMidVertNat_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        have hne02 : starMidVertNat k d v 0 ≠ starMidVertNat k d v 2 := fun h => by
          have := ((starMidVertNat_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        have hne12 : starMidVertNat k d v 1 ≠ starMidVertNat k d v 2 := fun h => by
          have := ((starMidVertNat_eq_iff hk hvlt hvlt (by omega) (by omega)).mp h).1; omega
        have hr3 : List.range 3 = [0, 1, 2] := rfl
        rw [hr3]
        simp only [List.filterMap_cons, List.filterMap_nil]
        split_ifs <;> simp [hne01, hne02, hne12]
      · intro a ha b hb heq
        subst heq
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
        simp only [List.mem_filterMap, List.mem_range] at hb
        rcases hb with ⟨i, hi, hmid⟩
        simp only [hi, ↓reduceDIte] at hmid; split_ifs at hmid
        simp only [Option.some.injEq] at hmid; subst hmid
        have hge := starMidVertNat_ge k d v i
        rcases ha with ⟨t, ht, heq⟩ | ⟨i', hi', s, hs, heq⟩
        · have h1 := starSpineVert_lt hvlt ht; rw [heq] at h1; omega
        · have h1 := (starLegVert_bounds hd hvlt hi' (t := s + 1) (by omega) (by omega)).2
          rw [heq] at h1; omega
    · -- Pairwise disjointness of `bagFst v₁` and `bagFst v₂` for `v₁ ≠ v₂` in `vs`.
      have hvs_nd : vs.Nodup := by
        simpa [vs, hexWallCert_def, hm, List.map_flatMap, List.map_cons, List.map_nil] using
          (hexWallCert_valid hk).2.1
      refine List.Pairwise.imp_of_mem (fun {v₁ v₂} hv₁ hv₂ hne => ?_) hvs_nd
      have hv₁s := hvs_mem v₁ hv₁
      have hv₂s := hvs_mem v₂ hv₂
      intro q hq₁ hq₂
      rcases hbag_mem v₁ q hq₁ with ⟨t₁, ht₁, rfl⟩ | ⟨i₁, hi₁, t₁, ht₁1, ht₁2, rfl⟩ |
          ⟨i₁, hi₁, hc₁, rfl⟩ <;>
        rcases hbag_mem v₂ _ hq₂ with ⟨t₂, ht₂, heq⟩ | ⟨i₂, hi₂, t₂, ht₂1, ht₂2, heq⟩ |
          ⟨i₂, hi₂, hc₂, heq⟩
      · exact hne (starSpineVert_inj ht₁ ht₂ heq).1
      · have h1 := starSpineVert_lt hv₁s.1 ht₁
        have h2 := (starLegVert_bounds hd hv₂s.1 hi₂ ht₂1 ht₂2).1; omega
      · have h1 := starSpineVert_lt hv₁s.1 ht₁
        have h2 := starMidVertNat_ge k d v₂ i₂; omega
      · have h1 := (starLegVert_bounds hd hv₁s.1 hi₁ ht₁1 ht₁2).1
        have h2 := starSpineVert_lt hv₂s.1 ht₂; omega
      · exact hne (starLegVert_inj hd hi₁ hi₂ ht₁1 ht₁2 ht₂1 ht₂2 heq).1
      · have h1 := (starLegVert_bounds hd hv₁s.1 hi₁ ht₁1 ht₁2).2
        have h2 := starMidVertNat_ge k d v₂ i₂; omega
      · have h1 := starMidVertNat_ge k d v₁ i₁
        have h2 := starSpineVert_lt hv₂s.1 ht₂; omega
      · have h1 := starMidVertNat_ge k d v₁ i₁
        have h2 := (starLegVert_bounds hd hv₂s.1 hi₂ ht₂1 ht₂2).2; omega
      · rcases (starMidVertNat_eq_iff hk hv₁s.1 hv₂s.1 hi₁ hi₂).mp heq with ⟨rfl, rfl | hnbr⟩
        · exact hne rfl
        · subst hnbr
          rw [hexWallNbr_invol hk hv₂s.1 ⟨i₁, hi₁⟩] at hc₁
          rcases hc₁ with hlt1 | hge1
          · rcases hc₂ with hlt2 | hge2
            · omega
            · exact absurd hge2 (by omega)
          · exact absurd hge1 (by omega)
  · intro ⟨q, r, c⟩ he
    rcases (starQCert_mem_cell_iff hk hd).mp he with ⟨hr, hc, v, hveq, hq⟩
    have hvlt := (hbag_v_lt r c v hr hc hveq).1
    refine ⟨(starQ_mem_vertices_iff hk hd).mpr ?_, hr, hc⟩
    rcases hq with ⟨t, ht, rfl⟩ | ⟨i, hi, t, ht1, ht2, rfl⟩ | ⟨i, hi, _, rfl⟩
    · exact Or.inl ⟨v, hvlt, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨v, hvlt, i, hi, t, ht1, ht2, rfl⟩)
    · exact Or.inr (Or.inr ⟨v, hvlt, i, hi, rfl⟩)
  · intro r c hr hc
    exact ⟨starSpineVert d (r * m + 2 * c) 0,
      (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, r * m + 2 * c, Or.inl rfl,
        Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩⟩
  · -- Connectedness of every bag `B(r, c)`.
    intro r c q₁ q₂ h₁ h₂ hq₁ hq₂
    have hmem := (starQCert_mem_cell_iff hk hd).mp h₁
    have hr : r < k := hmem.1
    have hc : c < k := hmem.2.1
    let Vbag := {w : {u // u ∈ (starQ k d).vertices} | (w.1, (r, c)) ∈ (starQCert k d).cell}
    let G := (starQ k d).induced.induce Vbag
    let hmk : ∀ q (h : (q, (r, c)) ∈ (starQCert k d).cell), Vbag := fun q h =>
      ⟨⟨q, ((starQ_mem_vertices_iff hk hd).mpr (by
        rcases (starQCert_mem_cell_iff hk hd).mp h with ⟨_, _, v, hveq, hq⟩
        have hvlt := (hbag_v_lt r c v hr hc hveq).1
        rcases hq with ⟨t, ht, rfl⟩ | ⟨i, hi, t, ht1, ht2, rfl⟩ | ⟨i, hi, _, rfl⟩
        · exact Or.inl ⟨v, hvlt, t, ht, rfl⟩
        · exact Or.inr (Or.inl ⟨v, hvlt, i, hi, t, ht1, ht2, rfl⟩)
        · exact Or.inr (Or.inr ⟨v, hvlt, i, hi, rfl⟩)))⟩, h⟩
    have hadjG : ∀ {a b ha hb}, (starQ k d).toSimpleGraph.Adj a b →
        G.Adj (hmk a ha) (hmk b hb) := fun h => by simpa [G, hmk, Graph.induced] using h
    have hsp_reach : ∀ v (hveq : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1)) (t : ℕ)
        (ht : t < starSpineStride d),
        G.Reachable
          (hmk (starSpineVert d v 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩))
          (hmk (starSpineVert d v t) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inl ⟨t, ht, rfl⟩⟩)) := by
      intro v hveq t
      have hvlt := (hbag_v_lt r c v hr hc hveq).1
      induction t with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ s ih =>
        intro hs
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        exact hadjG (starQ_adj_spine hd hvlt (by unfold starSpineStride at hs; omega))
    have hleg_reach : ∀ v (hveq : v = r * m + 2 * c ∨ v = r * m + (2 * c + 1))
        (i : ℕ) (hi : i < 3) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ d - 2),
        G.Reachable
          (hmk (starSpineVert d v 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩))
          (hmk (starLegVert k d v i t) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inr (Or.inl ⟨i, hi, t, ht1, ht2, rfl⟩)⟩)) := by
      intro v hveq i hi t ht1 ht2
      have hvlt := (hbag_v_lt r c v hr hc hveq).1
      induction t with
      | zero => omega
      | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0
          have hmul : i * (d - 1) ≤ 2 * (d - 1) := Nat.mul_le_mul_right _ (by omega)
          refine (hsp_reach v hveq (i * (d - 1) + 1) (by unfold starSpineStride; omega)).trans
            (SimpleGraph.Adj.reachable ?_)
          exact hadjG (starQ_adj_spine_leg hd hvlt hi)
        · refine (ih (by omega) (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          exact hadjG (starQ_adj_leg_step hd hvlt hi (by omega) ht2)
    -- Any element of `B(r, c)` reaches `spineVert v 0` for its `v ∈ {v0, v1}`.
    have hto_v0 : ∀ (x : Vbag),
        G.Reachable
          (hmk (starSpineVert d (r * m + 2 * c) 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, r * m + 2 * c, Or.inl rfl,
              Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩)) x := by
      -- First show `v0 = r * m + 2 * c` and `v1 = r * m + 2 * c + 1` connect via `mid(v0, 0)`.
      set v0 := r * m + 2 * c
      set v1 := r * m + (2 * c + 1)
      have hv0_lt : v0 < m * m := (bag_v_lt hr hc).1
      have hv1_lt : v1 < m * m := (bag_v_lt hr hc).2
      have hnbr0 : hexWallNbr k v0 ⟨0, by omega⟩ = v1 := by
        simp only [hexWallNbr_def]
        rw [← hm, hcoord_div r (2 * c) (by omega), hcoord_mod r (2 * c) (by omega)]
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 2 * c + 1 < m), v1]
      have hmid_in : (starMidVertNat k d v0 0, (r, c)) ∈ (starQCert k d).cell :=
        (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, v0, Or.inl rfl,
          Or.inr (Or.inr ⟨0, by omega, Or.inl (by rw [hnbr0]; omega), rfl⟩)⟩
      have hv0_to_v1 : G.Reachable
          (hmk (starSpineVert d v0 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v0, Or.inl rfl, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩))
          (hmk (starSpineVert d v1 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v1, Or.inr rfl, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩)) := by
        have r1 := (hleg_reach v0 (Or.inl rfl) 0 (by omega) (d - 2) (by omega) le_rfl).trans
          (SimpleGraph.Adj.reachable
            (hadjG (hb := hmid_in) (starQ_adj_leg_mid hd hv0_lt (by omega))))
        have hmid_eq : starMidVertNat k d v1 0 = starMidVertNat k d v0 0 := by
          rw [← hnbr0]; exact starMidVertNat_symm hk hv0_lt (by omega)
        have r2 : G.Reachable (hmk (starMidVertNat k d v0 0) hmid_in)
            (hmk (starLegVert k d v1 0 (d - 2)) ((starQCert_mem_cell_iff hk hd).mpr
              ⟨hr, hc, v1, Or.inr rfl,
                Or.inr (Or.inl ⟨0, by omega, d - 2, by omega, le_rfl, rfl⟩)⟩)) :=
          SimpleGraph.Adj.reachable (hadjG (by
            rw [← hmid_eq]
            exact (starQ_adj_leg_mid hd hv1_lt (by omega)).symm))
        exact (r1.trans r2).trans
          (hleg_reach v1 (Or.inr rfl) 0 (by omega) (d - 2) (by omega) le_rfl).symm
      intro x
      rcases (starQCert_mem_cell_iff hk hd).mp x.2 with ⟨_, _, v, hveq, hq⟩
      have hbase : G.Reachable
          (hmk (starSpineVert d v0 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v0, Or.inl rfl, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩))
          (hmk (starSpineVert d v 0) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inl ⟨0, by unfold starSpineStride; omega, rfl⟩⟩)) := by
        rcases hveq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hv0_to_v1
      have hvlt := (hbag_v_lt r c v hr hc hveq).1
      rcases hq with ⟨t, ht, hqe⟩ | ⟨i, hi, t, ht1, ht2, hqe⟩ | ⟨i, hi, _, hqe⟩
      · have hxeq : x = hmk (starSpineVert d v t) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inl ⟨t, ht, rfl⟩⟩) := Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hsp_reach v hveq t ht)
      · have hxeq : x = hmk (starLegVert k d v i t) ((starQCert_mem_cell_iff hk hd).mpr
            ⟨hr, hc, v, hveq, Or.inr (Or.inl ⟨i, hi, t, ht1, ht2, rfl⟩)⟩) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]; exact hbase.trans (hleg_reach v hveq i hi t ht1 ht2)
      · have hxeq : x = hmk (starMidVertNat k d v i) (by rw [← hqe]; exact x.2) :=
          Subtype.ext (Subtype.ext hqe)
        rw [hxeq]
        exact (hbase.trans (hleg_reach v hveq i hi (d - 2) (by omega) le_rfl)).trans
          (SimpleGraph.Adj.reachable (hadjG (starQ_adj_leg_mid hd hvlt hi)))
    exact (hto_v0 ⟨⟨q₁, hq₁⟩, h₁⟩).symm.trans (hto_v0 ⟨⟨q₂, hq₂⟩, h₂⟩)
  · -- Horizontal bag adjacency inherited from `hexWallCert k`.
    intro r c hr hc
    obtain ⟨v₁, v₂, hv₁, hv₂, hadj⟩ := (hexWallCert_valid hk).2.2.2.2.2.1 r c hr hc
    have hparse : ∀ v r' c', (v, (r', c')) ∈ (hexWallCert k).cell →
        r' < k ∧ c' < k ∧ (v = r' * m + 2 * c' ∨ v = r' * m + (2 * c' + 1)) := by
      intro v r' c' hv
      simp only [hexWallCert_def, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hv
      rcases hv with ⟨a, ha, b, hb, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨ha, hb, Or.inl rfl⟩
      · exact ⟨ha, hb, Or.inr rfl⟩
    obtain ⟨_, _, hv₁e⟩ := hparse v₁ r c hv₁
    obtain ⟨_, _, hv₂e⟩ := hparse v₂ r (c + 1) hv₂
    have hv₁lt := (hbag_v_lt r c v₁ hr (by omega) hv₁e).1
    have hv₂lt := (hbag_v_lt r (c + 1) v₂ hr hc hv₂e).1
    obtain ⟨fi, hfi, _⟩ := (hexWall_adj_iff_exists_nbr hk hv₁lt).mp hadj
    have hinv : hexWallNbr k v₂ fi = v₁ := by rw [← hfi, hexWallNbr_invol hk hv₁lt fi]
    have hne : v₁ ≠ v₂ := (hexWall k).toSimpleGraph.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨starMidVertNat k d v₁ fi.1, starLegVert k d v₂ fi.1 (d - 2), ?_, ?_, ?_⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, by omega, v₁, hv₁e,
          Or.inr (Or.inr ⟨fi.1, fi.2, Or.inl (by simpa [hfi] using hlt), rfl⟩)⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inl ⟨fi.1, fi.2, d - 2, by omega, le_rfl, rfl⟩)⟩
      · rw [← starMidVertNat_symm hk hv₁lt fi.2, hfi]
        exact (starQ_adj_leg_mid hd hv₂lt fi.2).symm
    · refine ⟨starLegVert k d v₁ fi.1 (d - 2), starMidVertNat k d v₂ fi.1, ?_, ?_, ?_⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, by omega, v₁, hv₁e,
          Or.inr (Or.inl ⟨fi.1, fi.2, d - 2, by omega, le_rfl, rfl⟩)⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inr ⟨fi.1, fi.2, Or.inl (by simpa [hinv] using hgt), rfl⟩)⟩
      · rw [← hfi, starMidVertNat_symm hk hv₁lt fi.2]
        exact starQ_adj_leg_mid hd hv₁lt fi.2
  · -- Vertical bag adjacency inherited from `hexWallCert k`.
    intro r c hr hc
    obtain ⟨v₁, v₂, hv₁, hv₂, hadj⟩ := (hexWallCert_valid hk).2.2.2.2.2.2 r c hr hc
    have hparse : ∀ v r' c', (v, (r', c')) ∈ (hexWallCert k).cell →
        r' < k ∧ c' < k ∧ (v = r' * m + 2 * c' ∨ v = r' * m + (2 * c' + 1)) := by
      intro v r' c' hv
      simp only [hexWallCert_def, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hv
      rcases hv with ⟨a, ha, b, hb, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨ha, hb, Or.inl rfl⟩
      · exact ⟨ha, hb, Or.inr rfl⟩
    obtain ⟨_, _, hv₁e⟩ := hparse v₁ r c hv₁
    obtain ⟨_, _, hv₂e⟩ := hparse v₂ (r + 1) c hv₂
    have hv₁lt := (hbag_v_lt r c v₁ (by omega) hc hv₁e).1
    have hv₂lt := (hbag_v_lt (r + 1) c v₂ hr hc hv₂e).1
    obtain ⟨fi, hfi, _⟩ := (hexWall_adj_iff_exists_nbr hk hv₁lt).mp hadj
    have hinv : hexWallNbr k v₂ fi = v₁ := by rw [← hfi, hexWallNbr_invol hk hv₁lt fi]
    have hne : v₁ ≠ v₂ := (hexWall k).toSimpleGraph.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨starMidVertNat k d v₁ fi.1, starLegVert k d v₂ fi.1 (d - 2), ?_, ?_, ?_⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨by omega, hc, v₁, hv₁e,
          Or.inr (Or.inr ⟨fi.1, fi.2, Or.inl (by simpa [hfi] using hlt), rfl⟩)⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inl ⟨fi.1, fi.2, d - 2, by omega, le_rfl, rfl⟩)⟩
      · rw [← starMidVertNat_symm hk hv₁lt fi.2, hfi]
        exact (starQ_adj_leg_mid hd hv₂lt fi.2).symm
    · refine ⟨starLegVert k d v₁ fi.1 (d - 2), starMidVertNat k d v₂ fi.1, ?_, ?_, ?_⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨by omega, hc, v₁, hv₁e,
          Or.inr (Or.inl ⟨fi.1, fi.2, d - 2, by omega, le_rfl, rfl⟩)⟩
      · exact (starQCert_mem_cell_iff hk hd).mpr ⟨hr, hc, v₂, hv₂e,
          Or.inr (Or.inr ⟨fi.1, fi.2, Or.inl (by simpa [hinv] using hgt), rfl⟩)⟩
      · rw [← hfi, starMidVertNat_symm hk hv₁lt fi.2]
        exact starQ_adj_leg_mid hd hv₁lt fi.2

end StarQProps

/-! ### 3. Primitive Recursiveness of `findCaseStar` -/

section StarPrimrec

/-- Unchecked `ℕ`-indexed wrapper around `hexWallNbr` for clean `Primrec` composition. -/
@[expose]
def hexWallNbrNat (k u i : ℕ) : ℕ :=
  hexWallNbr k u (if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩)

theorem hexWallNbrNat_def (k u i : ℕ) :
    hexWallNbrNat k u i = (hexWallNbr k u (if h : i < 3 then ⟨i, h⟩ else ⟨0, by omega⟩)) := rfl

theorem primrec_hexWallNbrNat : Primrec (fun p : (ℕ × ℕ) × ℕ => hexWallNbrNat p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × ℕ
  have hk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hu : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : P => p.2) := Primrec.snd
  have hm : Primrec (fun p : P => 2 * p.1.1) := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hr : Primrec (fun p : P => p.1.2 / (2 * p.1.1)) := Primrec.nat_div.comp hu hm
  have hc : Primrec (fun p : P => p.1.2 % (2 * p.1.1)) := Primrec.nat_mod.comp hu hm
  have hcPlus := Primrec.nat_add.comp (Primrec.nat_mul.comp hr hm)
    (Primrec.nat_mod.comp (Primrec.nat_add.comp hc (Primrec.const 1)) hm)
  have hcMinus := Primrec.nat_add.comp (Primrec.nat_mul.comp hr hm)
    (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp hc hm) (Primrec.const 1)) hm)
  have hrPlus := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp hr (Primrec.const 1)) hm) hm)
    hc
  have hrMinus := Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp hr hm) (Primrec.const 1)) hm)
      hm)
    hc
  have hb0 := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 0)) hcPlus hcMinus
  have hb1 := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hc (Primrec.const 2)) (Primrec.const 1)) hcPlus hcMinus
  have hb2 := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp hr hc) (Primrec.const 2))
      (Primrec.const 1))
    hrPlus hrMinus
  have hcomb := Primrec.ite (Primrec.eq.comp hi (Primrec.const 1)) hb1
    (Primrec.ite (Primrec.eq.comp hi (Primrec.const 2)) hb2 hb0)
  exact hcomb.of_eq fun ⟨⟨k, u⟩, i⟩ => by
    unfold hexWallNbrNat
    by_cases h1 : i = 1
    · subst h1; simp [hexWallNbr_1]
    · by_cases h2 : i = 2
      · subst h2; simp [hexWallNbr_2]
      · by_cases hlt : i < 3
        · have h0 : i = 0 := by omega
          subst h0; simp [hexWallNbr_0]
        · simp [h1, h2, hlt, hexWallNbr_0]

theorem primrec_starSpineStride : Primrec starSpineStride :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
    (Primrec.const 1)

theorem primrec_starSpineVert :
    Primrec (fun p : (ℕ × ℕ) × ℕ => starSpineVert p.1.1 p.1.2 p.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
      (primrec_starSpineStride.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.snd

theorem primrec_starLegVert :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => starLegVert p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let P := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have h1 := Primrec.nat_mul.comp hN (primrec_starSpineStride.comp hd)
  have h2 := Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hv) hi)
    (Primrec.nat_sub.comp hd (Primrec.const 2))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2)
    (Primrec.nat_sub.comp ht (Primrec.const 1))

theorem primrec_starMidVertNat :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => starMidVertNat p.1.1 p.1.2 p.2.1 p.2.2) := by
  let P := (ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have hu := primrec_hexWallNbrNat.comp ((hk.pair hv).pair hi)
  have hmin : Primrec (fun p : P => min p.2.1 (hexWallNbrNat p.1.1 p.2.1 p.2.2)) :=
    Primrec.ite (Primrec.nat_le.comp hv hu) hv hu |>.of_eq fun p => by
      by_cases h : p.2.1 ≤ hexWallNbrNat p.1.1 p.2.1 p.2.2
      · simp [h]
      · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  have h1 := Primrec.nat_mul.comp hN (primrec_starSpineStride.comp hd)
  have h2 := Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.const 3) hN) (Primrec.nat_sub.comp hd (Primrec.const 2))
  have h3 := Primrec.nat_mul.comp (Primrec.const 3) hmin
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3) hi).of_eq
    fun p => rfl

theorem primrec_starQ : Primrec₂ starQ := by
  let P := ℕ × ℕ
  have hk : Primrec (fun p : P => p.1) := Primrec.fst
  have hd : Primrec (fun p : P => p.2) := Primrec.snd
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) hk
  have hN := Primrec.nat_mul.comp h2k h2k
  have hH := primrec_starSpineStride.comp hd
  have hspV : Primrec (fun p : P =>
      (List.range (2 * p.1 * (2 * p.1))).flatMap fun v =>
        (List.range (starSpineStride p.2)).map fun t => starSpineVert p.2 v t) :=
    Primrec.list_flatMap (Primrec.list_range.comp hN)
      (Primrec.list_map (Primrec.list_range.comp (hH.comp Primrec.fst))
        (primrec_starSpineVert.comp
          (((hd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)).pair
            Primrec.snd)).to₂).to₂
  have hlegV : Primrec (fun p : P =>
      (List.range (2 * p.1 * (2 * p.1))).flatMap fun v =>
        (List.range 3).flatMap fun i =>
          (List.range (p.2 - 2)).map fun s => starLegVert p.1 p.2 v i (s + 1)) := by
    have hinner : Primrec₂ (fun (q : (P × ℕ) × ℕ) (s : ℕ) =>
        starLegVert q.1.1.1 q.1.1.2 q.1.2 q.2 (s + 1)) :=
      (primrec_starLegVert.comp
        ((((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
         ((Primrec.snd.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).to₂
    have hmid : Primrec₂ (fun (r : P × ℕ) (i : ℕ) =>
        (List.range (r.1.2 - 2)).map fun s => starLegVert r.1.1 r.1.2 r.2 i (s + 1)) :=
      (Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const 2)))
        hinner).to₂
    exact Primrec.list_flatMap (Primrec.list_range.comp hN)
      (Primrec.list_flatMap (Primrec.const (List.range 3)) hmid).to₂
  have hmidV : Primrec (fun p : P =>
      (List.range (2 * p.1 * (2 * p.1))).flatMap fun v =>
        (List.range 3).filterMap fun i =>
          if v < hexWallNbrNat p.1 v i then some (starMidVertNat p.1 p.2 v i) else none) := by
    have hstep : Primrec₂ (fun (q : P × ℕ) (i : ℕ) =>
        if q.2 < hexWallNbrNat q.1.1 q.2 i then some (starMidVertNat q.1.1 q.1.2 q.2 i)
        else none) :=
      (Primrec.ite
        (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
          (primrec_hexWallNbrNat.comp
            (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))
        (Primrec.option_some.comp
          (primrec_starMidVertNat.comp
            ((Primrec.fst.comp Primrec.fst).pair
              ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))
        (Primrec.const (none : Option ℕ))).to₂
    exact Primrec.list_flatMap (Primrec.list_range.comp hN)
      (primrec_list_filterMap (Primrec.const (List.range 3)) hstep).to₂
  have hspE : Primrec (fun p : P =>
      (List.range (2 * p.1 * (2 * p.1))).flatMap fun v =>
        (List.range (3 * (p.2 - 1))).map fun t =>
          (starSpineVert p.2 v t, starSpineVert p.2 v (t + 1))) := by
    have hstep : Primrec₂ (fun (q : P × ℕ) (t : ℕ) =>
        (starSpineVert q.1.2 q.2 t, starSpineVert q.1.2 q.2 (t + 1))) :=
      ((primrec_starSpineVert.comp
          (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).pair
        (primrec_starSpineVert.comp
          (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)).pair (Primrec.succ.comp Primrec.snd)))).to₂
    exact Primrec.list_flatMap (Primrec.list_range.comp hN)
      (Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.nat_mul.comp (Primrec.const 3)
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))))
        hstep).to₂
  have hlegE : Primrec (fun p : P =>
      (List.range (2 * p.1 * (2 * p.1))).flatMap fun v =>
        (List.range 3).flatMap fun i =>
          [(starSpineVert p.2 v (i * (p.2 - 1) + 1), starLegVert p.1 p.2 v i 1)] ++
          ((List.range (p.2 - 3)).map fun s =>
            (starLegVert p.1 p.2 v i (s + 1), starLegVert p.1 p.2 v i (s + 2))) ++
          [(starLegVert p.1 p.2 v i (p.2 - 2), starMidVertNat p.1 p.2 v i)]) := by
    let Q := (P × ℕ) × ℕ
    have qk : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have qd : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have qv : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
    have qi : Primrec (fun q : Q => q.2) := Primrec.snd
    have he1 := Primrec.list_cons.comp
      ((primrec_starSpineVert.comp
          ((qd.pair qv).pair
            (Primrec.nat_add.comp
              (Primrec.nat_mul.comp qi (Primrec.nat_sub.comp qd (Primrec.const 1)))
              (Primrec.const 1)))).pair
        (primrec_starLegVert.comp (((qk.pair qd).pair qv).pair (qi.pair (Primrec.const 1)))))
      (Primrec.const ([] : List (ℕ × ℕ)))
    have hmidStep : Primrec₂ (fun (q : Q) (s : ℕ) =>
        (starLegVert q.1.1.1 q.1.1.2 q.1.2 q.2 (s + 1),
         starLegVert q.1.1.1 q.1.1.2 q.1.2 q.2 (s + 2))) :=
      ((primrec_starLegVert.comp
          ((((qk.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair (qv.comp Primrec.fst)).pair
            ((qi.comp Primrec.fst).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))).pair
        (primrec_starLegVert.comp
          ((((qk.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair (qv.comp Primrec.fst)).pair
            ((qi.comp Primrec.fst).pair
              (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)))))).to₂
    have he2 := Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp qd (Primrec.const 3))) hmidStep
    have he3 := Primrec.list_cons.comp
      ((primrec_starLegVert.comp
          (((qk.pair qd).pair qv).pair (qi.pair (Primrec.nat_sub.comp qd (Primrec.const 2))))).pair
        (primrec_starMidVertNat.comp ((qk.pair qd).pair (qv.pair qi))))
      (Primrec.const ([] : List (ℕ × ℕ)))
    exact Primrec.list_flatMap (Primrec.list_range.comp hN)
      (Primrec.list_flatMap (Primrec.const (List.range 3))
        (Primrec.list_append.comp (Primrec.list_append.comp he1 he2) he3).to₂).to₂
  exact (primrec_graph_mk.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hspV hlegV) hmidV)
    (Primrec.list_append.comp hspE hlegE)).to₂.of_eq fun k d => rfl

theorem primrec_starQCert : Primrec₂ starQCert := by
  let P := ℕ × ℕ
  let B := (P × ℕ) × (ℕ × ℕ)
  have hbag : Primrec (fun b : B =>
      let k := b.1.1.1; let d := b.1.1.2; let v := b.1.2; let coord := b.2
      let m := 2 * k
      ((List.range (starSpineStride d)).map fun t => (starSpineVert d v t, coord)) ++
      ((List.range 3).flatMap fun i =>
        (List.range (d - 2)).map fun s => (starLegVert k d v i (s + 1), coord)) ++
      ((List.range 3).filterMap fun i =>
        let u := hexWallNbrNat k v i
        if v < u || decide (k ≤ u / m) then some (starMidVertNat k d v i, coord) else none)) := by
    have bk : Primrec (fun b : B => b.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have bd : Primrec (fun b : B => b.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have bv : Primrec (fun b : B => b.1.2) := Primrec.snd.comp Primrec.fst
    have bc : Primrec (fun b : B => b.2) := Primrec.snd
    have hp1 := Primrec.list_map
      (Primrec.list_range.comp (primrec_starSpineStride.comp bd))
      ((primrec_starSpineVert.comp
          (((bd.comp Primrec.fst).pair (bv.comp Primrec.fst)).pair Primrec.snd)).pair
        (bc.comp Primrec.fst)).to₂
    have hlegIn : Primrec₂ (fun (q : B × ℕ) (s : ℕ) =>
        (starLegVert q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 (s + 1), q.1.2)) :=
      ((primrec_starLegVert.comp
          ((((bk.comp (Primrec.fst.comp Primrec.fst)).pair
              (bd.comp (Primrec.fst.comp Primrec.fst))).pair
            (bv.comp (Primrec.fst.comp Primrec.fst))).pair
           ((Primrec.snd.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))).pair
        (bc.comp (Primrec.fst.comp Primrec.fst))).to₂
    have hp2 := Primrec.list_flatMap (Primrec.const (List.range 3))
      (Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.nat_sub.comp (bd.comp Primrec.fst) (Primrec.const 2))) hlegIn).to₂
    have hmidStep : Primrec₂ (fun (b : B) (i : ℕ) =>
        let u := hexWallNbrNat b.1.1.1 b.1.2 i
        if b.1.2 < u || decide (b.1.1.1 ≤ u / (2 * b.1.1.1)) then
          some (starMidVertNat b.1.1.1 b.1.1.2 b.1.2 i, b.2)
        else none) := by
      let Q := B × ℕ
      have qk : Primrec (fun q : Q => q.1.1.1.1) := bk.comp Primrec.fst
      have qd : Primrec (fun q : Q => q.1.1.1.2) := bd.comp Primrec.fst
      have qv : Primrec (fun q : Q => q.1.1.2) := bv.comp Primrec.fst
      have qc : Primrec (fun q : Q => q.1.2) := bc.comp Primrec.fst
      have qi : Primrec (fun q : Q => q.2) := Primrec.snd
      have qu := primrec_hexWallNbrNat.comp ((qk.pair qv).pair qi)
      have hc1 := Primrec.ite (Primrec.nat_lt.comp qv qu)
        (Primrec.const true) (Primrec.const false)
      have hc2 := Primrec.ite
        (Primrec.nat_le.comp qk
          (Primrec.nat_div.comp qu (Primrec.nat_mul.comp (Primrec.const 2) qk)))
        (Primrec.const true) (Primrec.const false)
      have hcond := primrec_bool_or.comp hc1 hc2
      exact (Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
        (Primrec.option_some.comp
          ((primrec_starMidVertNat.comp ((qk.pair qd).pair (qv.pair qi))).pair qc))
        (Primrec.const (none : Option (ℕ × (ℕ × ℕ))))).to₂.of_eq fun b i => by
        by_cases h1 : b.1.2 < hexWallNbrNat b.1.1.1 b.1.2 i <;>
          by_cases h2 : b.1.1.1 ≤ hexWallNbrNat b.1.1.1 b.1.2 i / (2 * b.1.1.1) <;>
          simp [h1, h2]
    have hp3 := primrec_list_filterMap (Primrec.const (List.range 3)) hmidStep
    exact Primrec.list_append.comp (Primrec.list_append.comp hp1 hp2) hp3
  have hcells : Primrec (fun p : P => (starQCert p.1 p.2).cell) := by
    let Q := (P × ℕ) × ℕ
    have qk : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have qd : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have qr : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
    have qc : Primrec (fun q : Q => q.2) := Primrec.snd
    have qm := Primrec.nat_mul.comp (Primrec.const 2) qk
    have qv0 := Primrec.nat_add.comp (Primrec.nat_mul.comp qr qm)
      (Primrec.nat_mul.comp (Primrec.const 2) qc)
    have qv1 := Primrec.nat_add.comp (Primrec.nat_mul.comp qr qm)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) qc) (Primrec.const 1))
    have hpair := Primrec.list_append.comp
      (hbag.comp (((qk.pair qd).pair qv0).pair (qr.pair qc)))
      (hbag.comp (((qk.pair qd).pair qv1).pair (qr.pair qc)))
    exact (Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        hpair.to₂).to₂).of_eq fun p => rfl
  exact (primrec_gridMinorCert_mk (primrec_starQ.comp Primrec.fst Primrec.snd)
    Primrec.fst hcells).to₂

theorem primrec_starRayImg :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => starRayImg p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) := by
  let P := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hs : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hd1 := Primrec.nat_sub.comp hd (Primrec.const 1)
  have hb0 := primrec_starSpineVert.comp ((hd.pair hv).pair hs)
  have hb2 := primrec_starSpineVert.comp ((hd.pair hv).pair (Primrec.nat_add.comp hd1 hs))
  have hb4 := primrec_starSpineVert.comp
    ((hd.pair hv).pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hd1) hs))
  have mkLeg (i : ℕ) {f : P → ℕ} (topIdx : Primrec f) :
      Primrec (fun p : P =>
        if p.2.2 = 0 then starSpineVert p.1.1.2 p.1.2 (f p)
        else if p.2.2 + 1 < p.1.1.2 then starLegVert p.1.1.1 p.1.1.2 p.1.2 i p.2.2
        else starMidVertNat p.1.1.1 p.1.1.2 p.1.2 i) :=
    Primrec.ite (Primrec.eq.comp hs (Primrec.const 0))
      (primrec_starSpineVert.comp ((hd.pair hv).pair topIdx))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hs) hd)
        (primrec_starLegVert.comp (((hk.pair hd).pair hv).pair ((Primrec.const i).pair hs)))
        (primrec_starMidVertNat.comp ((hk.pair hd).pair (hv.pair (Primrec.const i)))))
  have hb1 := mkLeg 0 (Primrec.const 1)
  have hb3 := mkLeg 1 hd
  have hb5 := mkLeg 2 (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hd1)
    (Primrec.const 1))
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) hb0
    (Primrec.ite (Primrec.eq.comp hm (Primrec.const 1)) hb1
      (Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) hb2
        (Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) hb3
          (Primrec.ite (Primrec.eq.comp hm (Primrec.const 4)) hb4 hb5))))

theorem primrec_starCoreMap :
    Primrec (fun p : (ℕ × ℕ) × List (List ℕ) => starCoreMap p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × List (List ℕ)
  have pk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have h2k := Primrec.nat_mul.comp (Primrec.const 2) pk
  have hN := Primrec.nat_mul.comp h2k h2k
  let Q := (P × ℕ) × ℕ
  have qk : Primrec (fun q : Q => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have qd : Primrec (fun q : Q => q.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have qrays : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qv : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qm : Primrec (fun q : Q => q.2) := Primrec.snd
  have qr : Primrec (fun q : Q => q.1.1.2.getD (6 * q.1.2 + q.2) []) :=
    (Primrec.option_casesOn
      (o := fun q : Q => q.1.1.2[6 * q.1.2 + q.2]?)
      (Primrec.list_getElem?.comp qrays
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) qv) qm))
      (Primrec.const ([] : List ℕ)) Primrec.snd.to₂).of_eq fun q => by
      rw [List.getD_eq_getElem?_getD]
      cases q.1.1.2[6 * q.1.2 + q.2]? <;> rfl
  have hstep : Primrec₂ (fun (q : Q) (step : ℕ) =>
      ((q.1.1.2.getD (6 * q.1.2 + q.2) []).getD (step + 1) 0,
       starRayImg q.1.1.1.1 q.1.1.1.2 q.1.2 q.2 step)) := by
    have hlhs : Primrec (fun x : Q × ℕ =>
        (x.1.1.1.2.getD (6 * x.1.1.2 + x.1.2) []).getD (x.2 + 1) 0) :=
      (Primrec.option_casesOn
        (o := fun x : Q × ℕ => (x.1.1.1.2.getD (6 * x.1.1.2 + x.1.2) [])[x.2 + 1]?)
        (Primrec.list_getElem?.comp (qr.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
        (Primrec.const 0) Primrec.snd.to₂).of_eq fun x => by
        simp only [List.getD_eq_getElem?_getD]
        cases (x.1.1.1.2[6 * x.1.1.2 + x.1.2]?.getD [])[x.2 + 1]? <;> rfl
    have hrhs := primrec_starRayImg.comp
      ((((qk.comp Primrec.fst).pair (qd.comp Primrec.fst)).pair (qv.comp Primrec.fst)).pair
        ((qm.comp Primrec.fst).pair Primrec.snd))
    exact (hlhs.pair hrhs).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp hN)
    (Primrec.list_flatMap (Primrec.const (List.range 6))
      (Primrec.list_map (Primrec.list_range.comp qd) hstep).to₂).to₂

private def starRayFilter (p : (Graph × ℕ) × (ℕ × ℕ)) : Option (List ℕ) :=
  match rayEndLen p.1.1 p.2.1 p.2.2 with
  | some path => if path.length = p.1.2 + 1 then some path else none
  | none => none

private theorem primrec_starRayFilter : Primrec starRayFilter := by
  let A := (Graph × ℕ) × (ℕ × ℕ)
  have hT : Primrec (fun p : A => p.1.1) := Primrec.fst.comp Primrec.fst
  have hd : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun p : A => p.2.2) := Primrec.snd.comp Primrec.snd
  have hray := primrec_rayEndLen.comp (hT.pair (hs.pair hw))
  have hsome : Primrec₂ (fun (p : A) (path : List ℕ) =>
      if path.length = p.1.2 + 1 then some path else none) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.succ.comp (hd.comp Primrec.fst)))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.const (none : Option (List ℕ)))).to₂
  exact (Primrec.option_casesOn (o := fun p : A => rayEndLen p.1.1 p.2.1 p.2.2)
    hray (Primrec.const (none : Option (List ℕ))) hsome).of_eq fun p => by
    unfold starRayFilter
    cases rayEndLen p.1.1 p.2.1 p.2.2 <;> rfl

private def starRaysOf (p : (Graph × ℕ) × ℕ) : List (List ℕ) :=
  (treeNbrs p.1.1 p.2).filterMap fun w => starRayFilter (p.1, (p.2, w))

private theorem primrec_starRaysOf : Primrec starRaysOf := by
  let B := (Graph × ℕ) × ℕ
  have hT : Primrec (fun p : B => p.1.1) := Primrec.fst.comp Primrec.fst
  have hs : Primrec (fun p : B => p.2) := Primrec.snd
  have hfm : Primrec₂ (fun (p : B) (w : ℕ) => starRayFilter (p.1, (p.2, w))) :=
    (primrec_starRayFilter.comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact primrec_list_filterMap (primrec_treeNbrs.comp hT hs) hfm

private def starTryCenter (p : ((ℕ × Graph) × ℕ) × ℕ) : Option (GridMinorCert × List (ℕ × ℕ)) :=
  let rays := starRaysOf ((p.1.1.2, p.1.2), p.2)
  if decide (6 * (2 * p.1.1.1 * (2 * p.1.1.1)) ≤ rays.length) then
    some (starQCert p.1.1.1 p.1.2, starCoreMap p.1.1.1 p.1.2 rays)
  else none

private theorem primrec_starTryCenter : Primrec starTryCenter := by
  let R := ((ℕ × Graph) × ℕ) × ℕ
  have rk : Primrec (fun r : R => r.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have rT : Primrec (fun r : R => r.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have rd : Primrec (fun r : R => r.1.2) := Primrec.snd.comp Primrec.fst
  have rs : Primrec (fun r : R => r.2) := Primrec.snd
  have hrays := primrec_starRaysOf.comp ((rT.pair rd).pair rs)
  have hneed : Primrec (fun r : R => 6 * (2 * r.1.1.1 * (2 * r.1.1.1))) :=
    Primrec.nat_mul.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) rk)
        (Primrec.nat_mul.comp (Primrec.const 2) rk))
  exact (Primrec.ite (Primrec.nat_le.comp hneed (Primrec.list_length.comp hrays))
    (Primrec.option_some.comp
      ((primrec_starQCert.comp rk rd).pair (primrec_starCoreMap.comp ((rk.pair rd).pair hrays))))
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun r => by
    unfold starTryCenter; simp

theorem primrec_findCaseStar : Primrec findCaseStar := by
  let P := ℕ × Graph
  have pk : Primrec (fun p : P => p.1) := Primrec.fst
  have pT : Primrec (fun p : P => p.2) := Primrec.snd
  have pn := Primrec.list_length.comp (primrec_graphVerts.comp pT)
  let Q := P × ℕ
  have qT : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have qd : Primrec (fun q : Q => q.2) := Primrec.snd
  have houterD : Primrec₂ (fun (p : P) (d : ℕ) =>
      if decide (3 ≤ d) then
        (graphVerts p.2).findSome? fun s => starTryCenter ((p, d), s)
      else none) :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) qd)
      (primrec_list_findSome? (primrec_graphVerts.comp qT) primrec_starTryCenter.to₂)
      (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).to₂.of_eq fun p d => by
      simp
  exact (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) pk)
    (primrec_list_findSome? (Primrec.list_range.comp (Primrec.succ.comp pn)) houterD)
    (Primrec.const (none : Option (GridMinorCert × List (ℕ × ℕ))))).of_eq fun p => by
    unfold findCaseStar starTryCenter starRaysOf starRayFilter; simp

theorem computable_findCaseStar : Computable findCaseStar :=
  primrec_findCaseStar.to_comp

end StarPrimrec

end Papers.arxiv_2301_01696
