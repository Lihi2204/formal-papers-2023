module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.PolylineGeneric

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Explicit Jogged Polyline Construction and Vertex/Segment Classification

Builds the explicit vertex arrays `extPts G p hp j : Fin (p j + 1) → ℂ` for a
`GenericPathSetup V₀ S₀ ends` and establishes vertex distinctness, avoidance of `V₀` and `S₀`,
segment non-degeneracy, and the 4-way geometric segment classification (`stubSub`, `chordPiece`,
`jogPar`, `jogCross`) consumed by `PolylineExtension.lean`.

## Main definitions

* `extCrossPt`, `extD`, `extEps`, `extPts`: crossing point, stub subdivision count, initial
  stub scale, and vertex array for each extended long path.

## Main results

* `extPts_zero`, `extPts_last`, `extPts_stub_eq`, `extPts_jog_eq`, `extPts_jog_spec`.
* `extPts_vert_zone`, `extPts_not_V₀`, `extPts_not_S₀`, `extPts_inj`, `extPts_seg_ne`,
  `extPts_seg_class`.
-/

public section

namespace Papers.arxiv_2308_10600

open scoped BigOperators

/-! ### 1. Subsegment Identities -/

/-- Subsegment interpolation identity:
`segPt (segPt a b α) (segPt a b β) u = segPt a b (α + u * (β - α))`. -/
theorem segPt_subseg (a b : ℂ) (α β u : ℝ) :
    segPt (segPt a b α) (segPt a b β) u = segPt a b (α + u * (β - α)) := by
  rw [segPt_eq, segPt_eq, segPt_eq, segPt_eq]
  simp only [Complex.real_smul]; push_cast; ring

/-- Subsegment direction vector: `segPt a b β - segPt a b α = (β - α) • (b - a)`. -/
theorem segPt_sub_segPt_eq (a b : ℂ) (α β : ℝ) :
    segPt a b β - segPt a b α = (β - α) • (b - a) := by
  rw [segPt_eq, segPt_eq]; simp only [Complex.real_smul]; push_cast; ring

/-- On a non-degenerate segment, `segPt a b s = segPt a b t` forces `s = t`. -/
theorem segPt_inj_of_ne {a b : ℂ} (hne : a ≠ b) {s t : ℝ}
    (heq : segPt a b s = segPt a b t) : s = t := by
  have h0 : ‖segPt a b s - segPt a b t‖ = 0 := by rw [heq, sub_self, norm_zero]
  rw [norm_segPt_sub_segPt] at h0
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  linarith [abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos.ne')]

/-- Open subsegment parameter maps into `(0, 1)`. -/
theorem subseg_param_mem_Ioo {α β u : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) : α + u * (β - α) ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> nlinarith [hu.1, hu.2]

/-- Closed subsegment parameter maps into `[0, 1]`. -/
theorem subseg_param_mem_Icc {α β u : ℝ} (h0 : 0 ≤ α) (hαβ : α < β) (h1 : β ≤ 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : α + u * (β - α) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [hu.1, hu.2]

/-! ### 2. Explicit Jogged Polyline Construction -/

/-- Build the explicit vertex list for one path: `d` extra subdivision points in the initial
`ε`-subinterval of stub `[s, m]`, followed by `m`, followed by 3-bend reflection jogs
`(v₁, v₂, v₃)` for each crossing in `xs`, followed by `t`. -/
private noncomputable def buildPathList (s m t : ℂ) (r ε : ℝ) (d : ℕ)
    (xs : List (ℝ × ℂ)) : List ℂ :=
  let u := unitVec (t - m)
  let stubPts : List ℂ := s :: (List.range d).map fun (a : ℕ) =>
    segPt s m ((((a + 1 : ℕ) : ℝ) / (d + 1 : ℝ)) * ε)
  let jogPts : List ℂ := xs.flatMap fun q =>
    let x := segPt m t q.1
    [x - r • u, reflJogPt x u q.2 r, x + r • u]
  stubPts ++ [m] ++ jogPts ++ [t]

private theorem length_jogFlatMap (m t : ℂ) (r : ℝ) (xs : List (ℝ × ℂ)) :
    (xs.flatMap fun q =>
      [segPt m t q.1 - r • unitVec (t - m),
        reflJogPt (segPt m t q.1) (unitVec (t - m)) q.2 r,
        segPt m t q.1 + r • unitVec (t - m)]).length = 3 * xs.length := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

private theorem length_buildPathList (s m t : ℂ) (r ε : ℝ) (d : ℕ) (xs : List (ℝ × ℂ)) :
    (buildPathList s m t r ε d xs).length = d + 3 * xs.length + 3 := by
  dsimp only [buildPathList]
  rw [List.length_append, List.length_append, List.length_append, length_jogFlatMap]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
  omega

private theorem getElem_jogFlatMap (m t : ℂ) (r : ℝ) (L : List (ℝ × ℂ))
    (k : ℕ) (hk : k < L.length) (o : Fin 3) :
    (L.flatMap fun w =>
      [segPt m t w.1 - r • unitVec (t - m),
        reflJogPt (segPt m t w.1) (unitVec (t - m)) w.2 r,
        segPt m t w.1 + r • unitVec (t - m)])[3 * k + o.val]'(by
          rw [length_jogFlatMap]; omega) =
      ([segPt m t (L[k]'hk).1 - r • unitVec (t - m),
        reflJogPt (segPt m t (L[k]'hk).1) (unitVec (t - m)) (L[k]'hk).2 r,
        segPt m t (L[k]'hk).1 + r • unitVec (t - m)])[o.val] := by
  induction L generalizing k with
  | nil => cases hk
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, zero_add]
      rw [List.getElem_append_left (by simp)]
      rfl
    | succ k' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      have h3 : 3 * (k' + 1) + o.val - 3 = 3 * k' + o.val := by omega
      simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, h3] using
        ih k' (Nat.lt_of_succ_lt_succ hk)

section Build

variable {V₀ : Finset ℂ} {S₀ : Finset (ℂ × ℂ)} {t : ℕ} {ends : Fin t → ℂ × ℂ}

/-- Crossing point of chord `j` with `e`. -/
noncomputable def extCrossPt (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) (e : ℂ × ℂ) : ℂ :=
  segPt (G.m j) (ends j).2 (crossParam (G.m j) (ends j).2 e.1 e.2)

/-- Unfolding helper for `extCrossPt`. -/
theorem extCrossPt_eq (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) (e : ℂ × ℂ) :
    extCrossPt G j e = segPt (G.m j) (ends j).2 (crossParam (G.m j) (ends j).2 e.1 e.2) := by rfl

/-- Number of extra subdivision vertices inserted on the initial piece of stub `j`. -/
noncomputable def extD (G : GenericPathSetup V₀ S₀ ends) (p : Fin t → ℕ) (j : Fin t) : ℕ :=
  p j - (3 * (G.sortedSegs j).length + 2)

/-- Initial stub subdivision scale `G.r / (2 * ‖G.m j - (ends j).1‖)`. -/
noncomputable def extEps (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) : ℝ :=
  G.r / (2 * ‖G.m j - (ends j).1‖)

private noncomputable def extXs (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) : List (ℝ × ℂ) :=
  (G.sortedSegs j).map fun e => (crossParam (G.m j) (ends j).2 e.1 e.2, unitVec (e.2 - e.1))

private theorem extD_add (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) :
    extD G p j + 3 * (G.sortedSegs j).length + 3 = p j + 1 := by
  have h1 := G.len_sortedSegs_le j; have h2 := hp j; dsimp only [extD]; omega

/-- `extEps G j > 0`. -/
theorem extEps_pos (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) : 0 < extEps G j :=
  div_pos G.r_pos (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (G.m_ne_ends j).1)))

/-- `extEps G j < 1 / 2`. -/
theorem extEps_lt_half (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) : extEps G j < 1 / 2 := by
  have h1 := (G.four_r_lt_len j).2
  have hpos : 0 < ‖G.m j - (ends j).1‖ := by linarith [G.r_pos]
  dsimp only [extEps]; rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith [G.r_pos]

/-- Explicit vertex sequence `Fin (p j + 1) → ℂ` for long path `j`. -/
noncomputable def extPts (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (k : Fin (p j + 1)) : ℂ :=
  (buildPathList (ends j).1 (G.m j) (ends j).2 G.r (extEps G j) (extD G p j) (extXs G j))[k.val]'(by
    rw [length_buildPathList, extXs, List.length_map, extD_add G hp j]; exact k.isLt)

/-- `extPts` starts at `(ends j).1`. -/
theorem extPts_zero (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) :
    extPts G hp j 0 = (ends j).1 := by
  dsimp only [extPts, buildPathList]; simp

/-- `extPts` ends at `(ends j).2`. -/
theorem extPts_last (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) :
    extPts G hp j (Fin.last (p j)) = (ends j).2 := by
  dsimp only [extPts, buildPathList]
  have hpre : (((ends j).1 :: (List.range (extD G p j)).map fun (a : ℕ) =>
        segPt (ends j).1 (G.m j) ((((a + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j)) ++
      [G.m j] ++ (extXs G j).flatMap fun q =>
        [segPt (G.m j) (ends j).2 q.1 - G.r • unitVec ((ends j).2 - G.m j),
          reflJogPt (segPt (G.m j) (ends j).2 q.1) (unitVec ((ends j).2 - G.m j)) q.2 G.r,
          segPt (G.m j) (ends j).2 q.1 + G.r • unitVec ((ends j).2 - G.m j)]).length = p j := by
    rw [List.length_append, List.length_append, length_jogFlatMap, extXs, List.length_map]
    simp only [List.length_cons, List.length_nil, List.length_map, List.length_range]
    have := extD_add G hp j; omega
  simp only [Fin.val_last]
  rw [List.getElem_append_right (by omega)]
  simp

/-- Stub vertex lookup for `k ≤ extD G p j + 1`. -/
theorem extPts_stub_eq (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (k : ℕ)
    (hk : k ≤ extD G p j + 1) :
    extPts G hp j ⟨k, by have := extD_add G hp j; omega⟩ =
      if k = 0 then (ends j).1
      else if k = extD G p j + 1 then G.m j
      else segPt (ends j).1 (G.m j) (((k : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) := by
  simp only [extPts, buildPathList]
  have hlen_s : ((ends j).1 :: (List.range (extD G p j)).map fun (a : ℕ) =>
      segPt (ends j).1 (G.m j) ((((a + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j)).length =
      extD G p j + 1 := by simp
  have hlen_sm : (((ends j).1 :: (List.range (extD G p j)).map fun (a : ℕ) =>
      segPt (ends j).1 (G.m j) ((((a + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j)) ++
      [G.m j]).length = extD G p j + 2 := by rw [List.length_append, hlen_s]; simp
  rw [List.getElem_append_left (by rw [List.length_append, hlen_sm]; omega),
    List.getElem_append_left (by rw [hlen_sm]; omega)]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hkd : k = extD G p j + 1
    · subst hkd
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [List.getElem_append_right (by rw [hlen_s])]; simp
    · simp only [hk0, hkd, ↓reduceIte]
      rw [List.getElem_append_left (by rw [hlen_s]; omega)]
      cases k with
      | zero => exact absurd rfl hk0
      | succ k' =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]

/-- Jog vertex lookup for crossing `q : Fin (G.sortedSegs j).length`. -/
theorem extPts_jog_eq (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (q : Fin (G.sortedSegs j).length) :
    let e := (G.sortedSegs j)[q]
    let x := extCrossPt G j e
    let u := unitVec ((ends j).2 - G.m j)
    let d := unitVec (e.2 - e.1)
    let idx0 := extD G p j + 2 + 3 * q.val
    idx0 + 2 < p j ∧
    extPts G hp j ⟨idx0, by have := extD_add G hp j; omega⟩ = x - G.r • u ∧
    extPts G hp j ⟨idx0 + 1, by have := extD_add G hp j; omega⟩ = reflJogPt x u d G.r ∧
    extPts G hp j ⟨idx0 + 2, by have := extD_add G hp j; omega⟩ = x + G.r • u := by
  have hlt_p : extD G p j + 2 + 3 * q.val + 2 < p j := by have := extD_add G hp j; omega
  have hlen_sm : (((ends j).1 :: (List.range (extD G p j)).map fun (a : ℕ) =>
      segPt (ends j).1 (G.m j) ((((a + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j)) ++
      [G.m j]).length = extD G p j + 2 := by simp
  have hget : ∀ (o : Fin 3),
      extPts G hp j ⟨extD G p j + 2 + 3 * q.val + o.val, by omega⟩ =
        ([extCrossPt G j (G.sortedSegs j)[q] - G.r • unitVec ((ends j).2 - G.m j),
          reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
            (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r,
          extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j)])[o.val] := by
    intro o
    simp only [extPts, buildPathList]
    have hlt_left : extD G p j + 2 + 3 * q.val + o.val <
        (((ends j).1 :: (List.range (extD G p j)).map fun (a : ℕ) =>
          segPt (ends j).1 (G.m j) ((((a + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j)) ++
          [G.m j] ++ (extXs G j).flatMap fun w =>
            [segPt (G.m j) (ends j).2 w.1 - G.r • unitVec ((ends j).2 - G.m j),
              reflJogPt (segPt (G.m j) (ends j).2 w.1) (unitVec ((ends j).2 - G.m j)) w.2 G.r,
              segPt (G.m j) (ends j).2 w.1 + G.r • unitVec ((ends j).2 - G.m j)]).length := by
      rw [List.length_append, hlen_sm, length_jogFlatMap, extXs, List.length_map]; omega
    rw [List.getElem_append_left hlt_left, List.getElem_append_right (by rw [hlen_sm]; omega)]
    have hq_xs : q.val < (extXs G j).length := by simp [extXs]
    have hflat := getElem_jogFlatMap (G.m j) (ends j).2 G.r (extXs G j) q.val hq_xs o
    have hxs_get : (extXs G j)[q.val]'hq_xs =
        (crossParam (G.m j) (ends j).2 ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2,
          unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) := by simp [extXs]
    simp only [hxs_get] at hflat
    simp only [extCrossPt_eq]
    convert hflat using 2
    rw [hlen_sm]; omega
  refine ⟨hlt_p, ?_, ?_, ?_⟩
  · simpa using hget 0
  · simpa using hget 1
  · simpa using hget 2

/-- Reflection jog algebraic specification for crossing `(j, q)`. -/
theorem extPts_jog_spec (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    (q : Fin (G.sortedSegs j).length) :
    let e := (G.sortedSegs j)[q]
    let x := extCrossPt G j e
    let u := unitVec ((ends j).2 - G.m j)
    let d := unitVec (e.2 - e.1)
    let v₁ := x - G.r • u
    let v₂ := reflJogPt x u d G.r
    let v₃ := x + G.r • u
    ‖v₁ - x‖ = G.r ∧ ‖v₂ - x‖ = G.r ∧ ‖v₃ - x‖ = G.r ∧
    Orthogonal (v₃ - v₂) d ∧
    segPt v₂ v₃ (1 / 2) = x + (G.r * dot2 u d) • d ∧
    |G.r * dot2 u d| < G.r ∧
    (∀ s : ℝ, cross2 d (segPt v₁ v₂ s - x) = G.r * cross2 u d) ∧
    (∀ s : ℝ, s ≠ 0 → cross2 u (segPt v₁ v₂ s - x) ≠ 0) ∧
    (∀ s : ℝ, s ≠ 1 → cross2 u (segPt v₂ v₃ s - x) ≠ 0) ∧
    cross2 (v₂ - v₁) (v₃ - v₂) ≠ 0 ∧
    cross2 u d ≠ 0 ∧ dot2 u d ≠ 0 := by
  set e := (G.sortedSegs j)[q]
  have he_mem : e ∈ G.sortedSegs j := List.getElem_mem _
  have he_prev : e ∈ prevSegs S₀ ends G.m j.val := ((G.mem_sortedSegs j e).mp he_mem).1
  have he_all : e ∈ prevSegs S₀ ends G.m t := by
    rcases (mem_prevSegs_iff _ _ _ _ _).mp he_prev with h | ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl h)
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨r, hr.trans j.isLt, heq⟩))
    · exact (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inr ⟨r, hr.trans j.isLt, heq⟩))
  have hnp := G.nonpar j e he_prev
  have hu : dot2 (unitVec ((ends j).2 - G.m j)) (unitVec ((ends j).2 - G.m j)) = 1 :=
    dot2_unitVec (sub_ne_zero.mpr (G.m_ne_ends j).2.symm)
  have hd : dot2 (unitVec (e.2 - e.1)) (unitVec (e.2 - e.1)) = 1 :=
    dot2_unitVec (sub_ne_zero.mpr (G.allSegs_ne e he_all).symm)
  have hnu : ‖(ends j).2 - G.m j‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (G.m_ne_ends j).2.symm))
  have hnd : ‖e.2 - e.1‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (G.allSegs_ne e he_all).symm))
  have hdot : dot2 (unitVec ((ends j).2 - G.m j)) (unitVec (e.2 - e.1)) ≠ 0 := by
    rw [unitVec_eq, unitVec_eq, dot2_smul_left, dot2_smul_right, dot2_comm]
    exact mul_ne_zero hnu (mul_ne_zero hnd hnp.2)
  have hcross : cross2 (unitVec ((ends j).2 - G.m j)) (unitVec (e.2 - e.1)) ≠ 0 := by
    rw [unitVec_eq, unitVec_eq, cross2_smul_left, cross2_smul_right, cross2_antisymm]
    exact mul_ne_zero hnu (mul_ne_zero hnd (neg_ne_zero.mpr hnp.1))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    reflection_jog_spec G.r_pos hu hd hdot hcross
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hcross, hdot⟩

/-! ### 3. Ball-Avoidance and Zone Classification Helpers -/

/-- Any point within `2 * G.r` of a crossing point avoids `prevPts V₀ S₀ G.m t`. -/
theorem extBall_avoid_pt (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) (e : ℂ × ℂ)
    (he : e ∈ G.sortedSegs j) (p : ℂ) (hp : p ∈ prevPts V₀ S₀ G.m t) (z : ℂ)
    (hz : ‖z - extCrossPt G j e‖ ≤ 2 * G.r) : z ≠ p := by
  intro hzp
  have hdist := G.cross_dist_pt j e he p hp
  rw [← extCrossPt_eq, norm_sub_rev, ← hzp] at hdist
  linarith [G.four_r_lt_pt, G.r_pos]

/-- No point inside `closedBall (extCrossPt G j e) G.r` lies within `< G.r / 2` of any
`p ∈ prevPts V₀ S₀ G.m t`. -/
theorem extJog_not_near_allPts (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) (e : ℂ × ℂ)
    (he : e ∈ G.sortedSegs j) (p : ℂ) (hp : p ∈ prevPts V₀ S₀ G.m t) (z : ℂ)
    (hz : ‖z - extCrossPt G j e‖ ≤ G.r) (hzp : ‖z - p‖ < G.r / 2) : False := by
  have hdist := G.cross_dist_pt j e he p hp
  rw [← extCrossPt_eq] at hdist
  have htri : ‖extCrossPt G j e - p‖ ≤ ‖extCrossPt G j e - z‖ + ‖z - p‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ z _
  rw [norm_sub_rev (extCrossPt G j e) z] at htri
  linarith [G.four_r_lt_pt, G.r_pos]

/-- Initial stub points `segPt (ends j).1 (G.m j) τ` (`0 < τ < extEps G j`) lie within
`< G.r / 2` of `(ends j).1`. -/
theorem extStub_near (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) (extEps G j)) :
    ‖segPt (ends j).1 (G.m j) τ - (ends j).1‖ < G.r / 2 := by
  have hn := norm_segPt_sub_segPt (ends j).1 (G.m j) τ 0
  rw [segPt_zero, sub_zero, abs_of_pos hτ.1] at hn
  rw [hn]
  have hpos : 0 < ‖G.m j - (ends j).1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (G.m_ne_ends j).1)
  have hε_eq : extEps G j * ‖G.m j - (ends j).1‖ = G.r / 2 := by dsimp only [extEps]; field_simp
  nlinarith [hτ.2]

/-- Open stub points avoid `V₀`. -/
theorem extStub_not_V₀ (G : GenericPathSetup V₀ S₀ ends) (j : Fin t) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : segPt (ends j).1 (G.m j) τ ∉ V₀ := by
  intro hv
  have hne : segPt (ends j).1 (G.m j) τ ≠ (ends j).1 := fun h => by
    linarith [segPt_inj_of_ne (G.m_ne_ends j).1.symm (h.trans (segPt_zero _ _).symm), hτ.1]
  have hcol : cross2 (segPt (ends j).1 (G.m j) τ - (ends j).1) (G.m j - (ends j).1) = 0 := by
    rw [segPt_eq, add_sub_cancel_left, cross2_smul_left, cross2_self, mul_zero]
  exact G.L1 j _ ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hv)) hne hcol

/-- Open stub points differ from every near-point `G.m jb`. -/
theorem extStub_ne_m (G : GenericPathSetup V₀ S₀ ends) (ja jb : Fin t) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) : segPt (ends ja).1 (G.m ja) τ ≠ G.m jb := by
  intro heq
  rcases lt_trichotomy ja.val jb.val with hlt | hjeq | hgt
  · exact G.stub_avoid jb ((ends ja).1, G.m ja)
      ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨ja, hlt, rfl⟩))) 1 ⟨zero_lt_one, le_rfl⟩
      ((onClosedSeg_iff _ _ _).mpr ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, by rw [segPt_one, heq]⟩)
  · have hj : ja = jb := Fin.ext hjeq; subst hj
    linarith [segPt_inj_of_ne (G.m_ne_ends ja).1.symm (heq.trans (segPt_one _ _).symm), hτ.2]
  · exact G.stub_avoid ja ((ends jb).1, G.m jb)
      ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨jb, hgt, rfl⟩))) τ ⟨hτ.1, hτ.2.le⟩
      ((onClosedSeg_iff _ _ _).mpr ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [segPt_one, heq]⟩)

/-- Every interior vertex `extPts G hp j k` (`0 < k < p j`) lies in one of 3 mutually exclusive
index zones: initial stub, near-point `G.m j`, or one of the 3 jog vertices of crossing `q`. -/
theorem extPts_vert_zone (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (k : Fin (p j + 1))
    (hk0 : 0 < k.val) (hkp : k.val < p j) :
    (k.val ≤ extD G p j ∧
      extPts G hp j k =
        segPt (ends j).1 (G.m j) (((k.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j) ∧
      ((k.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j ∈ Set.Ioo (0 : ℝ) (extEps G j)) ∨
    (k.val = extD G p j + 1 ∧ extPts G hp j k = G.m j) ∨
    (∃ (q : Fin (G.sortedSegs j).length) (o : Fin 3),
      k.val = extD G p j + 2 + 3 * q.val + o.val ∧
      ‖extPts G hp j k - extCrossPt G j (G.sortedSegs j)[q]‖ = G.r ∧
      (o = 0 → extPts G hp j k =
        extCrossPt G j (G.sortedSegs j)[q] - G.r • unitVec ((ends j).2 - G.m j)) ∧
      (o = 1 → extPts G hp j k =
        reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
          (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r) ∧
      (o = 2 → extPts G hp j k =
        extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j))) := by
  by_cases h1 : k.val ≤ extD G p j
  · left
    have heq := extPts_stub_eq G hp j k.val (by omega)
    have hne0 : k.val ≠ 0 := by omega
    have hned : k.val ≠ extD G p j + 1 := by omega
    simp only [hne0, hned, ↓reduceIte] at heq
    refine ⟨h1, heq, mul_pos (div_pos (Nat.cast_pos.mpr hk0) (by positivity)) (extEps_pos G j), ?_⟩
    have hf : (k.val : ℝ) / (extD G p j + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show k.val < extD G p j + 1 by omega)
    nlinarith [extEps_pos G j]
  · by_cases h2 : k.val = extD G p j + 1
    · right; left
      have heq := extPts_stub_eq G hp j k.val (by omega)
      have hkeq : (⟨k.val, by have := extD_add G hp j; omega⟩ : Fin (p j + 1)) = k := Fin.eta k _
      rw [hkeq] at heq
      simp only [h2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heq
      exact ⟨h2, heq⟩
    · right; right
      set off := k.val - (extD G p j + 2)
      have hqv_lt : off / 3 < (G.sortedSegs j).length := by have := extD_add G hp j; omega
      let q : Fin (G.sortedSegs j).length := ⟨off / 3, hqv_lt⟩
      let o : Fin 3 := ⟨off % 3, Nat.mod_lt off (by decide)⟩
      have hoff : k.val = extD G p j + 2 + 3 * q.val + o.val := by
        simp only [q, o]; have := Nat.div_add_mod off 3; omega
      have hj := extPts_jog_eq G hp j q
      have hsp := extPts_jog_spec G j q
      have h0_eq : o = 0 → extPts G hp j k =
          extCrossPt G j (G.sortedSegs j)[q] - G.r • unitVec ((ends j).2 - G.m j) := by
        intro ho
        have hk' : k = ⟨extD G p j + 2 + 3 * q.val, by have := extD_add G hp j; omega⟩ :=
          Fin.ext (by rw [hoff, ho]; simp)
        rw [hk', hj.2.1]
      have h1_eq : o = 1 → extPts G hp j k =
          reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
            (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r := by
        intro ho
        have hk' : k = ⟨extD G p j + 2 + 3 * q.val + 1, by have := extD_add G hp j; omega⟩ :=
          Fin.ext (by rw [hoff, ho]; simp)
        rw [hk', hj.2.2.1]
      have h2_eq : o = 2 → extPts G hp j k =
          extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j) := by
        intro ho
        have hk' : k = ⟨extD G p j + 2 + 3 * q.val + 2, by have := extD_add G hp j; omega⟩ :=
          Fin.ext (by rw [hoff, ho]; simp)
        rw [hk', hj.2.2.2]
      refine ⟨q, o, hoff, ?_, h0_eq, h1_eq, h2_eq⟩
      have hov : o = 0 ∨ o = 1 ∨ o = 2 := by
        have hlt := o.isLt
        rcases (show o.val = 0 ∨ o.val = 1 ∨ o.val = 2 by omega) with hv | hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Or.inl (Fin.ext hv))
        · exact Or.inr (Or.inr (Fin.ext hv))
      rcases hov with ho | ho | ho
      · rw [h0_eq ho]; exact hsp.1
      · rw [h1_eq ho]; exact hsp.2.1
      · rw [h2_eq ho]; exact hsp.2.2.1

/-- Every interior vertex avoids `V₀`. -/
theorem extPts_not_V₀ (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (k : Fin (p j + 1))
    (hk0 : 0 < k.val) (hkp : k.val < p j) : extPts G hp j k ∉ V₀ := by
  intro hv
  rcases extPts_vert_zone G hp j k hk0 hkp with ⟨_, heq, hτ⟩ | ⟨_, heq⟩ | ⟨q, _, _, hnr, _⟩
  · exact extStub_not_V₀ G j ⟨hτ.1, hτ.2.trans ((extEps_lt_half G j).trans (by norm_num))⟩
      (heq ▸ hv)
  · exact G.m_notV j (heq ▸ hv)
  · exact extBall_avoid_pt G j (G.sortedSegs j)[q] (List.getElem_mem _) (extPts G hp j k)
      ((mem_prevPts_iff _ _ _ _ _).mpr (Or.inl hv)) (extPts G hp j k) (by linarith [G.r_pos]) rfl

/-- None of the 3 jog vertices for `(j, q)` lies on the crossed segment `(G.sortedSegs j)[q]`. -/
theorem extJog_vert_not_on_crossed (G : GenericPathSetup V₀ S₀ ends) (j : Fin t)
    (q : Fin (G.sortedSegs j).length) (o : Fin 3) {z : ℂ}
    (h0 : o = 0 → z = extCrossPt G j (G.sortedSegs j)[q] - G.r • unitVec ((ends j).2 - G.m j))
    (h1 : o = 1 → z = reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
      (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r)
    (h2 : o = 2 → z = extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j)) :
    ¬ OnClosedSeg ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2 z := by
  intro hon
  set e := (G.sortedSegs j)[q]
  have hsp := extPts_jog_spec G j q
  have hcross_ne : G.r * cross2 (unitVec ((ends j).2 - G.m j)) (unitVec (e.2 - e.1)) ≠ 0 :=
    mul_ne_zero G.r_pos.ne' hsp.2.2.2.2.2.2.2.2.2.2.1
  have hon_col : cross2 (unitVec (e.2 - e.1)) (z - extCrossPt G j e) = 0 := by
    obtain ⟨w₁, _, hw₁⟩ := (onClosedSeg_iff _ _ _).mp hon
    obtain ⟨w₂, _, hw₂⟩ := (onOpenSeg_iff _ _ _).mp (G.cross_spec j e (List.getElem_mem _)).2
    have hsub : z - extCrossPt G j e = (w₁ - w₂) • (e.2 - e.1) := by
      rw [extCrossPt_eq, ← hw₁, ← hw₂, segPt_eq, segPt_eq]
      simp only [Complex.real_smul]; push_cast; ring
    rw [hsub, unitVec_eq, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
  fin_cases o
  · have hv := h0 rfl; have := hsp.2.2.2.2.2.2.1 0
    rw [segPt_zero, ← hv] at this; exact hcross_ne (this.symm.trans hon_col)
  · have hv := h1 rfl; have := hsp.2.2.2.2.2.2.1 1
    rw [segPt_one, ← hv] at this; exact hcross_ne (this.symm.trans hon_col)
  · have hv := h2 rfl
    have hsub : z - extCrossPt G j e = G.r • unitVec ((ends j).2 - G.m j) := by rw [hv]; ring
    rw [hsub, cross2_smul_right, cross2_antisymm] at hon_col
    exact hcross_ne (by linarith)

/-- Every interior vertex avoids every closed base segment `e ∈ S₀`. -/
theorem extPts_not_S₀ (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (k : Fin (p j + 1))
    (hk0 : 0 < k.val) (hkp : k.val < p j) {e : ℂ × ℂ} (heS : e ∈ S₀) :
    ¬ OnClosedSeg e.1 e.2 (extPts G hp j k) := by
  intro hon
  have he_prev : e ∈ prevSegs S₀ ends G.m j.val := (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl heS)
  have he_all : e ∈ prevSegs S₀ ends G.m t := (mem_prevSegs_iff _ _ _ _ _).mpr (Or.inl heS)
  rcases extPts_vert_zone G hp j k hk0 hkp with ⟨_, heq, hτ⟩ | ⟨_, heq⟩ | ⟨q, o, _, hnr, h0, h1, h2⟩
  · exact G.stub_avoid j e he_prev _
      ⟨hτ.1, (hτ.2.trans ((extEps_lt_half G j).trans (by norm_num))).le⟩ (heq ▸ hon)
  · exact G.stub_avoid j e he_prev 1 ⟨zero_lt_one, le_rfl⟩ (by rw [segPt_one, ← heq]; exact hon)
  · by_cases hsame : e = (G.sortedSegs j)[q]
    · subst hsame; exact extJog_vert_not_on_crossed G j q o h0 h1 h2 hon
    · have hne_ch : e ≠ (G.m j, (ends j).2) := fun hch =>
        G.stub_avoid j e he_prev 1 ⟨zero_lt_one, le_rfl⟩
          ((onClosedSeg_iff _ _ _).mpr ⟨0, ⟨le_rfl, zero_le_one⟩,
            by rw [hch, segPt_zero, segPt_one]⟩)
      exact G.ball_avoid_seg j (G.sortedSegs j)[q] (List.getElem_mem _) e he_all hne_ch hsame
        (extPts G hp j k) (by rw [← extCrossPt_eq]; linarith [G.r_pos]) hon

/-- All interior vertices are pairwise distinct across all `(j, k)`. -/
theorem extPts_inj (G : GenericPathSetup V₀ S₀ ends)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    {p : Fin t → ℕ} (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j)
    (j₁ j₂ : Fin t) (k₁ : Fin (p j₁ + 1)) (k₂ : Fin (p j₂ + 1))
    (hk10 : 0 < k₁.val) (hk1p : k₁.val < p j₁) (hk20 : 0 < k₂.val) (hk2p : k₂.val < p j₂)
    (heq : extPts G hp j₁ k₁ = extPts G hp j₂ k₂) : j₁ = j₂ ∧ k₁.val = k₂.val := by
  have hallPts_s : ∀ j, (ends j).1 ∈ prevPts V₀ S₀ G.m t := fun j =>
    (mem_prevPts_iff _ _ _ _ _).mpr (Or.inl (hends_mem j).1)
  have hallPts_m : ∀ j, G.m j ∈ prevPts V₀ S₀ G.m t := fun j =>
    (mem_prevPts_iff _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨j, j.isLt, rfl⟩)))
  rcases extPts_vert_zone G hp j₁ k₁ hk10 hk1p with
      ⟨_, h1, hτ1⟩ | ⟨hk1m, h1⟩ | ⟨q₁, o₁, hk1j, hn1, ha1, hb1, hc1⟩ <;>
    rcases extPts_vert_zone G hp j₂ k₂ hk20 hk2p with
        ⟨_, h2, hτ2⟩ | ⟨hk2m, h2⟩ | ⟨q₂, o₂, hk2j, hn2, ha2, hb2, hc2⟩
  · have hτ1' : _ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hτ1.1, hτ1.2.trans ((extEps_lt_half G j₁).trans (by norm_num))⟩
    have hτ2' : _ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hτ2.1, hτ2.2.trans ((extEps_lt_half G j₂).trans (by norm_num))⟩
    have hj : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact G.stub_avoid j₂ ((ends j₁).1, G.m j₁)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₁, hlt, rfl⟩))) _
          ⟨hτ2'.1, hτ2'.2.le⟩ ((onClosedSeg_iff _ _ _).mpr
            ⟨_, ⟨hτ1'.1.le, hτ1'.2.le⟩, h1.symm.trans (heq.trans h2)⟩)
      · exact G.stub_avoid j₁ ((ends j₂).1, G.m j₂)
          ((mem_prevSegs_iff _ _ _ _ _).mpr (Or.inr (Or.inl ⟨j₂, hgt, rfl⟩))) _
          ⟨hτ1'.1, hτ1'.2.le⟩ ((onClosedSeg_iff _ _ _).mpr
            ⟨_, ⟨hτ2'.1.le, hτ2'.2.le⟩, h2.symm.trans (heq.symm.trans h1)⟩)
    subst hj
    have hp_eq := segPt_inj_of_ne (G.m_ne_ends j₁).1.symm (h1.symm.trans (heq.trans h2))
    have hdiv_eq : (k₁.val : ℝ) / (extD G p j₁ + 1 : ℝ) = (k₂.val : ℝ) / (extD G p j₁ + 1 : ℝ) :=
      mul_right_cancel₀ (extEps_pos G j₁).ne' hp_eq
    have hcast : (k₁.val : ℝ) = (k₂.val : ℝ) :=
      (div_left_inj₀ (by positivity : (extD G p j₁ + 1 : ℝ) ≠ 0)).mp hdiv_eq
    exact ⟨rfl, by exact_mod_cast hcast⟩
  · exact (extStub_ne_m G j₁ j₂ ⟨hτ1.1, hτ1.2.trans ((extEps_lt_half G j₁).trans (by norm_num))⟩
      (h1.symm.trans (heq.trans h2))).elim
  · exact (extJog_not_near_allPts G j₂ (G.sortedSegs j₂)[q₂] (List.getElem_mem _) (ends j₁).1
      (hallPts_s j₁) (extPts G hp j₂ k₂) hn2.le (heq ▸ h1 ▸ extStub_near G j₁ hτ1)).elim
  · exact (extStub_ne_m G j₂ j₁ ⟨hτ2.1, hτ2.2.trans ((extEps_lt_half G j₂).trans (by norm_num))⟩
      (h2.symm.trans (heq.symm.trans h1))).elim
  · have hj : j₁ = j₂ := by
      by_contra hne; exact G.m_inj j₁ j₂ hne (h1.symm.trans (heq.trans h2))
    subst hj; exact ⟨rfl, hk1m.trans hk2m.symm⟩
  · exact (extBall_avoid_pt G j₂ (G.sortedSegs j₂)[q₂] (List.getElem_mem _) (G.m j₁)
      (hallPts_m j₁) (extPts G hp j₂ k₂) (by linarith [G.r_pos]) (heq.symm.trans h1)).elim
  · exact (extJog_not_near_allPts G j₁ (G.sortedSegs j₁)[q₁] (List.getElem_mem _) (ends j₂).1
      (hallPts_s j₂) (extPts G hp j₁ k₁) hn1.le (heq.symm ▸ h2 ▸ extStub_near G j₂ hτ2)).elim
  · exact (extBall_avoid_pt G j₁ (G.sortedSegs j₁)[q₁] (List.getElem_mem _) (G.m j₂)
      (hallPts_m j₂) (extPts G hp j₁ k₁) (by linarith [G.r_pos]) (heq.trans h2)).elim
  · have hj : j₁ = j₂ := by
      by_contra hne
      exact G.ball_disj j₁ j₂ (G.sortedSegs j₁)[q₁] (G.sortedSegs j₂)[q₂]
        (List.getElem_mem _) (List.getElem_mem _) (Or.inl hne)
        (extPts G hp j₁ k₁) hn1.le (heq ▸ hn2.le)
    subst hj
    have hq : q₁ = q₂ := by
      by_contra hne
      have he_ne : (G.sortedSegs j₁)[q₁] ≠ (G.sortedSegs j₁)[q₂] := fun h =>
        hne ((List.nodup_iff_injective_getElem.mp (G.nodup_sortedSegs j₁)) h)
      exact G.ball_disj j₁ j₁ (G.sortedSegs j₁)[q₁] (G.sortedSegs j₁)[q₂]
        (List.getElem_mem _) (List.getElem_mem _) (Or.inr he_ne)
        (extPts G hp j₁ k₁) hn1.le (heq ▸ hn2.le)
    subst hq
    have hsp := extPts_jog_spec G j₁ q₁
    have hnoncol := hsp.2.2.2.2.2.2.2.2.2.1
    have hv13 : extCrossPt G j₁ (G.sortedSegs j₁)[q₁] - G.r • unitVec ((ends j₁).2 - G.m j₁) ≠
        extCrossPt G j₁ (G.sortedSegs j₁)[q₁] + G.r • unitVec ((ends j₁).2 - G.m j₁) := by
      intro h
      have h0 : (2 * G.r) • unitVec ((ends j₁).2 - G.m j₁) = 0 := by
        have : (2 * G.r) • unitVec ((ends j₁).2 - G.m j₁) =
            (extCrossPt G j₁ (G.sortedSegs j₁)[q₁] + G.r • unitVec ((ends j₁).2 - G.m j₁)) -
            (extCrossPt G j₁ (G.sortedSegs j₁)[q₁] - G.r • unitVec ((ends j₁).2 - G.m j₁)) := by
          rw [two_mul, add_smul]; ring
        rw [this, h, sub_self]
      have hu0 := (smul_eq_zero.mp h0).resolve_left (by linarith [G.r_pos])
      have h1 := dot2_unitVec (sub_ne_zero.mpr (G.m_ne_ends j₁).2.symm)
      rw [hu0, dot2_eq] at h1; simp at h1
    have ho : o₁ = o₂ := by
      fin_cases o₁ <;> fin_cases o₂
      · rfl
      · exfalso; rw [← ha1 rfl, ← hb2 rfl, heq, sub_self, cross2_eq] at hnoncol
        simp at hnoncol
      · exact (hv13 ((ha1 rfl).symm.trans (heq.trans (hc2 rfl)))).elim
      · exfalso; rw [← hb1 rfl, ← ha2 rfl, heq, sub_self, cross2_eq] at hnoncol
        simp at hnoncol
      · rfl
      · exfalso; rw [← hb1 rfl, ← hc2 rfl, heq, sub_self, cross2_eq] at hnoncol
        simp at hnoncol
      · exact (hv13 ((ha2 rfl).symm.trans (heq.symm.trans (hc1 rfl)))).elim
      · exfalso; rw [← hc1 rfl, ← hb2 rfl, heq, sub_self, cross2_eq] at hnoncol
        simp at hnoncol
      · rfl
    subst ho
    exact ⟨rfl, hk1j.trans hk2j.symm⟩

/-- Every consecutive segment of `extPts` is non-degenerate. -/
theorem extPts_seg_ne (G : GenericPathSetup V₀ S₀ ends)
    (hends_mem : ∀ j, (ends j).1 ∈ V₀ ∧ (ends j).2 ∈ V₀)
    {p : Fin t → ℕ} (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (i : Fin (p j)) :
    extPts G hp j i.castSucc ≠ extPts G hp j i.succ := by
  intro heq
  by_cases hi0 : i.val = 0
  · have ha : extPts G hp j i.castSucc = (ends j).1 :=
      (congrArg (extPts G hp j) (Fin.ext hi0)).trans (extPts_zero G hp j)
    have hsucc_lt : i.succ.val < p j := by
      have := extD_add G hp j; simp only [Fin.val_succ]; omega
    exact extPts_not_V₀ G hp j i.succ (by simp) hsucc_lt (heq ▸ ha ▸ (hends_mem j).1)
  · by_cases hil : i.succ.val = p j
    · have hb : extPts G hp j i.succ = (ends j).2 :=
        (congrArg (extPts G hp j) (Fin.ext hil)).trans (extPts_last G hp j)
      exact extPts_not_V₀ G hp j i.castSucc
        (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)
        (heq.symm ▸ hb ▸ (hends_mem j).2)
    · have := (extPts_inj G hends_mem hp j j i.castSucc i.succ
        (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)
        (by simp) (by simp only [Fin.val_succ] at hil ⊢; omega) heq).2
      simp only [Fin.val_castSucc, Fin.val_succ] at this; omega

/-- 4-way geometric classification of every segment
`(extPts G hp j i.castSucc, extPts G hp j i.succ)`: `stubSub`, `chordPiece`, `jogPar`, or
`jogCross`. -/
theorem extPts_seg_class (G : GenericPathSetup V₀ S₀ ends) {p : Fin t → ℕ}
    (hp : ∀ j, 3 * (S₀.card + 2 * t) + 2 ≤ p j) (j : Fin t) (i : Fin (p j)) :
    let a := extPts G hp j i.castSucc; let b := extPts G hp j i.succ
    (i.val ≤ extD G p j ∧ ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      a = segPt (ends j).1 (G.m j) α ∧ b = segPt (ends j).1 (G.m j) β) ∨
    (∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      a = segPt (G.m j) (ends j).2 α ∧ b = segPt (G.m j) (ends j).2 β ∧
      (∀ q : Fin (G.sortedSegs j).length,
        let τ := crossParam (G.m j) (ends j).2 ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2
        let δ := G.r / ‖(ends j).2 - G.m j‖
        β ≤ τ - δ ∨ τ + δ ≤ α) ∧
      (∀ z : ℂ, OnOpenSeg a b z → ∀ q : Fin (G.sortedSegs j).length,
        G.r < ‖z - extCrossPt G j (G.sortedSegs j)[q]‖)) ∨
    (∃ q : Fin (G.sortedSegs j).length,
      a = extCrossPt G j (G.sortedSegs j)[q] - G.r • unitVec ((ends j).2 - G.m j) ∧
      b = reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
        (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r) ∨
    (∃ q : Fin (G.sortedSegs j).length,
      a = reflJogPt (extCrossPt G j (G.sortedSegs j)[q]) (unitVec ((ends j).2 - G.m j))
        (unitVec (((G.sortedSegs j)[q]).2 - ((G.sortedSegs j)[q]).1)) G.r ∧
      b = extCrossPt G j (G.sortedSegs j)[q] + G.r • unitVec ((ends j).2 - G.m j)) := by
  by_cases h1 : i.val ≤ extD G p j
  · left
    have ha := extPts_stub_eq G hp j i.val (by omega)
    have hb := extPts_stub_eq G hp j (i.val + 1) (by omega)
    have hne_b0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hne_b0, ↓reduceIte] at hb
    refine ⟨h1, ((i.val : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j,
      if i.val = extD G p j then 1
      else (((i.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ)) * extEps G j,
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (extEps_pos G j).le,
      ?_, ?_, ?_, ?_⟩
    · split_ifs with hid
      · have h1' : (i.val : ℝ) / (extD G p j + 1 : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast (show i.val < extD G p j + 1 by omega)
        have h2' := extEps_lt_half G j; nlinarith [extEps_pos G j]
      · exact mul_lt_mul_of_pos_right
          (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i.val) (by positivity))
          (extEps_pos G j)
    · split_ifs with hid
      · exact le_rfl
      · have h1' : ((i.val + 1 : ℕ) : ℝ) / (extD G p j + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (show i.val + 1 ≤ extD G p j + 1 by omega)
        have h2' := extEps_lt_half G j; nlinarith [extEps_pos G j]
    · change extPts G hp j ⟨i.val, _⟩ = _; rw [ha]
      by_cases hi0 : i.val = 0
      · simp [hi0, segPt_zero]
      · have hne : i.val ≠ extD G p j + 1 := by omega
        simp [hi0, hne]
    · change extPts G hp j ⟨i.val + 1, _⟩ = _; rw [hb]
      by_cases hid : i.val = extD G p j
      · simp [hid, segPt_one]
      · simp [hid]
  · set off := i.val - (extD G p j + 1)
    set qv := off / 3
    set rem := off % 3
    have hrem_lt : rem < 3 := Nat.mod_lt off (by decide)
    have hoff : i.val = extD G p j + 1 + 3 * qv + rem := by have := Nat.div_add_mod off 3; omega
    have hlen_p : p j = extD G p j + 3 * (G.sortedSegs j).length + 2 := by
      have := extD_add G hp j; omega
    interval_cases rem
    · right; left
      have hgap := G.param_gap j
      set δ := G.r / ‖(ends j).2 - G.m j‖
      have hlen_pos : 0 < ‖(ends j).2 - G.m j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (G.m_ne_ends j).2.symm)
      have hδ_pos : 0 < δ := div_pos G.r_pos hlen_pos
      let α : ℝ :=
        if h0 : qv = 0 then 0
        else crossParam (G.m j) (ends j).2
          ((G.sortedSegs j)[(⟨qv - 1, by omega⟩ : Fin (G.sortedSegs j).length)]).1
          ((G.sortedSegs j)[(⟨qv - 1, by omega⟩ : Fin (G.sortedSegs j).length)]).2 + δ
      let β : ℝ :=
        if hlast : qv = (G.sortedSegs j).length then 1
        else crossParam (G.m j) (ends j).2
          ((G.sortedSegs j)[(⟨qv, by omega⟩ : Fin (G.sortedSegs j).length)]).1
          ((G.sortedSegs j)[(⟨qv, by omega⟩ : Fin (G.sortedSegs j).length)]).2 - δ
      have hα0 : 0 ≤ α := by
        dsimp only [α]; split_ifs with h0
        · exact le_rfl
        · have := (hgap.1 ⟨qv - 1, by omega⟩).1; linarith
      have hβ1 : β ≤ 1 := by
        dsimp only [β]; split_ifs with hlast
        · exact le_rfl
        · have := (hgap.1 ⟨qv, by omega⟩).2; linarith
      have hαβ : α < β := by
        dsimp only [α, β]; split_ifs with h0 hlast
        · exact zero_lt_one
        · have := (hgap.1 ⟨qv, by omega⟩).1; linarith
        · have := (hgap.1 ⟨qv - 1, by omega⟩).2; linarith
        · have := hgap.2 ⟨qv - 1, by omega⟩ ⟨qv, by omega⟩ (by simp; omega); linarith
      have ha_eq : extPts G hp j i.castSucc = segPt (G.m j) (ends j).2 α := by
        dsimp only [α]; split_ifs with h0
        · have hm := extPts_stub_eq G hp j (extD G p j + 1) le_rfl
          have hne0 : extD G p j + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hne0, ↓reduceIte] at hm
          have hi' : i.castSucc = ⟨extD G p j + 1, by have := extD_add G hp j; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hi', hm, segPt_zero]
        · let q' : Fin (G.sortedSegs j).length := ⟨qv - 1, by omega⟩
          have hj := extPts_jog_eq G hp j q'
          have hi' : i.castSucc = ⟨extD G p j + 2 + 3 * q'.val + 2,
              by have := extD_add G hp j; omega⟩ := Fin.ext (by simp [q']; omega)
          rw [hi', hj.2.2.2, extCrossPt_eq, segPt_add_smul_unitVec (G.m_ne_ends j).2]
      have hb_eq : extPts G hp j i.succ = segPt (G.m j) (ends j).2 β := by
        dsimp only [β]; split_ifs with hlast
        · have hi' : i.succ = Fin.last (p j) := Fin.ext (by simp; omega)
          rw [hi', extPts_last, segPt_one]
        · let q' : Fin (G.sortedSegs j).length := ⟨qv, by omega⟩
          have hj := extPts_jog_eq G hp j q'
          have hi' : i.succ = ⟨extD G p j + 2 + 3 * q'.val,
              by have := extD_add G hp j; omega⟩ := Fin.ext (by simp [q']; omega)
          rw [hi', hj.2.1, extCrossPt_eq, segPt_sub_smul_unitVec (G.m_ne_ends j).2]
      have havoid : ∀ q : Fin (G.sortedSegs j).length,
          let τ := crossParam (G.m j) (ends j).2 ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2
          β ≤ τ - δ ∨ τ + δ ≤ α := by
        intro q
        by_cases hle : qv ≤ q.val
        · left
          have hnotlast : qv ≠ (G.sortedSegs j).length := by omega
          dsimp only [β]; simp only [hnotlast, ↓reduceDIte]
          rcases eq_or_lt_of_le hle with heq | hlt
          · have : q = ⟨qv, by omega⟩ := Fin.ext heq.symm; rw [this]
          · have := hgap.2 ⟨qv, by omega⟩ q hlt; linarith
        · right
          have hne0 : qv ≠ 0 := by omega
          dsimp only [α]; simp only [hne0, ↓reduceDIte]
          have hle' : q.val ≤ qv - 1 := by omega
          rcases eq_or_lt_of_le hle' with heq | hlt
          · have : q = ⟨qv - 1, by omega⟩ := Fin.ext heq; rw [this]
          · have := hgap.2 q ⟨qv - 1, by omega⟩ hlt; linarith
      refine ⟨α, β, hα0, hαβ, hβ1, ha_eq, hb_eq, havoid, fun z hz q => ?_⟩
      obtain ⟨u, hu, huz⟩ := (onOpenSeg_iff _ _ _).mp hz
      rw [ha_eq, hb_eq, segPt_subseg] at huz
      rw [← huz, extCrossPt_eq, norm_segPt_sub_segPt]
      have hlt_b : α + u * (β - α) < β := by nlinarith [hu.2]
      have hgt_a : α < α + u * (β - α) := by nlinarith [hu.1]
      have hδ_eq : δ * ‖(ends j).2 - G.m j‖ = G.r := div_mul_cancel₀ G.r hlen_pos.ne'
      rcases havoid q with hL | hR
      · have habs : δ < |α + u * (β - α) - crossParam (G.m j) (ends j).2
            ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2| := by
          rw [abs_of_neg (by linarith)]; linarith
        nlinarith
      · have habs : δ < |α + u * (β - α) - crossParam (G.m j) (ends j).2
            ((G.sortedSegs j)[q]).1 ((G.sortedSegs j)[q]).2| := by
          rw [abs_of_pos (by linarith)]; linarith
        nlinarith
    · right; right; left
      let q : Fin (G.sortedSegs j).length := ⟨qv, by omega⟩
      have hj := extPts_jog_eq G hp j q
      have h1' : i.castSucc = ⟨extD G p j + 2 + 3 * q.val, by have := extD_add G hp j; omega⟩ :=
        Fin.ext (by simp [q]; omega)
      have h2' : i.succ = ⟨extD G p j + 2 + 3 * q.val + 1, by have := extD_add G hp j; omega⟩ :=
        Fin.ext (by simp [q]; omega)
      exact ⟨q, by rw [h1', hj.2.1], by rw [h2', hj.2.2.1]⟩
    · right; right; right
      let q : Fin (G.sortedSegs j).length := ⟨qv, by omega⟩
      have hj := extPts_jog_eq G hp j q
      have h1' : i.castSucc = ⟨extD G p j + 2 + 3 * q.val + 1, by have := extD_add G hp j; omega⟩ :=
        Fin.ext (by simp [q]; omega)
      have h2' : i.succ = ⟨extD G p j + 2 + 3 * q.val + 2, by have := extD_add G hp j; omega⟩ :=
        Fin.ext (by simp [q]; omega)
      exact ⟨q, by rw [h1', hj.2.2.1], by rw [h2', hj.2.2.2]⟩

end Build

end Papers.arxiv_2308_10600
