module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.StructureBase

import Mathlib.Data.Finset.Card

/-!
# Orientation Dichotomy, Torus Closure, and Gap Partition (`lem:warpweft`)

Global orientation dichotomy (clockwise vs. anticlockwise), torus closure, gap dimension
invariance along warp and weft threads, and the free-cell partition into `n` rectangular gaps
(`lem:warpweft` of `arXiv:2306.03685`).

## Main declarations

- `Papers.arxiv_2306_03685.torusAdj`, `Papers.arxiv_2306_03685.freeCellGraph`: 4-connected
  torus adjacency and edge-connected free-cell graph.
- `Papers.arxiv_2306_03685.cellsAbove`, `Papers.arxiv_2306_03685.gapRegion`,
  `Papers.arxiv_2306_03685.topGapHeight`: intrinsic edge-connected gap region above `R_i` and
  height of `topGapCells`.
- `Papers.arxiv_2306_03685.neGapCells`, `Papers.arxiv_2306_03685.topGapCells`: north-east and
  top-adjacent gap rectangles associated with `R_i`.
- `Papers.arxiv_2306_03685.gapRegion_eq_topGapCells`,
  `Papers.arxiv_2306_03685.topGapCells_connectedComponent`,
  `Papers.arxiv_2306_03685.topGapCells_boundary_covered`,
  `Papers.arxiv_2306_03685.topGapCells_not_torusAdj_of_ne`: equality of `gapRegion` and
  `topGapCells`, maximal 4-connected component property, covered boundary, and non-adjacency of
  distinct gaps.
- `Papers.arxiv_2306_03685.torus_closure`: torus closure under `rightPerm`, `topPerm`, and
  `bottomPerm`.
- `Papers.arxiv_2306_03685.isClockwise_or_isAnticlockwise`: global orientation dichotomy.
- `Papers.arxiv_2306_03685.lemma_warpweft`: thread preservation, gap-width invariance on warp
  threads, gap-height and `topGapHeight` invariance on weft threads, rectangularity and
  connected-component maximality of `gapRegion`, and partition of free cells by `topGapCells`.

## Source correspondence

- `main.tex` (`sec:structure`, lines 250–316): Orientation
  dichotomy, torus closure, and Lemma `lem:warpweft`.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Neighbor Propagation and Torus Closure -/

private theorem clockwise_neighbors {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    (hc : IsClockwiseRect n s k π i) :
    IsClockwiseRect n s k π (rightPerm n s i) ∧
    IsClockwiseRect n s k π (topPerm n s k π i) ∧
    topPerm n s k π (i + (s : ZMod n)) = topPerm n s k π i + (s : ZMod n) ∧
    gapWidth n s k π (i + (s : ZMod n)) = gapWidth n s k π i ∧
    gapHeight n s k π (topPerm n s k π i) = gapHeight n s k π i := by
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcast : ∀ a b : ℕ, (a : ZMod n) - (b : ZMod n) = (((a : ℤ) - b : ℤ) : ZMod n) :=
    fun a b ↦ by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  obtain ⟨hu1, hus, htop_i⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hc
  obtain ⟨hv1, hvk, hright_i⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π i hc
  set u := gapWidth n s k π i; set v := gapHeight n s k π i
  have hpi_u : π (i + (u : ZMod n)) = π i + (k : ZMod n) := by rw [← htop_i, pi_topPerm]
  have hpi_is : π (i + (s : ZMod n)) = π i - (v : ZMod n) := eq_sub_of_add_eq hright_i
  have hc_is : IsClockwiseRect n s k π (i + (s : ZMod n)) := by
    rcases isClockwiseRect_or_isAnticlockwiseRect hn hr1 hrs hrk hπ (i + (s : ZMod n)) with h | ha
    · exact h
    · exfalso; obtain ⟨⟨u', hu'1, hu's, hpi_u'⟩, _⟩ := ha
      exact clash_absurd_y hkn hπ (a := i + (s : ZMod n) - (u' : ZMod n)) (b := i + (u : ZMod n))
        ((s : ℤ) - u' - u) (-(v : ℤ))
        (by rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast]; ring)
        (by rw [hpi_u', hpi_is, hpi_u, Int.cast_neg, Int.cast_natCast]; ring)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hu'1, hu's, htop_is⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π (i + (s : ZMod n)) hc_is
  set u' := gapWidth n s k π (i + (s : ZMod n))
  have hpi_isu' : π (i + (s : ZMod n) + (u' : ZMod n)) = π i + (k : ZMod n) - (v : ZMod n) := by
    rw [← htop_is, pi_topPerm, hpi_is]; ring
  have hu_eq : u' = u ∧
      π (i + (u : ZMod n) + (s : ZMod n)) + (v : ZMod n) = π (i + (u : ZMod n)) := by
    have hadd : i + (u' : ZMod n) + (s : ZMod n) = i + (s : ZMod n) + (u' : ZMod n) := by ring
    rcases right_dichotomy hn hr1 hrs hrk hπ (i + (u' : ZMod n)) with
      ⟨v', hv'1, hv'k, hrv'⟩ | ⟨v', hv'1, hv'k, hrv'⟩
    · rw [hadd, hpi_isu'] at hrv'
      have huu' : u' = u := by
        by_contra hne_u
        exact clash_absurd_x hsn hπ (a := i + (u' : ZMod n)) (b := i + (u : ZMod n))
          ((u' : ℤ) - u) ((v' : ℤ) - v) (by rw [← hcast]; ring)
          (by rw [hrv'.symm, hpi_u, ← hcast]; ring) (by omega) (by omega) (by omega) (by omega)
          (by omega)
      refine ⟨huu', ?_⟩
      calc π (i + (u : ZMod n) + (s : ZMod n)) + (v : ZMod n)
          = π (i + (s : ZMod n) + (u' : ZMod n)) + (v : ZMod n) := by rw [← huu', add_right_comm]
        _ = π (i + (u : ZMod n)) := by rw [hpi_isu', hpi_u]; ring
    · exfalso; rw [hadd, hpi_isu'] at hrv'
      have hpi_iu' : π (i + (u' : ZMod n)) = π i + (k : ZMod n) - (v : ZMod n) - (v' : ZMod n) :=
        eq_sub_of_add_eq hrv'.symm
      exact clash_absurd_x hsn hπ (a := i + (u' : ZMod n)) (b := i + (s : ZMod n))
        ((u' : ℤ) - s) ((k : ℤ) - v') (by rw [← hcast]; ring)
        (by rw [hpi_iu', hpi_is, ← hcast]; ring) (by omega) (by omega) (by omega) (by omega)
        (by omega)
  obtain ⟨hu'u, hright_iu⟩ := hu_eq
  have htop_comm : topPerm n s k π (i + (s : ZMod n)) = topPerm n s k π i + (s : ZMod n) := by
    rw [htop_is, hu'u, htop_i]; ring
  have hc_top : IsClockwiseRect n s k π (topPerm n s k π i) := by
    rcases isClockwiseRect_or_isAnticlockwiseRect hn hr1 hrs hrk hπ (topPerm n s k π i) with
      h | ha
    · exact h
    · exfalso; obtain ⟨_, ⟨v', hv'1, hv'k, hrv'⟩⟩ := ha; rw [htop_i] at hrv'
      have hv0 : ((v + v' : ℕ) : ZMod n) = 0 := by
        calc ((v + v' : ℕ) : ZMod n)
            = (π (i + ↑u + ↑s) + ↑v) - π (i + ↑u) := by rw [Nat.cast_add, hrv']; ring
          _ = 0 := by rw [hright_iu, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at hv0
      exact absurd (Nat.le_of_dvd (by omega) hv0) (by omega)
  have hgh_top : gapHeight n s k π (topPerm n s k π i) = v := by
    rw [gapHeight_eq, htop_i, ← hright_iu, add_sub_cancel_left,
      leeWeight_natCast_eq (by omega) (by omega)]
  exact ⟨hc_is, hc_top, htop_comm, hu'u, hgh_top⟩

private theorem inv_closed_of_closed {V : Type*} [Finite V] (f : Equiv.Perm V)
    (P : V → Prop) (hf : ∀ x, P x → P (f x)) (x : V) (hx : P x) : P (f.symm x) := by
  have := Fintype.ofFinite V
  have hord : 0 < orderOf f := orderOf_pos f
  have hpow : ∀ m : ℕ, P ((f ^ m) x) := fun m ↦ by
    induction m with
    | zero => exact hx
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hf _ ih
  have hsymm : f.symm x = (f ^ (orderOf f - 1)) x := by
    apply f.injective; rw [f.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hord, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  rw [hsymm]; exact hpow (orderOf f - 1)

/-! ### Torus Closure Theorem and Gap Cells -/

/-- The north-east gap rectangle associated with `R_i`. -/
@[expose] def neGapCells (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  let u := gapWidth n s k π i
  let v := gapHeight n s k π i
  let x0 := if topPerm n s k π i = i + (u : ZMod n) then i + (s : ZMod n)
    else i + (s : ZMod n) - (u : ZMod n)
  let y0 := if topPerm n s k π i = i + (u : ZMod n) then π i + (k : ZMod n) - (v : ZMod n)
    else π i + (k : ZMod n)
  (Finset.range u).biUnion fun x : ℕ ↦
    (Finset.range v).image fun y : ℕ ↦ (x0 + (x : ZMod n), y0 + (y : ZMod n))

/-- The gap rectangle immediately above `R_i`. -/
@[expose] def topGapCells (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  if topPerm n s k π i = i + (gapWidth n s k π i : ZMod n) then
    neGapCells n s k π (i - (s : ZMod n))
  else
    neGapCells n s k π i

private theorem mem_neGapCells_of_cw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (hc : IsClockwiseRect n s k π i)
    (c : ZMod n × ZMod n) :
    c ∈ neGapCells n s k π i ↔
      ∃ x < gapWidth n s k π i, ∃ y < gapHeight n s k π i,
        c = (i + (s : ZMod n) + (x : ZMod n),
          π i + (k : ZMod n) - (gapHeight n s k π i : ZMod n) + (y : ZMod n)) := by
  have htop := (gapWidth_of_cwRect hn hr1 hrs hrk π i hc).2.2
  rw [neGapCells, ite_eq_left_iff.mpr (fun h ↦ absurd htop h),
    ite_eq_left_iff.mpr (fun h ↦ absurd htop h)]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩,
    by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩⟩

private theorem neGapCells_isFree_of_cw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    (hc : IsClockwiseRect n s k π i) {c : ZMod n × ZMod n} (hmem : c ∈ neGapCells n s k π i) :
    IsFree n s k π c := by
  obtain ⟨_, _, _, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hu1, hus, htop_i⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hc
  obtain ⟨hv1, hvk, hright_i⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π i hc
  set u := gapWidth n s k π i; set v := gapHeight n s k π i
  have hpi_u : π (i + (u : ZMod n)) = π i + (k : ZMod n) := by rw [← htop_i, pi_topPerm]
  have hpi_is : π (i + (s : ZMod n)) = π i - (v : ZMod n) := eq_sub_of_add_eq hright_i
  rcases (mem_neGapCells_of_cw hn hr1 hrs hrk π i hc c).mp hmem with ⟨x, hx, y, hy, rfl⟩
  rw [isFree_iff]; intro j hrect
  rcases mem_rectCells_iff.mp hrect with ⟨x', hx', y', hy', hpair⟩
  obtain ⟨hxeq, hyeq⟩ := Prod.mk.inj hpair
  have hjx : j = i + (s : ZMod n) + (x : ZMod n) - (x' : ZMod n) := eq_sub_of_add_eq hxeq.symm
  have hjy : π j = π i + (k : ZMod n) - (v : ZMod n) + (y : ZMod n) - (y' : ZMod n) :=
    eq_sub_of_add_eq hyeq.symm
  by_cases hy_le : y' ≤ y
  · exact clash_absurd_y hkn hπ (a := i + (u : ZMod n)) (b := j)
      ((x' : ℤ) - s - x + u) ((y' : ℤ) - y + v)
      (by rw [hjx, Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast, Int.cast_natCast]; ring)
      (by rw [hpi_u, hjy, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast]; ring)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact clash_absurd_y hkn hπ (a := i + (s : ZMod n)) (b := j)
      ((x' : ℤ) - x) ((y' : ℤ) - y - k)
      (by rw [hjx, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring)
      (by rw [hpi_is, hjy, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
          Int.cast_natCast]; ring)
      (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem torus_closure_cw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (S : Set (ZMod n))
    (hright : ∀ i ∈ S, rightPerm n s i ∈ S) (htop : ∀ i ∈ S, topPerm n s k π i ∈ S)
    (hc0 : ∃ i₀ ∈ S, IsClockwiseRect n s k π i₀) :
    S = Set.univ ∧ IsClockwise n s k π ∧
      ∀ c : ZMod n × ZMod n, IsFree n s k π c → ∃ i : ZMod n, c ∈ neGapCells n s k π i := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  let S' : Set (ZMod n) := {i ∈ S | IsClockwiseRect n s k π i}
  have hS'_right : ∀ i ∈ S', rightPerm n s i ∈ S' := fun i ⟨hiS, hic⟩ ↦
    ⟨hright i hiS, (clockwise_neighbors hn hr1 hrs hrk hπ i hic).1⟩
  have hS'_top : ∀ i ∈ S', topPerm n s k π i ∈ S' := fun i ⟨hiS, hic⟩ ↦
    ⟨htop i hiS, (clockwise_neighbors hn hr1 hrs hrk hπ i hic).2.1⟩
  have hS'_left : ∀ i ∈ S', leftPerm n s i ∈ S' := fun i hi ↦
    inv_closed_of_closed (rightPerm n s) (· ∈ S') hS'_right i hi
  let Ω : Set (ZMod n × ZMod n) :=
    {c | ∃ i ∈ S', c ∈ rectCells n s k π i ∨ c ∈ neGapCells n s k π i}
  have hstep_x : ∀ c : ZMod n × ZMod n, c ∈ Ω → (c.1 + 1, c.2) ∈ Ω := by
    rintro ⟨cx, cy⟩ ⟨i, hiS', hrect | hgap⟩
    · rcases mem_rectCells_iff.mp hrect with ⟨x, hx, y, hy, hpair⟩
      obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
      by_cases hx1 : x + 1 < s
      · exact ⟨i, hiS', Or.inl (mem_rectCells_iff.mpr ⟨x + 1, hx1, y, hy,
          Prod.ext (by rw [hcx, Nat.cast_add, Nat.cast_one, add_assoc]) hcy⟩)⟩
      · obtain ⟨_, _, hright_i⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π i hiS'.2
        set v := gapHeight n s k π i
        have hcx1 : cx + 1 = i + (s : ZMod n) := by
          rw [hcx, add_assoc, ← Nat.cast_one, ← Nat.cast_add, show x + 1 = s by omega]
        by_cases hy_cut : y < k - v
        · refine ⟨rightPerm n s i, hS'_right i hiS',
            Or.inl (mem_rectCells_iff.mpr ⟨0, by omega, y + v, by omega, ?_⟩)⟩
          exact Prod.ext (by dsimp only; rw [hcx1, rightPerm_apply, Nat.cast_zero, add_zero])
            (by dsimp only; rw [hcy, rightPerm_apply, eq_sub_of_add_eq hright_i,
              Nat.cast_add]; ring)
        · obtain ⟨hu1, _, _⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hiS'.2
          refine ⟨i, hiS', Or.inr ((mem_neGapCells_of_cw hn hr1 hrs hrk π i hiS'.2 _).mpr
            ⟨0, hu1, y - (k - v), by omega, ?_⟩)⟩
          have hkv : ((k - v : ℕ) : ZMod n) = (k : ZMod n) - (v : ZMod n) := Nat.cast_sub (by omega)
          have hsub : ((y - (k - v) : ℕ) : ZMod n) = (y : ZMod n) - ((k - v : ℕ) : ZMod n) :=
            Nat.cast_sub (by omega)
          exact Prod.ext (by dsimp only; rw [hcx1, Nat.cast_zero, add_zero])
            (by dsimp only; rw [hcy, hsub, hkv]; dsimp only [v]; ring)
    · rcases (mem_neGapCells_of_cw hn hr1 hrs hrk π i hiS'.2 (cx, cy)).mp hgap with
        ⟨x, hx, y, hy, hpair⟩
      obtain ⟨_, _, htop_i⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hiS'.2
      set u := gapWidth n s k π i; set v := gapHeight n s k π i
      obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
      by_cases hx1 : x + 1 < u
      · exact ⟨i, hiS', Or.inr ((mem_neGapCells_of_cw hn hr1 hrs hrk π i hiS'.2 _).mpr
          ⟨x + 1, hx1, y, hy, Prod.ext (by rw [hcx, Nat.cast_add, Nat.cast_one, add_assoc]) hcy⟩)⟩
      · have hnb := clockwise_neighbors hn hr1 hrs hrk hπ i hiS'.2
        obtain ⟨_, _, hright_top⟩ :=
          gapHeight_of_cwRect hn hr1 hrs hrk π (topPerm n s k π i) hnb.2.1
        rw [hnb.2.2.2.2] at hright_top
        let j := rightPerm n s (topPerm n s k π i)
        refine ⟨j, hS'_right (topPerm n s k π i) (hS'_top i hiS'),
          Or.inl (mem_rectCells_iff.mpr ⟨0, by omega, y, by omega, ?_⟩)⟩
        have hjx : j = i + (s : ZMod n) + (u : ZMod n) := by
          simp only [j, rightPerm_apply, htop_i]; ring
        have hu_eq : (x : ZMod n) + 1 = (u : ZMod n) := by
          rw [← Nat.cast_one, ← Nat.cast_add, show x + 1 = u by omega]
        have hjy : π j = π i + (k : ZMod n) - (v : ZMod n) := by
          simp only [j, rightPerm_apply]; rw [eq_sub_of_add_eq hright_top, pi_topPerm]
        exact Prod.ext (by dsimp only; rw [hcx, hjx, Nat.cast_zero, add_zero, add_assoc, hu_eq])
          (by dsimp only; rw [hcy, hjy])
  have hstep_y : ∀ c : ZMod n × ZMod n, c ∈ Ω → (c.1, c.2 + 1) ∈ Ω := by
    rintro ⟨cx, cy⟩ ⟨i, hiS', hrect | hgap⟩
    · rcases mem_rectCells_iff.mp hrect with ⟨x, hx, y, hy, hpair⟩
      obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
      by_cases hy1 : y + 1 < k
      · exact ⟨i, hiS', Or.inl (mem_rectCells_iff.mpr ⟨x, hx, y + 1, hy1,
          Prod.ext hcx (by rw [hcy, Nat.cast_add, Nat.cast_one, add_assoc])⟩)⟩
      · obtain ⟨_, _, htop_i⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hiS'.2
        set u := gapWidth n s k π i
        have hcy1 : cy + 1 = π i + (k : ZMod n) := by
          rw [hcy, add_assoc, ← Nat.cast_one, ← Nat.cast_add, show y + 1 = k by omega]
        by_cases hx_cut : x < u
        · let il := leftPerm n s i
          have hilS' : il ∈ S' := hS'_left i hiS'
          have hnb_l := clockwise_neighbors hn hr1 hrs hrk hπ il hilS'.2
          have hils : il + (s : ZMod n) = i := by simp [il]
          have hgw_eq : gapWidth n s k π il = u := by
            have h := hnb_l.2.2.2.1; rw [hils] at h; exact h.symm
          obtain ⟨hvl1, _, hright_il⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π il hilS'.2
          rw [hils] at hright_il
          refine ⟨il, hilS', Or.inr ((mem_neGapCells_of_cw hn hr1 hrs hrk π il hilS'.2 _).mpr
            ⟨x, hgw_eq.symm ▸ hx_cut, 0, hvl1, ?_⟩)⟩
          exact Prod.ext (by dsimp only; rw [hcx, hils])
            (by dsimp only; rw [hcy1, Nat.cast_zero, add_zero, ← hright_il]; ring)
        · refine ⟨topPerm n s k π i, hS'_top i hiS',
            Or.inl (mem_rectCells_iff.mpr ⟨x - u, by omega, 0, by omega, ?_⟩)⟩
          exact Prod.ext (by dsimp only; rw [hcx, htop_i, Nat.cast_sub (by omega)]; ring)
            (by dsimp only; rw [hcy1, pi_topPerm, Nat.cast_zero, add_zero])
    · rcases (mem_neGapCells_of_cw hn hr1 hrs hrk π i hiS'.2 (cx, cy)).mp hgap with
        ⟨x, hx, y, hy, hpair⟩
      obtain ⟨_, _, htop_i⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i hiS'.2
      set u := gapWidth n s k π i; set v := gapHeight n s k π i
      obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
      by_cases hy1 : y + 1 < v
      · exact ⟨i, hiS', Or.inr ((mem_neGapCells_of_cw hn hr1 hrs hrk π i hiS'.2 _).mpr
          ⟨x, hx, y + 1, hy1, Prod.ext hcx (by rw [hcy, Nat.cast_add, Nat.cast_one, add_assoc])⟩)⟩
      · refine ⟨topPerm n s k π i, hS'_top i hiS',
          Or.inl (mem_rectCells_iff.mpr ⟨s - u + x, by omega, 0, by omega, ?_⟩)⟩
        have h1 : (y : ZMod n) + 1 = (v : ZMod n) := by
          rw [← Nat.cast_one, ← Nat.cast_add, show y + 1 = v by omega]
        exact Prod.ext (by dsimp only; rw [hcx, htop_i, Nat.cast_add,
          Nat.cast_sub (by omega)]; ring)
          (by dsimp only; rw [hcy, pi_topPerm, Nat.cast_zero, add_zero]; calc
            π i + (k : ZMod n) - (v : ZMod n) + (y : ZMod n) + 1
                = π i + (k : ZMod n) - (v : ZMod n) + ((y : ZMod n) + 1) := by ring
              _ = π i + (k : ZMod n) := by rw [h1, sub_add_cancel])
  obtain ⟨i₀, hi₀S, hi₀c⟩ := hc0
  have h0_mem : (i₀, π i₀) ∈ Ω :=
    ⟨i₀, ⟨hi₀S, hi₀c⟩, Or.inl (mem_rectCells_iff.mpr ⟨0, by omega, 0, by omega, by simp⟩)⟩
  have hΩ_univ : ∀ c : ZMod n × ZMod n, c ∈ Ω := fun ⟨cx, cy⟩ ↦ by
    have hx_walk : ∀ m : ℕ, (i₀ + (m : ZMod n), π i₀) ∈ Ω := fun m ↦ by
      induction m with
      | zero => rw [Nat.cast_zero, add_zero]; exact h0_mem
      | succ m ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact hstep_x _ ih
    have hy_walk : ∀ m : ℕ, (cx, π i₀ + (m : ZMod n)) ∈ Ω := fun m ↦ by
      induction m with
      | zero =>
        have h := hx_walk (cx - i₀).val
        rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
        rw [Nat.cast_zero, add_zero]; exact h
      | succ m ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact hstep_y _ ih
    have h := hy_walk (cy - π i₀).val
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at h; exact h
  have hS'_univ : ∀ j : ZMod n, j ∈ S' := fun j ↦ by
    obtain ⟨i, hiS', hrect | hgap⟩ := hΩ_univ (j, π j)
    · by_cases hij : i = j
      · rwa [← hij]
      · exact absurd (mem_rectCells_iff.mpr ⟨0, by omega, 0, by omega, by simp⟩)
          (Finset.disjoint_left.mp ((isClashFree_iff_pairwiseDisjoint_rectCells π).mp hπ hij) hrect)
    · exact absurd (mem_rectCells_iff.mpr ⟨0, by omega, 0, by omega, by simp⟩)
        ((isFree_iff n s k π _).mp (neGapCells_isFree_of_cw hn hr1 hrs hrk hπ i hiS'.2 hgap) j)
  refine ⟨Set.eq_univ_iff_forall.mpr fun j ↦ (hS'_univ j).1, fun j ↦ (hS'_univ j).2, fun c hf ↦ ?_⟩
  obtain ⟨i, _, hrect | hgap⟩ := hΩ_univ c
  · exact absurd hrect ((isFree_iff n s k π c).mp hf i)
  · exact ⟨i, hgap⟩

private theorem torus_closure_acw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (S : Set (ZMod n))
    (hright : ∀ i ∈ S, rightPerm n s i ∈ S)
    (htop : ∀ i ∈ S, topPerm n s k π i ∈ S) (hbot : ∀ i ∈ S, bottomPerm n s k π i ∈ S)
    (ha0 : ∃ i₀ ∈ S, IsAnticlockwiseRect n s k π i₀) :
    S = Set.univ ∧ IsAnticlockwise n s k π := by
  obtain ⟨_, _, _, hsn, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨i₀, hi₀S, ⟨u, hu1, hus, hpi_u⟩, ⟨v, hv1, hvk, hright_i⟩⟩ := ha0
  let j₀ : ZMod n := i₀ - (u : ZMod n)
  have hj₀S : j₀ ∈ S := by
    have htop_i : topPerm n s k π i₀ = j₀ := π.injective (by rw [pi_topPerm, ← hpi_u])
    exact htop_i ▸ htop i₀ hi₀S
  have hj₀_cw : IsClockwiseRect n s k (negPerm π) j₀ := by
    refine ⟨⟨u, hu1, hus, by simp [j₀, hpi_u, neg_add_rev, add_comm]⟩, ?_⟩
    rcases right_dichotomy hn hr1 hrs hrk hπ.negPerm j₀ with
      ⟨v', hv'1, hv'k, hrv'⟩ | ⟨v', hv'1, hv'k, hrv'⟩
    · exact ⟨v', hv'1, hv'k, hrv'⟩
    · exfalso; simp only [negPerm_apply] at hrv'
      have hpi_js : π (j₀ + (s : ZMod n)) = π j₀ - (v' : ZMod n) := by
        rw [← neg_inj, hrv']; ring
      exact clash_absurd_x hsn hπ (a := j₀ + (s : ZMod n)) (b := i₀ + (s : ZMod n))
        (-(u : ℤ)) ((k : ℤ) - v' - v)
        (by rw [Int.cast_neg, Int.cast_natCast]; dsimp only [j₀]; ring)
        (by rw [hpi_js, hpi_u, hright_i, Int.cast_sub, Int.cast_sub, Int.cast_natCast,
          Int.cast_natCast, Int.cast_natCast]; ring)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hSuniv, hcw_neg, _⟩ := torus_closure_cw hn hr1 hrs hrk hπ.negPerm S hright
    (fun i hi ↦ by rw [topPerm_negPerm]; exact hbot i hi) ⟨j₀, hj₀S, hj₀_cw⟩
  exact ⟨hSuniv, (isClockwise_negPerm_iff n s k π).mp hcw_neg⟩

/-- Torus closure: any nonempty subset of `ZMod n` closed under `rightPerm`, `topPerm`, and
`bottomPerm` is all of `ZMod n`. -/
theorem torus_closure {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π)
    (S : Set (ZMod n)) (hneS : S.Nonempty)
    (hright : ∀ i ∈ S, rightPerm n s i ∈ S)
    (htop : ∀ i ∈ S, topPerm n s k π i ∈ S) (hbot : ∀ i ∈ S, bottomPerm n s k π i ∈ S) :
    S = Set.univ := by
  obtain ⟨i₀, hi₀S⟩ := hneS
  rcases isClockwiseRect_or_isAnticlockwiseRect hn hr1 hrs hrk hπ i₀ with hc | ha
  · exact (torus_closure_cw hn hr1 hrs hrk hπ S hright htop ⟨i₀, hi₀S, hc⟩).1
  · exact (torus_closure_acw hn hr1 hrs hrk hπ S hright htop hbot ⟨i₀, hi₀S, ha⟩).1

/-- Global orientation dichotomy: every `(s, k)`-clash-free permutation under the standing
hypotheses is either clockwise or anticlockwise. -/
theorem isClockwise_or_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    IsClockwise n s k π ∨ IsAnticlockwise n s k π := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rcases isClockwiseRect_or_isAnticlockwiseRect hn hr1 hrs hrk hπ 0 with hc | ha
  · exact Or.inl (torus_closure_cw hn hr1 hrs hrk hπ Set.univ (fun _ _ ↦ trivial)
      (fun _ _ ↦ trivial) ⟨0, trivial, hc⟩).2.1
  · exact Or.inr (torus_closure_acw hn hr1 hrs hrk hπ Set.univ (fun _ _ ↦ trivial)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) ⟨0, trivial, ha⟩).2

/-! ### Gap Properties, Thread Invariance, and Partition (`lem:warpweft`) -/

theorem one_le_gapWidth {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    1 ≤ gapWidth n s k π i := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with h | h
  · exact (gapWidth_of_cwRect hn hr1 hrs hrk π i (h i)).1
  · exact (gapWidth_of_acwRect hn hr1 hrs hrk π i (h i)).1

theorem gapWidth_lt {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapWidth n s k π i < s := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with h | h
  · exact (gapWidth_of_cwRect hn hr1 hrs hrk π i (h i)).2.1
  · exact (gapWidth_of_acwRect hn hr1 hrs hrk π i (h i)).2.1

theorem one_le_gapHeight {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    1 ≤ gapHeight n s k π i := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with h | h
  · exact (gapHeight_of_cwRect hn hr1 hrs hrk π i (h i)).1
  · exact (gapHeight_of_acwRect hn hr1 hrs hrk π i (h i)).1

theorem gapHeight_lt {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapHeight n s k π i < k := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with h | h
  · exact (gapHeight_of_cwRect hn hr1 hrs hrk π i (h i)).2.1
  · exact (gapHeight_of_acwRect hn hr1 hrs hrk π i (h i)).2.1

theorem topPerm_eq_add_gapWidth_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (i : ZMod n) :
    topPerm n s k π i = i + (gapWidth n s k π i : ZMod n) :=
  (gapWidth_of_cwRect hn hr1 hrs hrk π i (hcw i)).2.2

theorem pi_add_s_eq_sub_gapHeight_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (i : ZMod n) :
    π (i + (s : ZMod n)) = π i - (gapHeight n s k π i : ZMod n) :=
  eq_sub_of_add_eq (gapHeight_of_cwRect hn hr1 hrs hrk π i (hcw i)).2.2

theorem topPerm_eq_sub_gapWidth_of_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hacw : IsAnticlockwise n s k π) (i : ZMod n) :
    topPerm n s k π i = i - (gapWidth n s k π i : ZMod n) :=
  (gapWidth_of_acwRect hn hr1 hrs hrk π i (hacw i)).2.2

theorem pi_add_s_eq_add_gapHeight_of_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hacw : IsAnticlockwise n s k π) (i : ZMod n) :
    π (i + (s : ZMod n)) = π i + (gapHeight n s k π i : ZMod n) :=
  (gapHeight_of_acwRect hn hr1 hrs hrk π i (hacw i)).2.2

theorem topPerm_pow_eq_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (m : ℕ) (i : ZMod n) :
    (topPerm n s k π ^ m) i =
      i + ((∑ t ∈ Finset.range m, gapWidth n s k π ((topPerm n s k π ^ t) i) : ℕ) : ZMod n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep :=
      topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw ((topPerm n s k π ^ m) i)
    rw [pow_succ', Equiv.Perm.mul_apply, hstep, Finset.sum_range_succ, Nat.cast_add, ← add_assoc,
      ← ih]

theorem pi_topPerm_pow (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (m : ℕ) (i : ZMod n) :
    π ((topPerm n s k π ^ m) i) = π i + ((m * k : ℕ) : ZMod n) :=
  perm_pow_conj (topPerm n s k π) π (pi_topPerm n s k π) m i

theorem pi_add_mul_s_eq_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (ℓ : ℕ) (i : ZMod n) :
    π (i + ((ℓ * s : ℕ) : ZMod n)) =
      π i - ((∑ t ∈ Finset.range ℓ,
        gapHeight n s k π (i + ((t * s : ℕ) : ZMod n)) : ℕ) : ZMod n) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hadd : i + (((ℓ + 1) * s : ℕ) : ZMod n) = i + ((ℓ * s : ℕ) : ZMod n) + (s : ZMod n) := by
      rw [Nat.succ_mul, Nat.cast_add, add_assoc]
    rw [hadd, pi_add_s_eq_sub_gapHeight_of_isClockwise hn hr1 hrs hrk hcw, ih,
      Finset.sum_range_succ, Nat.cast_add]
    ring

private theorem gapHeight_negPerm (n s k : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    gapHeight n s k (negPerm π) i = gapHeight n s k π i := by
  simp only [gapHeight_eq, negPerm_apply, neg_sub_neg]
  rw [← neg_sub (π i) (π (i + (s : ZMod n))), ZMod.leeWeight_neg]

theorem topPerm_rightPerm_comm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    topPerm n s k π (rightPerm n s i) = rightPerm n s (topPerm n s k π i) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rw [rightPerm_apply, rightPerm_apply]
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact (clockwise_neighbors hn hr1 hrs hrk hπ i (hcw i)).2.2.1
  · have hcw_neg : IsClockwise n s k (negPerm π) := (isClockwise_negPerm_iff n s k π).mpr hacw
    have hbot : ∀ j : ZMod n,
        bottomPerm n s k π (j + (s : ZMod n)) = bottomPerm n s k π j + (s : ZMod n) := fun j ↦ by
      have h := (clockwise_neighbors hn hr1 hrs hrk (IsClashFree.negPerm hπ) j (hcw_neg j)).2.2.1
      rwa [topPerm_negPerm] at h
    have h1 := congrArg (topPerm n s k π) (hbot (topPerm n s k π i))
    rw [bottomPerm_topPerm, topPerm_bottomPerm] at h1
    exact h1.symm

theorem bottomPerm_rightPerm_comm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    bottomPerm n s k π (rightPerm n s i) = rightPerm n s (bottomPerm n s k π i) := by
  apply (topPerm n s k π).injective
  rw [topPerm_bottomPerm, topPerm_rightPerm_comm hn hr1 hrs hrk hπ, topPerm_bottomPerm]

theorem topPerm_leftPerm_comm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    topPerm n s k π (leftPerm n s i) = leftPerm n s (topPerm n s k π i) := by
  apply (rightPerm n s).injective
  rw [rightPerm_leftPerm, ← topPerm_rightPerm_comm hn hr1 hrs hrk hπ, rightPerm_leftPerm]

theorem bottomPerm_leftPerm_comm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    bottomPerm n s k π (leftPerm n s i) = leftPerm n s (bottomPerm n s k π i) := by
  apply (topPerm n s k π).injective
  rw [topPerm_bottomPerm, topPerm_leftPerm_comm hn hr1 hrs hrk hπ, topPerm_bottomPerm]

theorem gapWidth_rightPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapWidth n s k π (rightPerm n s i) = gapWidth n s k π i := by
  rw [gapWidth_def, gapWidth_def, topPerm_rightPerm_comm hn hr1 hrs hrk hπ,
    rightPerm_apply, rightPerm_apply, add_sub_add_right_eq_sub]

theorem gapHeight_topPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapHeight n s k π (topPerm n s k π i) = gapHeight n s k π i := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact (clockwise_neighbors hn hr1 hrs hrk hπ i (hcw i)).2.2.2.2
  · have hcw_neg : IsClockwise n s k (negPerm π) := (isClockwise_negPerm_iff n s k π).mpr hacw
    have hbot : ∀ j : ZMod n, gapHeight n s k π (bottomPerm n s k π j) = gapHeight n s k π j :=
      fun j ↦ by
        have h :=
          (clockwise_neighbors hn hr1 hrs hrk (IsClashFree.negPerm hπ) j (hcw_neg j)).2.2.2.2
        rwa [topPerm_negPerm, gapHeight_negPerm, gapHeight_negPerm] at h
    exact (hbot (topPerm n s k π i)).symm.trans (by rw [bottomPerm_topPerm])

theorem gapWidth_eq_of_warpProj_eq {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {i j : ZMod n}
    (hij : warpProj n s i = warpProj n s j) :
    gapWidth n s k π i = gapWidth n s k π j := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  obtain ⟨m, rfl⟩ := (zmod_castHom_eq_iff_exists_mul (by omega) i j).mp hij
  clear hij
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : i + (((m + 1) * s : ℕ) : ZMod n) = rightPerm n s (i + ((m * s : ℕ) : ZMod n)) := by
      rw [Nat.succ_mul, Nat.cast_add, rightPerm_apply, add_assoc]
    rw [hadd, gapWidth_rightPerm hn hr1 hrs hrk hπ, ih]

theorem gapHeight_eq_of_weftProj_eq {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {i j : ZMod n}
    (hij : weftProj n k (π i) = weftProj n k (π j)) :
    gapHeight n s k π i = gapHeight n s k π j := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := (reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ) i j).mp
    ((weftGraph_reachable_iff hn hr1 hrs hrk hπ i j).mpr hij)
  clear hij
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, gapHeight_topPerm hn hr1 hrs hrk hπ, ih]

private theorem topPerm_ne_add_gapWidth_of_acwRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (ha : IsAnticlockwiseRect n s k π i) :
    topPerm n s k π i ≠ i + (gapWidth n s k π i : ZMod n) := by
  obtain ⟨_, _, _, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  obtain ⟨hu1, hus, htop⟩ := gapWidth_of_acwRect hn hr1 hrs hrk π i ha
  intro heq
  set u := gapWidth n s k π i
  have hu0 : ((u + u : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ← add_left_cancel_iff (a := i - ↑u), add_zero, ← add_assoc,
      sub_add_cancel, ← htop, heq]
  rw [ZMod.natCast_eq_zero_iff] at hu0
  exact absurd (Nat.le_of_dvd (by omega) hu0) (by omega)

private theorem mem_neGapCells_of_acw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (ha : IsAnticlockwiseRect n s k π i)
    (c : ZMod n × ZMod n) :
    c ∈ neGapCells n s k π i ↔
      ∃ x < gapWidth n s k π i, ∃ y < gapHeight n s k π i,
        c = (i + (s : ZMod n) - (gapWidth n s k π i : ZMod n) + (x : ZMod n),
          π i + (k : ZMod n) + (y : ZMod n)) := by
  have hne := topPerm_ne_add_gapWidth_of_acwRect hn hr1 hrs hrk π i ha
  rw [neGapCells, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  exact ⟨by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩,
    by rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩⟩

private theorem reflectCell_mem_neGapCells_negPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hacw : IsAnticlockwise n s k π)
    (j : ZMod n) (cx cy : ZMod n) :
    (cx, -cy + (k : ZMod n) - 1) ∈ neGapCells n s k (negPerm π) j ↔
      (cx, cy) ∈ neGapCells n s k π (bottomPerm n s k π j) := by
  obtain ⟨_, _, _, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcw_neg : IsClockwise n s k (negPerm π) := (isClockwise_negPerm_iff n s k π).mpr hacw
  set i := bottomPerm n s k π j
  have htop_i : topPerm n s k π i = j := topPerm_bottomPerm n s k π j
  obtain ⟨hu1, hus, htop_eq⟩ := gapWidth_of_acwRect hn hr1 hrs hrk π i (hacw i)
  obtain ⟨hv1, hvk, _⟩ := gapHeight_of_acwRect hn hr1 hrs hrk π i (hacw i)
  have hgw_eq : gapWidth n s k (negPerm π) j = gapWidth n s k π i := by
    rw [gapWidth_def, gapWidth_def, topPerm_negPerm, ← htop_i, bottomPerm_topPerm, htop_eq,
      sub_sub_cancel_left, ZMod.leeWeight_neg, sub_sub_cancel]
  have hgh_eq : gapHeight n s k (negPerm π) j = gapHeight n s k π i := by
    rw [gapHeight_negPerm, ← htop_i, gapHeight_topPerm hn hr1 hrs hrk hπ]
  rw [mem_neGapCells_of_cw hn hr1 hrs hrk (negPerm π) j (hcw_neg j),
    mem_neGapCells_of_acw hn hr1 hrs hrk π i (hacw i), hgw_eq, hgh_eq]
  have hij_x : j + (s : ZMod n) = i + (s : ZMod n) - (gapWidth n s k π i : ZMod n) := by
    rw [← htop_i, htop_eq]; ring
  have hij_y : π j = π i + (k : ZMod n) := by rw [← htop_i, pi_topPerm]
  constructor
  · rintro ⟨x, hx, y, hy, hpair⟩
    obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
    refine ⟨x, hx, gapHeight n s k π i - 1 - y, by omega, Prod.ext (by rw [hcx, hij_x]) ?_⟩
    simp only [negPerm_apply] at hcy
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    calc cy = -(-cy + (k : ZMod n) - 1) + (k : ZMod n) - 1 := by ring
      _ = -(-π j + (k : ZMod n) - (gapHeight n s k π i : ZMod n) + (y : ZMod n)) +
          (k : ZMod n) - 1 := by rw [hcy]
      _ = π i + (k : ZMod n) + ((gapHeight n s k π i : ZMod n) - 1 - (y : ZMod n)) := by
          rw [hij_y]; ring
  · rintro ⟨x, hx, y, hy, hpair⟩
    obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
    refine ⟨x, hx, gapHeight n s k π i - 1 - y, by omega, Prod.ext (by rw [hcx, hij_x]) ?_⟩
    simp only [negPerm_apply]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    calc -cy + (k : ZMod n) - 1
        = -(π i + (k : ZMod n) + (y : ZMod n)) + (k : ZMod n) - 1 := by rw [hcy]
      _ = -π j + (k : ZMod n) - (gapHeight n s k π i : ZMod n) +
          ((gapHeight n s k π i : ZMod n) - 1 - (y : ZMod n)) := by rw [hij_y]; ring

theorem card_neGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    (neGapCells n s k π i).card = gapWidth n s k π i * gapHeight n s k π i := by
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have hu := gapWidth_lt hn hr1 hrs hrk hπ i; have hv := gapHeight_lt hn hr1 hrs hrk hπ i
  set u := gapWidth n s k π i; set v := gapHeight n s k π i
  have heq : neGapCells n s k π i =
      ((Finset.range u) ×ˢ (Finset.range v)).image fun p : ℕ × ℕ ↦
        ((if topPerm n s k π i = i + (u : ZMod n) then i + (s : ZMod n)
          else i + (s : ZMod n) - (u : ZMod n)) + (p.1 : ZMod n),
         (if topPerm n s k π i = i + (u : ZMod n) then π i + (k : ZMod n) - (v : ZMod n)
          else π i + (k : ZMod n)) + (p.2 : ZMod n)) := by
    ext c; simp only [neGapCells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hx, hy⟩, h⟩,
      fun ⟨x, y, ⟨hx, hy⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro p₁ hp₁ p₂ hp₂ hpair
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp₁ hp₂
  have h1 := congrArg ZMod.val (add_left_cancel (congrArg Prod.fst hpair))
  have h2 := congrArg ZMod.val (add_left_cancel (congrArg Prod.snd hpair))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
  exact Prod.ext h1 h2

theorem neGapCells_isFree {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    {c : ZMod n × ZMod n} (hmem : c ∈ neGapCells n s k π i) :
    IsFree n s k π c := by
  obtain ⟨_, _, _, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact neGapCells_isFree_of_cw hn hr1 hrs hrk hπ i (hcw i) hmem
  · obtain ⟨cx, cy⟩ := c
    have hcw_neg := (isClockwise_negPerm_iff n s k π).mpr hacw
    have hmem' :
        (cx, -cy + (k : ZMod n) - 1) ∈ neGapCells n s k (negPerm π) (topPerm n s k π i) := by
      rw [reflectCell_mem_neGapCells_negPerm hn hr1 hrs hrk hπ hacw, bottomPerm_topPerm]; exact hmem
    exact (isFree_negPerm_iff hkn.le π cx cy).mp
      (neGapCells_isFree_of_cw hn hr1 hrs hrk hπ.negPerm _ (hcw_neg _) hmem')

private theorem pairwiseDisjoint_neGapCells_of_cw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hcw : IsClockwise n s k π) :
    Pairwise fun i j ↦ Disjoint (neGapCells n s k π i) (neGapCells n s k π j) := by
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  intro i j hij; rw [Finset.disjoint_left]; intro c hci hcj
  obtain ⟨hu1, hus, _⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π i (hcw i)
  obtain ⟨hv1, hvk, _⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π i (hcw i)
  obtain ⟨hu2, hus2, _⟩ := gapWidth_of_cwRect hn hr1 hrs hrk π j (hcw j)
  obtain ⟨hv2, hvk2, _⟩ := gapHeight_of_cwRect hn hr1 hrs hrk π j (hcw j)
  rcases (mem_neGapCells_of_cw hn hr1 hrs hrk π i (hcw i) c).mp hci with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rcases (mem_neGapCells_of_cw hn hr1 hrs hrk π j (hcw j) _).mp hcj with
    ⟨x₂, hx₂, y₂, hy₂, hpair⟩
  obtain ⟨hxeq, hyeq⟩ := Prod.mk.inj hpair
  have hx : ZMod.leeWeight (i - j) < s :=
    leeWeight_sub_lt_of_eq (z := (x₂ : ℤ) - x₁) (by omega) (by omega) (by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        calc i + (x₁ : ZMod n) = i + (s : ZMod n) + (x₁ : ZMod n) - (s : ZMod n) := by ring
          _ = j + (s : ZMod n) + (x₂ : ZMod n) - (s : ZMod n) := by rw [hxeq]
          _ = (x₂ : ZMod n) + j := by ring))
  have hy : ZMod.leeWeight (π i - π j) < k :=
    leeWeight_sub_lt_of_eq
      (z := (gapHeight n s k π i : ℤ) - y₁ - (gapHeight n s k π j - y₂)) (by omega) (by omega) (by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        calc π i + ((gapHeight n s k π j : ZMod n) - (y₂ : ZMod n))
            = (π i + (k : ZMod n) - (gapHeight n s k π i : ZMod n) + (y₁ : ZMod n)) -
                (k : ZMod n) + (gapHeight n s k π i : ZMod n) - (y₁ : ZMod n) +
                (gapHeight n s k π j : ZMod n) - (y₂ : ZMod n) := by ring
          _ = (π j + (k : ZMod n) - (gapHeight n s k π j : ZMod n) + (y₂ : ZMod n)) -
                (k : ZMod n) + (gapHeight n s k π i : ZMod n) - (y₁ : ZMod n) +
                (gapHeight n s k π j : ZMod n) - (y₂ : ZMod n) := by rw [hyeq]
          _ = ((gapHeight n s k π i : ZMod n) - (y₁ : ZMod n)) + π j := by ring))
  exact absurd (hπ i j hij hx) (not_le_of_gt hy)

theorem pairwiseDisjoint_neGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    Pairwise fun i j ↦ Disjoint (neGapCells n s k π i) (neGapCells n s k π j) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact pairwiseDisjoint_neGapCells_of_cw hn hr1 hrs hrk hπ hcw
  · intro i j hij; rw [Finset.disjoint_left]; rintro ⟨cx, cy⟩ hci hcj
    have hdisj := pairwiseDisjoint_neGapCells_of_cw hn hr1 hrs hrk hπ.negPerm
      ((isClockwise_negPerm_iff n s k π).mpr hacw) ((topPerm n s k π).injective.ne hij)
    change Disjoint _ _ at hdisj
    rw [Finset.disjoint_left] at hdisj
    refine hdisj (a := (cx, -cy + (k : ZMod n) - 1)) ?_ ?_
    · rw [reflectCell_mem_neGapCells_negPerm hn hr1 hrs hrk hπ hacw, bottomPerm_topPerm]; exact hci
    · rw [reflectCell_mem_neGapCells_negPerm hn hr1 hrs hrk hπ hacw, bottomPerm_topPerm]; exact hcj

theorem isFree_iff_exists_mem_neGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (c : ZMod n × ZMod n) :
    IsFree n s k π c ↔ ∃ i : ZMod n, c ∈ neGapCells n s k π i := by
  obtain ⟨_, _, hn5, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hfree ↦ ?_, fun ⟨i, hmem⟩ ↦ neGapCells_isFree hn hr1 hrs hrk hπ i hmem⟩
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact (torus_closure_cw hn hr1 hrs hrk hπ Set.univ (fun _ _ ↦ trivial)
      (fun _ _ ↦ trivial) ⟨0, trivial, hcw 0⟩).2.2 c hfree
  · obtain ⟨cx, cy⟩ := c
    have hcw_neg := (isClockwise_negPerm_iff n s k π).mpr hacw
    obtain ⟨j, hj⟩ := (torus_closure_cw hn hr1 hrs hrk hπ.negPerm Set.univ
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) ⟨0, trivial, hcw_neg 0⟩).2.2
      _ ((isFree_negPerm_iff hkn.le π cx cy).mpr hfree)
    exact ⟨bottomPerm n s k π j,
      (reflectCell_mem_neGapCells_negPerm hn hr1 hrs hrk hπ hacw j cx cy).mp hj⟩

/-- Total area identity: `∑ i, gapWidth i * gapHeight i = n * r`. -/
theorem sum_gapWidth_mul_gapHeight {n s k r : ℕ} [NeZero n]
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    ∑ i : ZMod n, gapWidth n s k π i * gapHeight n s k π i = n * r := by
  classical
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have hpart : (Finset.univ.filter (IsFree n s k π)) =
      (Finset.univ : Finset (ZMod n)).biUnion (neGapCells n s k π) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact isFree_iff_exists_mem_neGapCells hn hr1 hrs hrk hπ c
  have hcard := card_freeCells hn hsn.le hkn.le hπ
  rw [hpart, Finset.card_biUnion] at hcard
  · exact (Finset.sum_congr rfl fun i _ ↦ card_neGapCells hn hr1 hrs hrk hπ i).symm.trans hcard
  · intro i _ j _ hij; exact pairwiseDisjoint_neGapCells hn hr1 hrs hrk hπ hij

theorem topGapCells_eq_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (i : ZMod n) :
    topGapCells n s k π i = neGapCells n s k π (i - (s : ZMod n)) := by
  simp [topGapCells, topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw i]

theorem topGapCells_eq_of_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hacw : IsAnticlockwise n s k π) (i : ZMod n) :
    topGapCells n s k π i = neGapCells n s k π i := by
  have hne := topPerm_ne_add_gapWidth_of_acwRect hn hr1 hrs hrk π i (hacw i)
  rw [topGapCells, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

theorem topGapCells_isFree {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    {c : ZMod n × ZMod n} (hmem : c ∈ topGapCells n s k π i) :
    IsFree n s k π c := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · rw [topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw] at hmem
    exact neGapCells_isFree hn hr1 hrs hrk hπ _ hmem
  · rw [topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw] at hmem
    exact neGapCells_isFree hn hr1 hrs hrk hπ _ hmem

theorem pairwiseDisjoint_topGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    Pairwise fun i j ↦ Disjoint (topGapCells n s k π i) (topGapCells n s k π j) := by
  intro i j hij
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · rw [topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw,
      topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw]
    exact pairwiseDisjoint_neGapCells hn hr1 hrs hrk hπ (sub_left_injective.ne hij)
  · rw [topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
      topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw]
    exact pairwiseDisjoint_neGapCells hn hr1 hrs hrk hπ hij

theorem isFree_iff_exists_mem_topGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (c : ZMod n × ZMod n) :
    IsFree n s k π c ↔ ∃ i : ZMod n, c ∈ topGapCells n s k π i := by
  rw [isFree_iff_exists_mem_neGapCells hn hr1 hrs hrk hπ]
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · simp_rw [topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + (s : ZMod n), by rw [add_sub_cancel_right]; exact hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i - (s : ZMod n), hi⟩⟩
  · simp_rw [topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw]

/-! ### Intrinsic 4-Connected Free-Cell Graph and Gap Region (`main.tex:248`) -/

/-- Four-neighbor (edge) adjacency on the discrete torus `ZMod n × ZMod n`. -/
@[expose] def torusAdj {n : ℕ} (c₁ c₂ : ZMod n × ZMod n) : Prop :=
  c₁ ≠ c₂ ∧
    (c₂ = (c₁.1 + 1, c₁.2) ∨ c₂ = (c₁.1 - 1, c₁.2) ∨
      c₂ = (c₁.1, c₁.2 + 1) ∨ c₂ = (c₁.1, c₁.2 - 1))

/-- Symmetry of `torusAdj`. -/
theorem torusAdj_symm {n : ℕ} {c₁ c₂ : ZMod n × ZMod n}
    (h : torusAdj c₁ c₂) : torusAdj c₂ c₁ := by
  rcases h with ⟨hne, rfl | rfl | rfl | rfl⟩
  · exact ⟨hne.symm, Or.inr (Or.inl (Prod.ext (by ring) rfl))⟩
  · exact ⟨hne.symm, Or.inl (Prod.ext (by ring) rfl)⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Prod.ext rfl (by ring))))⟩
  · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl (Prod.ext rfl (by ring))))⟩

/-- The edge-connected graph on free cells in `ZMod n × ZMod n`. -/
@[expose] def freeCellGraph (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    SimpleGraph (ZMod n × ZMod n) where
  Adj c₁ c₂ := IsFree n s k π c₁ ∧ IsFree n s k π c₂ ∧ torusAdj c₁ c₂
  symm := ⟨fun _ _ ⟨h1, h2, hadj⟩ ↦ ⟨h2, h1, torusAdj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.1 rfl⟩

/-- The row of `s` cells immediately above the upper edge of `R_i`. -/
@[expose] def cellsAbove (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  (Finset.range s).image fun x : ℕ ↦ (i + (x : ZMod n), π i + (k : ZMod n))

/-- Membership characterization for `cellsAbove`. -/
theorem mem_cellsAbove_iff {n s k : ℕ} {π : Equiv.Perm (ZMod n)} {i : ZMod n}
    {c : ZMod n × ZMod n} :
    c ∈ cellsAbove n s k π i ↔
      ∃ x < s, c = (i + (x : ZMod n), π i + (k : ZMod n)) := by
  simp only [cellsAbove, Finset.mem_image, Finset.mem_range]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩⟩

/-- The intrinsic edge-connected gap region of free cells containing the free cells just
above `R_i` (`main.tex:248`). -/
@[expose] def gapRegion (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    Set (ZMod n × ZMod n) :=
  {c | ∃ c₀ ∈ cellsAbove n s k π i, IsFree n s k π c₀ ∧ (freeCellGraph n s k π).Reachable c₀ c}

/-- Height of the top-adjacent gap rectangle `topGapCells n s k π i`. -/
@[expose] def topGapHeight (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) : ℕ :=
  if topPerm n s k π i = i + (gapWidth n s k π i : ZMod n) then
    gapHeight n s k π (i - (s : ZMod n))
  else
    gapHeight n s k π i

private theorem gapWidth_sub_s {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapWidth n s k π (i - (s : ZMod n)) = gapWidth n s k π i := by
  have h := gapWidth_rightPerm hn hr1 hrs hrk hπ (leftPerm n s i)
  rwa [rightPerm_leftPerm, leftPerm_apply, eq_comm] at h

/-- In the clockwise case, `topGapHeight n s k π i` equals `gapHeight n s k π (i - s)`. -/
theorem topGapHeight_eq_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hcw : IsClockwise n s k π) (i : ZMod n) :
    topGapHeight n s k π i = gapHeight n s k π (i - (s : ZMod n)) := by
  simp [topGapHeight, topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw i]

/-- In the anticlockwise case, `topGapHeight n s k π i` equals `gapHeight n s k π i`. -/
theorem topGapHeight_eq_of_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hacw : IsAnticlockwise n s k π) (i : ZMod n) :
    topGapHeight n s k π i = gapHeight n s k π i := by
  have hne := topPerm_ne_add_gapWidth_of_acwRect hn hr1 hrs hrk π i (hacw i)
  rw [topGapHeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

private theorem weftGraph_reachable_of_comm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (g : Equiv.Perm (ZMod n))
    (hg : ∀ x, topPerm n s k π (g x) = g (topPerm n s k π x)) {i j : ZMod n}
    (hij : (weftGraph n s k π).Reachable i j) :
    (weftGraph n s k π).Reachable (g i) (g j) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := (reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ) i j).mp hij
  have hpow : ∀ t : ℕ, g ((topPerm n s k π ^ t) i) = (topPerm n s k π ^ t) (g i) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hg, ih]
  exact (reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ) _ _).mpr ⟨m, (hpow m).symm⟩

/-- `topGapHeight` is invariant along weft threads. -/
theorem topGapHeight_eq_of_weftProj_eq {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {i j : ZMod n}
    (hij : weftProj n k (π i) = weftProj n k (π j)) :
    topGapHeight n s k π i = topGapHeight n s k π j := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · rw [topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw,
      topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw]
    have hreach := weftGraph_reachable_of_comm hn hr1 hrs hrk hπ (leftPerm n s)
      (topPerm_leftPerm_comm hn hr1 hrs hrk hπ)
      ((weftGraph_reachable_iff hn hr1 hrs hrk hπ i j).mpr hij)
    rw [leftPerm_apply, leftPerm_apply] at hreach
    exact gapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ
      ((weftGraph_reachable_iff hn hr1 hrs hrk hπ _ _).mp hreach)
  · rw [topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
      topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw]
    exact gapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ hij

/-- Each top gap `topGapCells n s k π i` has cardinality `gapWidth * topGapHeight`. -/
theorem card_topGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    (topGapCells n s k π i).card = gapWidth n s k π i * topGapHeight n s k π i := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · rw [topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw,
      topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw,
      card_neGapCells hn hr1 hrs hrk hπ, gapWidth_sub_s hn hr1 hrs hrk hπ]
  · rw [topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
      topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
      card_neGapCells hn hr1 hrs hrk hπ]

/-- Membership characterization of `topGapCells` in the clockwise case. -/
theorem mem_topGapCells_of_isClockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hcw : IsClockwise n s k π)
    (i : ZMod n) (c : ZMod n × ZMod n) :
    c ∈ topGapCells n s k π i ↔
      ∃ x < gapWidth n s k π i, ∃ y < topGapHeight n s k π i,
        c = (i + (x : ZMod n), π i + (k : ZMod n) + (y : ZMod n)) := by
  rw [topGapCells_eq_of_isClockwise hn hr1 hrs hrk hcw,
    topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw,
    mem_neGapCells_of_cw hn hr1 hrs hrk π (i - (s : ZMod n)) (hcw _),
    gapWidth_sub_s hn hr1 hrs hrk hπ]
  have hpi : π (i - (s : ZMod n)) - (gapHeight n s k π (i - (s : ZMod n)) : ZMod n) = π i := by
    have h := pi_add_s_eq_sub_gapHeight_of_isClockwise hn hr1 hrs hrk hcw (i - (s : ZMod n))
    rw [sub_add_cancel] at h
    exact h.symm
  have hxy : ∀ x y : ℕ,
      (i - (s : ZMod n) + (s : ZMod n) + (x : ZMod n),
        π (i - (s : ZMod n)) + (k : ZMod n) -
          (gapHeight n s k π (i - (s : ZMod n)) : ZMod n) + (y : ZMod n)) =
      (i + (x : ZMod n), π i + (k : ZMod n) + (y : ZMod n)) := fun x y ↦ by
    refine Prod.ext (by ring) ?_
    calc π (i - (s : ZMod n)) + (k : ZMod n) -
          (gapHeight n s k π (i - (s : ZMod n)) : ZMod n) + (y : ZMod n)
        = (π (i - (s : ZMod n)) - (gapHeight n s k π (i - (s : ZMod n)) : ZMod n)) +
            (k : ZMod n) + (y : ZMod n) := by ring
      _ = π i + (k : ZMod n) + (y : ZMod n) := by rw [hpi]
  simp_rw [hxy]

/-- Membership characterization of `topGapCells` in the anticlockwise case. -/
theorem mem_topGapCells_of_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hacw : IsAnticlockwise n s k π) (i : ZMod n)
    (c : ZMod n × ZMod n) :
    c ∈ topGapCells n s k π i ↔
      ∃ x < gapWidth n s k π i, ∃ y < topGapHeight n s k π i,
        c = (i + (s : ZMod n) - (gapWidth n s k π i : ZMod n) + (x : ZMod n),
          π i + (k : ZMod n) + (y : ZMod n)) := by
  rw [topGapCells_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
    topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw,
    mem_neGapCells_of_acw hn hr1 hrs hrk π i (hacw i)]

private theorem topGapCells_boundary_covered_cw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hcw : IsClockwise n s k π)
    (i : ZMod n) {c₁ : ZMod n × ZMod n} (hc₁ : c₁ ∈ topGapCells n s k π i)
    {c₂ : ZMod n × ZMod n} (hadj : torusAdj c₁ c₂) (hc₂ : c₂ ∉ topGapCells n s k π i) :
    IsCovered n s k π c₂ := by
  obtain ⟨_, _, _, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  set u := gapWidth n s k π i
  set v := topGapHeight n s k π i
  have hu1 := one_le_gapWidth hn hr1 hrs hrk hπ i
  have hus := gapWidth_lt hn hr1 hrs hrk hπ i
  have hv_eq : v = gapHeight n s k π (i - (s : ZMod n)) :=
    topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw i
  have hv1 : 1 ≤ v := hv_eq ▸ one_le_gapHeight hn hr1 hrs hrk hπ (i - (s : ZMod n))
  have hvk : v < k := hv_eq ▸ gapHeight_lt hn hr1 hrs hrk hπ (i - (s : ZMod n))
  rcases (mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw i c₁).mp hc₁ with
    ⟨x, hx, y, hy, rfl⟩
  rcases hadj with ⟨_, rfl | rfl | rfl | rfl⟩ <;> dsimp only at hc₂
  · by_cases hx1 : x + 1 < u
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw]
      exact ⟨x + 1, hx1, y, hy, Prod.ext (by rw [Nat.cast_add, Nat.cast_one, add_assoc]) rfl⟩
    · have hxu : x + 1 = u := by omega
      refine ⟨topPerm n s k π i, mem_rectCells_iff.mpr ⟨0, by omega, y, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only
        rw [topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw, Nat.cast_zero, add_zero,
          show gapWidth n s k π i = x + 1 from hxu.symm, Nat.cast_add, Nat.cast_one, add_assoc]
      · dsimp only; rw [pi_topPerm]
  · by_cases hx0 : 0 < x
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw]
      exact ⟨x - 1, by omega, y, hy,
        Prod.ext (by rw [Nat.cast_sub (by omega), Nat.cast_one, add_sub_assoc]) rfl⟩
    · have hx_zero : x = 0 := by omega
      subst hx_zero
      have hpi : π (i - (s : ZMod n)) = π i + (v : ZMod n) := by
        have h := pi_add_s_eq_sub_gapHeight_of_isClockwise hn hr1 hrs hrk hcw (i - (s : ZMod n))
        rw [sub_add_cancel, ← hv_eq] at h
        exact eq_add_of_sub_eq h.symm
      refine ⟨i - (s : ZMod n), mem_rectCells_iff.mpr
        ⟨s - 1, by omega, k - v + y, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_zero, Nat.cast_one]; ring
      · dsimp only; rw [hpi, Nat.cast_add, Nat.cast_sub (by omega)]; ring
  · by_cases hy1 : y + 1 < v
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw]
      exact ⟨x, hx, y + 1, hy1, Prod.ext rfl (by rw [Nat.cast_add, Nat.cast_one, add_assoc])⟩
    · have hyv : y + 1 = v := by omega
      have htop_l : topPerm n s k π (i - (s : ZMod n)) = i - (s : ZMod n) + (u : ZMod n) := by
        rw [topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw,
          gapWidth_sub_s hn hr1 hrs hrk hπ]
      have hpi : π (i - (s : ZMod n)) = π i + (v : ZMod n) := by
        have h := pi_add_s_eq_sub_gapHeight_of_isClockwise hn hr1 hrs hrk hcw (i - (s : ZMod n))
        rw [sub_add_cancel, ← hv_eq] at h
        exact eq_add_of_sub_eq h.symm
      refine ⟨topPerm n s k π (i - (s : ZMod n)), mem_rectCells_iff.mpr
        ⟨s - u + x, by omega, 0, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only; rw [htop_l, Nat.cast_add, Nat.cast_sub (by omega)]; ring
      · dsimp only; rw [pi_topPerm, hpi, Nat.cast_zero, add_zero, ← hyv, Nat.cast_add,
          Nat.cast_one]; ring
  · by_cases hy0 : 0 < y
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw]
      exact ⟨x, hx, y - 1, by omega,
        Prod.ext rfl (by rw [Nat.cast_sub (by omega), Nat.cast_one, add_sub_assoc])⟩
    · have hy_zero : y = 0 := by omega
      subst hy_zero
      refine ⟨i, mem_rectCells_iff.mpr ⟨x, by omega, k - 1, by omega, Prod.ext rfl ?_⟩⟩
      dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_zero, Nat.cast_one]; ring

private theorem topGapCells_boundary_covered_acw {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (hacw : IsAnticlockwise n s k π)
    (i : ZMod n) {c₁ : ZMod n × ZMod n} (hc₁ : c₁ ∈ topGapCells n s k π i)
    {c₂ : ZMod n × ZMod n} (hadj : torusAdj c₁ c₂) (hc₂ : c₂ ∉ topGapCells n s k π i) :
    IsCovered n s k π c₂ := by
  obtain ⟨_, _, _, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  set u := gapWidth n s k π i
  set v := topGapHeight n s k π i
  have hu1 := one_le_gapWidth hn hr1 hrs hrk hπ i
  have hus := gapWidth_lt hn hr1 hrs hrk hπ i
  have hv_eq : v = gapHeight n s k π i := topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw i
  have hv1 : 1 ≤ v := hv_eq ▸ one_le_gapHeight hn hr1 hrs hrk hπ i
  have hvk : v < k := hv_eq ▸ gapHeight_lt hn hr1 hrs hrk hπ i
  rcases (mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw i c₁).mp hc₁ with
    ⟨x, hx, y, hy, rfl⟩
  rcases hadj with ⟨_, rfl | rfl | rfl | rfl⟩ <;> dsimp only at hc₂
  · by_cases hx1 : x + 1 < u
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw]
      exact ⟨x + 1, hx1, y, hy, Prod.ext (by rw [Nat.cast_add, Nat.cast_one, add_assoc]) rfl⟩
    · have hxu : x + 1 = u := by omega
      have hpi : π (i + (s : ZMod n)) = π i + (v : ZMod n) := by
        simpa [hv_eq] using pi_add_s_eq_add_gapHeight_of_isAnticlockwise hn hr1 hrs hrk hacw i
      refine ⟨i + (s : ZMod n), mem_rectCells_iff.mpr
        ⟨0, by omega, k - v + y, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only; rw [Nat.cast_zero, add_zero, add_assoc, ← Nat.cast_one, ← Nat.cast_add, hxu]
        ring
      · dsimp only; rw [hpi, Nat.cast_add, Nat.cast_sub (by omega)]; ring
  · by_cases hx0 : 0 < x
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw]
      exact ⟨x - 1, by omega, y, hy,
        Prod.ext (by rw [Nat.cast_sub (by omega), Nat.cast_one, add_sub_assoc]) rfl⟩
    · have hx_zero : x = 0 := by omega
      subst hx_zero
      refine ⟨topPerm n s k π i, mem_rectCells_iff.mpr
        ⟨s - 1, by omega, y, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only
        rw [topPerm_eq_sub_gapWidth_of_isAnticlockwise hn hr1 hrs hrk hacw, Nat.cast_sub (by omega),
          Nat.cast_zero, Nat.cast_one]; ring
      · dsimp only; rw [pi_topPerm]
  · by_cases hy1 : y + 1 < v
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw]
      exact ⟨x, hx, y + 1, hy1, Prod.ext rfl (by rw [Nat.cast_add, Nat.cast_one, add_assoc])⟩
    · have hyv : y + 1 = v := by omega
      have hpi : π (i + (s : ZMod n)) = π i + (v : ZMod n) := by
        simpa [hv_eq] using pi_add_s_eq_add_gapHeight_of_isAnticlockwise hn hr1 hrs hrk hacw i
      have hgw_r : gapWidth n s k π (i + (s : ZMod n)) = u := by
        simpa [rightPerm_apply] using gapWidth_rightPerm hn hr1 hrs hrk hπ i
      have htop_r : topPerm n s k π (i + (s : ZMod n)) = i + (s : ZMod n) - (u : ZMod n) := by
        rw [topPerm_eq_sub_gapWidth_of_isAnticlockwise hn hr1 hrs hrk hacw, hgw_r]
      refine ⟨topPerm n s k π (i + (s : ZMod n)), mem_rectCells_iff.mpr
        ⟨x, by omega, 0, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only; rw [htop_r]
      · dsimp only; rw [pi_topPerm, hpi, Nat.cast_zero, add_zero, ← hyv, Nat.cast_add,
          Nat.cast_one]; ring
  · by_cases hy0 : 0 < y
    · exfalso; apply hc₂; rw [mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw]
      exact ⟨x, hx, y - 1, by omega,
        Prod.ext rfl (by dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_one, add_sub_assoc])⟩
    · have hy_zero : y = 0 := by omega
      subst hy_zero
      refine ⟨i, mem_rectCells_iff.mpr ⟨s - u + x, by omega, k - 1, by omega, Prod.ext ?_ ?_⟩⟩
      · dsimp only; rw [Nat.cast_add, Nat.cast_sub (by omega)]; ring
      · dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_zero, Nat.cast_one]; ring

/-- Every torus neighbor outside `topGapCells n s k π i` of a cell in `topGapCells n s k π i`
is covered by a rectangle `R_j`. -/
theorem topGapCells_boundary_covered {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    (c₁ : ZMod n × ZMod n) (hc₁ : c₁ ∈ topGapCells n s k π i)
    (c₂ : ZMod n × ZMod n) (hadj : torusAdj c₁ c₂) (hc₂ : c₂ ∉ topGapCells n s k π i) :
    IsCovered n s k π c₂ := by
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · exact topGapCells_boundary_covered_cw hn hr1 hrs hrk hπ hcw i hc₁ hadj hc₂
  · exact topGapCells_boundary_covered_acw hn hr1 hrs hrk hπ hacw i hc₁ hadj hc₂

private theorem freeCellGraph_box_reachable {n s k : ℕ} (hn2 : 2 ≤ n)
    {π : Equiv.Perm (ZMod n)} (x₀ y₀ : ZMod n) (u v : ℕ)
    (hfree : ∀ x < u, ∀ y < v, IsFree n s k π (x₀ + (x : ZMod n), y₀ + (y : ZMod n)))
    (hv : 0 < v) :
    ∀ x < u, ∀ y < v,
      (freeCellGraph n s k π).Reachable (x₀, y₀) (x₀ + (x : ZMod n), y₀ + (y : ZMod n)) := by
  have h10 : (1 : ZMod n) ≠ 0 := fun h ↦ by
    rw [← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
  have hx_walk : ∀ x < u,
      (freeCellGraph n s k π).Reachable (x₀, y₀) (x₀ + (x : ZMod n), y₀) := fun x hx ↦ by
    induction x with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ x ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ⟨?_, ?_, ?_, Or.inl ?_⟩)
      · simpa using hfree x (by omega) 0 hv
      · simpa using hfree (x + 1) hx 0 hv
      · intro heq
        have h := congrArg Prod.fst heq
        dsimp only at h
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h
        exact h10 (add_left_cancel (by rw [add_zero]; exact h.symm))
      · exact Prod.ext (by rw [Nat.cast_add, Nat.cast_one, add_assoc]) rfl
  intro x hx y hy
  refine (hx_walk x hx).trans ?_
  induction y with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ y ih =>
    refine (ih (by omega)).trans
      (SimpleGraph.Adj.reachable ⟨hfree x hx y (by omega), hfree x hx (y + 1) hy, ?_,
        Or.inr (Or.inr (Or.inl ?_))⟩)
    · intro heq
      have h := congrArg Prod.snd heq
      dsimp only at h
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at h
      exact h10 (add_left_cancel (by rw [add_zero]; exact h.symm))
    · exact Prod.ext rfl (by rw [Nat.cast_add, Nat.cast_one, add_assoc])

/-- `topGapCells n s k π i` is a maximal connected component of `freeCellGraph n s k π`. -/
theorem topGapCells_connectedComponent {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    (c₁ : ZMod n × ZMod n) (hc₁ : c₁ ∈ topGapCells n s k π i) (c₂ : ZMod n × ZMod n) :
    (freeCellGraph n s k π).Reachable c₁ c₂ ↔ c₂ ∈ topGapCells n s k π i := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  constructor
  · intro hreach
    have hwalk : ∀ {a b : ZMod n × ZMod n},
        (freeCellGraph n s k π).Walk a b →
        a ∈ topGapCells n s k π i → b ∈ topGapCells n s k π i := by
      intro a b w
      induction w with
      | nil => exact fun ha ↦ ha
      | @cons u v _ hadj _ ih =>
        intro hu
        refine ih ?_
        by_contra hv
        exact hadj.2.1 (topGapCells_boundary_covered hn hr1 hrs hrk hπ i u hu v hadj.2.2 hv)
    obtain ⟨w⟩ := hreach
    exact hwalk w hc₁
  · intro hc₂
    have hbox : ∀ (x₀ y₀ : ZMod n) (hv : 0 < topGapHeight n s k π i),
        (∀ c, c ∈ topGapCells n s k π i ↔
          ∃ x < gapWidth n s k π i, ∃ y < topGapHeight n s k π i,
            c = (x₀ + (x : ZMod n), y₀ + (y : ZMod n))) →
        (freeCellGraph n s k π).Reachable c₁ c₂ := fun x₀ y₀ hv hmem ↦ by
      have hfree : ∀ x < gapWidth n s k π i, ∀ y < topGapHeight n s k π i,
          IsFree n s k π (x₀ + (x : ZMod n), y₀ + (y : ZMod n)) := fun x hx y hy ↦
        topGapCells_isFree hn hr1 hrs hrk hπ i ((hmem _).mpr ⟨x, hx, y, hy, rfl⟩)
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := (hmem c₁).mp hc₁
      obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := (hmem c₂).mp hc₂
      exact (freeCellGraph_box_reachable (by omega) x₀ y₀ _ _ hfree hv x₁ hx₁ y₁ hy₁).symm.trans
        (freeCellGraph_box_reachable (by omega) x₀ y₀ _ _ hfree hv x₂ hx₂ y₂ hy₂)
    rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
    · have hv1 : 1 ≤ topGapHeight n s k π i :=
        (topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw i) ▸
          one_le_gapHeight hn hr1 hrs hrk hπ (i - (s : ZMod n))
      exact hbox i (π i + (k : ZMod n)) hv1
        (mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw i)
    · have hv1 : 1 ≤ topGapHeight n s k π i :=
        (topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw i) ▸
          one_le_gapHeight hn hr1 hrs hrk hπ i
      exact hbox (i + (s : ZMod n) - (gapWidth n s k π i : ZMod n)) (π i + (k : ZMod n)) hv1
        (mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw i)

/-- Every free cell immediately above `R_i` lies in `topGapCells n s k π i`. -/
theorem cellsAbove_free_subset_topGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    (c₀ : ZMod n × ZMod n) (hc₀ : c₀ ∈ cellsAbove n s k π i) (hfree : IsFree n s k π c₀) :
    c₀ ∈ topGapCells n s k π i := by
  obtain ⟨_, _, _, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  rcases mem_cellsAbove_iff.mp hc₀ with ⟨x, hx, rfl⟩
  set u := gapWidth n s k π i
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · have hu1 := one_le_gapWidth hn hr1 hrs hrk hπ i
    have hv1 : 1 ≤ topGapHeight n s k π i :=
      (topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw i) ▸
        one_le_gapHeight hn hr1 hrs hrk hπ (i - (s : ZMod n))
    have hxu : x < u := by
      by_contra hle
      have hcov : (i + (x : ZMod n), π i + (k : ZMod n)) ∈
          rectCells n s k π (topPerm n s k π i) := by
        refine mem_rectCells_iff.mpr ⟨x - u, by omega, 0, by omega, Prod.ext ?_ ?_⟩
        · rw [topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw, Nat.cast_sub (by omega)]
          ring
        · rw [pi_topPerm, Nat.cast_zero, add_zero]
      exact (isFree_iff n s k π _).mp hfree (topPerm n s k π i) hcov
    exact (mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw i _).mpr
      ⟨x, hxu, 0, by omega, by simp⟩
  · have hus := gapWidth_lt hn hr1 hrs hrk hπ i
    have hv1 : 1 ≤ topGapHeight n s k π i :=
      (topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw i) ▸
        one_le_gapHeight hn hr1 hrs hrk hπ i
    have hxs : s - u ≤ x := by
      by_contra hlt
      have hcov : (i + (x : ZMod n), π i + (k : ZMod n)) ∈
          rectCells n s k π (topPerm n s k π i) := by
        refine mem_rectCells_iff.mpr ⟨u + x, by omega, 0, by omega, Prod.ext ?_ ?_⟩
        · rw [topPerm_eq_sub_gapWidth_of_isAnticlockwise hn hr1 hrs hrk hacw, Nat.cast_add]
          ring
        · rw [pi_topPerm, Nat.cast_zero, add_zero]
      exact (isFree_iff n s k π _).mp hfree (topPerm n s k π i) hcov
    refine (mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw i _).mpr
      ⟨x - (s - u), by omega, 0, by omega, Prod.ext ?_ (by simp)⟩
    rw [Nat.cast_sub hxs, Nat.cast_sub hus.le]
    ring

/-- There exists a free cell immediately above `R_i` belonging to `topGapCells n s k π i`. -/
theorem exists_free_mem_cellsAbove {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    ∃ c₀ ∈ cellsAbove n s k π i, IsFree n s k π c₀ ∧ c₀ ∈ topGapCells n s k π i := by
  obtain ⟨_, _, _, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have hu1 := one_le_gapWidth hn hr1 hrs hrk hπ i
  have hus := gapWidth_lt hn hr1 hrs hrk hπ i
  rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
  · have hv1 : 1 ≤ topGapHeight n s k π i :=
      (topGapHeight_eq_of_isClockwise hn hr1 hrs hrk hcw i) ▸
        one_le_gapHeight hn hr1 hrs hrk hπ (i - (s : ZMod n))
    have hc₀_top : (i, π i + (k : ZMod n)) ∈ topGapCells n s k π i :=
      (mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw i _).mpr ⟨0, hu1, 0, hv1, by simp⟩
    exact ⟨(i, π i + (k : ZMod n)), mem_cellsAbove_iff.mpr ⟨0, by omega, by simp⟩,
      topGapCells_isFree hn hr1 hrs hrk hπ i hc₀_top, hc₀_top⟩
  · have hv1 : 1 ≤ topGapHeight n s k π i :=
      (topGapHeight_eq_of_isAnticlockwise hn hr1 hrs hrk hacw i) ▸
        one_le_gapHeight hn hr1 hrs hrk hπ i
    let c₀ : ZMod n × ZMod n :=
      (i + ((s - gapWidth n s k π i : ℕ) : ZMod n), π i + (k : ZMod n))
    have hc₀_top : c₀ ∈ topGapCells n s k π i :=
      (mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw i c₀).mpr
        ⟨0, hu1, 0, hv1, Prod.ext (by dsimp [c₀]; rw [Nat.cast_sub hus.le]; ring) (by simp [c₀])⟩
    exact ⟨c₀, mem_cellsAbove_iff.mpr ⟨s - gapWidth n s k π i, by omega, rfl⟩,
      topGapCells_isFree hn hr1 hrs hrk hπ i hc₀_top, hc₀_top⟩

/-- The intrinsic edge-connected gap region `gapRegion n s k π i` equals `topGapCells n s k π i`. -/
theorem gapRegion_eq_topGapCells {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    gapRegion n s k π i = (topGapCells n s k π i : Set (ZMod n × ZMod n)) := by
  ext c
  constructor
  · rintro ⟨c₀, hc₀_above, hc₀_free, hreach⟩
    have hc₀_top := cellsAbove_free_subset_topGapCells hn hr1 hrs hrk hπ i c₀ hc₀_above hc₀_free
    exact (topGapCells_connectedComponent hn hr1 hrs hrk hπ i c₀ hc₀_top c).mp hreach
  · intro hc
    obtain ⟨c₀, hc₀_above, hc₀_free, hc₀_top⟩ := exists_free_mem_cellsAbove hn hr1 hrs hrk hπ i
    exact ⟨c₀, hc₀_above, hc₀_free,
      (topGapCells_connectedComponent hn hr1 hrs hrk hπ i c₀ hc₀_top c).mpr hc⟩

/-- Distinct gaps `topGapCells n s k π i` and `topGapCells n s k π j` (`i ≠ j`) are never
edge-adjacent on the discrete torus. -/
theorem topGapCells_not_torusAdj_of_ne {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {i j : ZMod n} (hij : i ≠ j)
    (c₁ : ZMod n × ZMod n) (hc₁ : c₁ ∈ topGapCells n s k π i)
    (c₂ : ZMod n × ZMod n) (hc₂ : c₂ ∈ topGapCells n s k π j) :
    ¬ torusAdj c₁ c₂ := by
  intro hadj
  by_cases hc₂i : c₂ ∈ topGapCells n s k π i
  · exact Finset.disjoint_left.mp (pairwiseDisjoint_topGapCells hn hr1 hrs hrk hπ hij) hc₂i hc₂
  · exact (topGapCells_isFree hn hr1 hrs hrk hπ j hc₂)
      (topGapCells_boundary_covered hn hr1 hrs hrk hπ i c₁ hc₁ c₂ hadj hc₂i)

private theorem lemma_warpweft_aux {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) :
    (∀ i j : ZMod n, (warpGraph n s k π).Reachable i j →
      (warpGraph n s k π).Reachable (topPerm n s k π i) (topPerm n s k π j) ∧
      (warpGraph n s k π).Reachable (bottomPerm n s k π i) (bottomPerm n s k π j) ∧
      gapWidth n s k π i = gapWidth n s k π j) ∧
    (∀ i j : ZMod n, (weftGraph n s k π).Reachable i j →
      (weftGraph n s k π).Reachable (rightPerm n s i) (rightPerm n s j) ∧
      (weftGraph n s k π).Reachable (leftPerm n s i) (leftPerm n s j) ∧
      gapHeight n s k π i = gapHeight n s k π j ∧
      topGapHeight n s k π i = topGapHeight n s k π j) ∧
    (∀ i : ZMod n, (neGapCells n s k π i).card = gapWidth n s k π i * gapHeight n s k π i) ∧
    (Pairwise fun i j ↦ Disjoint (topGapCells n s k π i) (topGapCells n s k π j)) ∧
    (∀ c : ZMod n × ZMod n, IsFree n s k π c ↔ ∃ i : ZMod n, c ∈ topGapCells n s k π i) ∧
    (∀ i : ZMod n,
      (gapRegion n s k π i).Nonempty ∧
      gapRegion n s k π i = (topGapCells n s k π i : Set (ZMod n × ZMod n)) ∧
      (∃ x₀ y₀ : ZMod n, ∀ c : ZMod n × ZMod n,
        c ∈ gapRegion n s k π i ↔
          ∃ x < gapWidth n s k π i, ∃ y < topGapHeight n s k π i,
            c = (x₀ + (x : ZMod n), y₀ + (y : ZMod n))) ∧
      (topGapCells n s k π i).card = gapWidth n s k π i * topGapHeight n s k π i ∧
      (∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ : ZMod n × ZMod n,
        (freeCellGraph n s k π).Reachable c₁ c₂ ↔ c₂ ∈ topGapCells n s k π i) ∧
      (∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ : ZMod n × ZMod n,
        torusAdj c₁ c₂ → c₂ ∉ topGapCells n s k π i → IsCovered n s k π c₂)) ∧
    (∀ i j : ZMod n, i ≠ j →
      ∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ ∈ topGapCells n s k π j, ¬ torusAdj c₁ c₂) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_,
    card_neGapCells hn hr1 hrs hrk hπ,
    pairwiseDisjoint_topGapCells hn hr1 hrs hrk hπ,
    isFree_iff_exists_mem_topGapCells hn hr1 hrs hrk hπ, fun i ↦ ?_,
    fun i j hij ↦ topGapCells_not_torusAdj_of_ne hn hr1 hrs hrk hπ hij⟩
  · have h1 : ∀ a b : ZMod n, warpProj n s a = warpProj n s b ↔
        ∃ m : ℕ, b = a + ((m * s : ℕ) : ZMod n) :=
      fun a b ↦ zmod_castHom_eq_iff_exists_mul (by omega) a b
    have hreach := (warpGraph_reachable_iff hn hr1 hrs hrk hπ i j).mp hij
    obtain ⟨m, rfl⟩ := (h1 _ _).mp hreach
    have hcomm : ∀ (f : Equiv.Perm (ZMod n)),
        (∀ x, f (rightPerm n s x) = rightPerm n s (f x)) →
        ∀ t : ℕ, f (i + ((t * s : ℕ) : ZMod n)) = f i + ((t * s : ℕ) : ZMod n) := fun f hf t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep : i + (((t + 1) * s : ℕ) : ZMod n) =
            rightPerm n s (i + ((t * s : ℕ) : ZMod n)) := by
          rw [Nat.succ_mul, Nat.cast_add, rightPerm_apply, add_assoc]
        rw [hstep, hf, ih, rightPerm_apply, Nat.succ_mul, Nat.cast_add, add_assoc]
    refine ⟨(warpGraph_reachable_iff hn hr1 hrs hrk hπ _ _).mpr
        ((h1 _ _).mpr ⟨m, hcomm _ (topPerm_rightPerm_comm hn hr1 hrs hrk hπ) m⟩),
      (warpGraph_reachable_iff hn hr1 hrs hrk hπ _ _).mpr
        ((h1 _ _).mpr ⟨m, hcomm _ (bottomPerm_rightPerm_comm hn hr1 hrs hrk hπ) m⟩),
      gapWidth_eq_of_warpProj_eq hn hr1 hrs hrk hπ hreach⟩
  · have hreach := (weftGraph_reachable_iff hn hr1 hrs hrk hπ i j).mp hij
    exact ⟨weftGraph_reachable_of_comm hn hr1 hrs hrk hπ (rightPerm n s)
        (topPerm_rightPerm_comm hn hr1 hrs hrk hπ) hij,
      weftGraph_reachable_of_comm hn hr1 hrs hrk hπ (leftPerm n s)
        (topPerm_leftPerm_comm hn hr1 hrs hrk hπ) hij,
      gapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ hreach,
      topGapHeight_eq_of_weftProj_eq hn hr1 hrs hrk hπ hreach⟩
  · have hreg := gapRegion_eq_topGapCells hn hr1 hrs hrk hπ i
    obtain ⟨c₀, hc₀_above, hc₀_free, _⟩ := exists_free_mem_cellsAbove hn hr1 hrs hrk hπ i
    refine ⟨⟨c₀, c₀, hc₀_above, hc₀_free, SimpleGraph.Reachable.refl c₀⟩, hreg, ?_,
      card_topGapCells hn hr1 hrs hrk hπ i,
      topGapCells_connectedComponent hn hr1 hrs hrk hπ i,
      topGapCells_boundary_covered hn hr1 hrs hrk hπ i⟩
    rw [hreg]
    rcases isClockwise_or_isAnticlockwise hn hr1 hrs hrk hπ with hcw | hacw
    · exact ⟨i, π i + (k : ZMod n),
        mem_topGapCells_of_isClockwise hn hr1 hrs hrk hπ hcw i⟩
    · exact ⟨i + (s : ZMod n) - (gapWidth n s k π i : ZMod n), π i + (k : ZMod n),
        mem_topGapCells_of_isAnticlockwise hn hr1 hrs hrk hacw i⟩

/-- Lemma `lem:warpweft`: `topPerm`/`bottomPerm` preserve warp threads, `rightPerm`/`leftPerm`
preserve weft threads, `gapWidth` is constant on warp threads, `gapHeight` and `topGapHeight` are
constant on weft threads, every intrinsic gap region `gapRegion n s k π i` equals the
4-connected component `topGapCells n s k π i` with covered boundary and dimensions
`gapWidth × topGapHeight`, distinct gaps are non-adjacent, and `topGapCells` partition the free
cells. -/
theorem lemma_warpweft {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n ((n - 1) / k) k π) :
    let s := (n - 1) / k
    (∀ i j : ZMod n, (warpGraph n s k π).Reachable i j →
      (warpGraph n s k π).Reachable (topPerm n s k π i) (topPerm n s k π j) ∧
      (warpGraph n s k π).Reachable (bottomPerm n s k π i) (bottomPerm n s k π j) ∧
      gapWidth n s k π i = gapWidth n s k π j) ∧
    (∀ i j : ZMod n, (weftGraph n s k π).Reachable i j →
      (weftGraph n s k π).Reachable (rightPerm n s i) (rightPerm n s j) ∧
      (weftGraph n s k π).Reachable (leftPerm n s i) (leftPerm n s j) ∧
      gapHeight n s k π i = gapHeight n s k π j ∧
      topGapHeight n s k π i = topGapHeight n s k π j) ∧
    (∀ i : ZMod n, (neGapCells n s k π i).card = gapWidth n s k π i * gapHeight n s k π i) ∧
    (Pairwise fun i j ↦ Disjoint (topGapCells n s k π i) (topGapCells n s k π j)) ∧
    (∀ c : ZMod n × ZMod n, IsFree n s k π c ↔ ∃ i : ZMod n, c ∈ topGapCells n s k π i) ∧
    (∀ i : ZMod n,
      (gapRegion n s k π i).Nonempty ∧
      gapRegion n s k π i = (topGapCells n s k π i : Set (ZMod n × ZMod n)) ∧
      (∃ x₀ y₀ : ZMod n, ∀ c : ZMod n × ZMod n,
        c ∈ gapRegion n s k π i ↔
          ∃ x < gapWidth n s k π i, ∃ y < topGapHeight n s k π i,
            c = (x₀ + (x : ZMod n), y₀ + (y : ZMod n))) ∧
      (topGapCells n s k π i).card = gapWidth n s k π i * topGapHeight n s k π i ∧
      (∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ : ZMod n × ZMod n,
        (freeCellGraph n s k π).Reachable c₁ c₂ ↔ c₂ ∈ topGapCells n s k π i) ∧
      (∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ : ZMod n × ZMod n,
        torusAdj c₁ c₂ → c₂ ∉ topGapCells n s k π i → IsCovered n s k π c₂)) ∧
    (∀ i j : ZMod n, i ≠ j →
      ∀ c₁ ∈ topGapCells n s k π i, ∀ c₂ ∈ topGapCells n s k π j, ¬ torusAdj c₁ c₂) := by
  intro s
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  exact lemma_warpweft_aux hn hr1 hrs hrk hπ

end Papers.arxiv_2306_03685
