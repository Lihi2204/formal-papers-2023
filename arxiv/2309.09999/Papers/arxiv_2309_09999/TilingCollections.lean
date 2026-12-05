module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.Tilings
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Outer `4`-Gon Tiling Collections on $4$-Semi-MPGs (`RGB2_nolineno.tex:536-578`)

Defines the canonical outer `4`-gon boundary edges (`outerQuadEdge`), pair directions (`PairDir`),
and tiling collections $\mathcal{RT}_{0r}$, $\mathcal{GT}^{dir}_{2g}$, $\mathcal{BT}_{4b}$, and
$\mathcal{RGBT}_{kc}$ on a `4`-semi-MPG `Q`, together with parity and membership characterizations
for Section 12 of `arXiv:2309.09999v1`.

## Main declarations

* `Papers.«arxiv-2309.09999».outerQuadEdge`, `Papers.«arxiv-2309.09999».IsPerfectRTiling`,
  `Papers.«arxiv-2309.09999».PairDir`, `Papers.«arxiv-2309.09999».RT0r`,
  `Papers.«arxiv-2309.09999».GT2g`, `Papers.«arxiv-2309.09999».GT2gDir`,
  `Papers.«arxiv-2309.09999».BT4b`, `Papers.«arxiv-2309.09999».RGBT0`,
  `Papers.«arxiv-2309.09999».RGBT2`, `Papers.«arxiv-2309.09999».RGBT2Dir`,
  `Papers.«arxiv-2309.09999».RGBT4`
* `Papers.«arxiv-2309.09999».rt0r_eq_perfect`,
  `Papers.«arxiv-2309.09999».mem_rt0r_iff_exists_rgbT0`,
  `Papers.«arxiv-2309.09999».gt2g_eq_iUnion_dir`,
  `Papers.«arxiv-2309.09999».even_outerQuadColorCount`,
  `Papers.«arxiv-2309.09999».rgbT0_red_eq_union`,
  `Papers.«arxiv-2309.09999».mem_gt2gDir_iff_exists_rgbT2Dir`,
  `Papers.«arxiv-2309.09999».mem_bt4b_iff_exists_rgbT4`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section TilingCollections

variable {V : Type*}

/-- Canonical `4`-gon boundary edges of `(Q, d_out)` for `k : Fin 4`:
`0 ↦ d_out` (`aS`), `1 ↦ Q.facePerm d_out` (`Sb`), `2 ↦ (Q.facePerm ^ 2) d_out` (`bN`),
`3 ↦ (Q.facePerm ^ 3) d_out` (`Na`). -/
def outerQuadEdge {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (k : Fin 4) :
    Sym2 V :=
  let d := (Q.facePerm ^ k.1) d_out
  s(d.fst, d.snd)

/-- Unfolding lemma for `outerQuadEdge`. -/
theorem outerQuadEdge_def {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (k : Fin 4) :
    outerQuadEdge Q d_out k =
      s(((Q.facePerm ^ k.1) d_out).fst, ((Q.facePerm ^ k.1) d_out).snd) := by
  dsimp only [outerQuadEdge]

/-- A **perfect R-tiling** on `(M, d_out)` is an `IsRTiling` with no edges of `T` on the outer
face (`∀ d, M.SameFace d d_out → s(d.fst, d.snd) ∉ T`). -/
def IsPerfectRTiling {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) : Prop :=
  IsRTiling M d_out T ∧ ∀ d : G.Dart, M.SameFace d d_out → s(d.fst, d.snd) ∉ T

@[simp]
theorem isPerfectRTiling_iff {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart)
    (T : Set (Sym2 V)) :
    IsPerfectRTiling M d_out T ↔
      IsRTiling M d_out T ∧ ∀ d : G.Dart, M.SameFace d d_out → s(d.fst, d.snd) ∉ T := Iff.rfl

/-- Six pair-directions along the outer `4`-gon `(a → S → b → N → a)` where `d_out` is `a → S`. -/
inductive PairDir : Type
  | north : PairDir
  | south : PairDir
  | east : PairDir
  | west : PairDir
  | slash : PairDir
  | backslash : PairDir
  deriving DecidableEq, Repr

/-- Equivalence between `PairDir` and `Fin 6`. -/
def pairDirEquivFin6 : PairDir ≃ Fin 6 where
  toFun
    | .north => 0
    | .south => 1
    | .east => 2
    | .west => 3
    | .slash => 4
    | .backslash => 5
  invFun
    | ⟨0, _⟩ => .north
    | ⟨1, _⟩ => .south
    | ⟨2, _⟩ => .east
    | ⟨3, _⟩ => .west
    | ⟨4, _⟩ => .slash
    | ⟨5, _⟩ => .backslash
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypePairDir : Fintype PairDir :=
  Fintype.ofEquiv (Fin 6) pairDirEquivFin6.symm

/-- Predicate characterizing whether index pair `(0, 1, 2, 3)` along `(aS, Sb, bN, Na)`
belongs to direction `dir`:
* `.north` (`∧`): `{bN, Na}` (`k = 2 ∨ k = 3`),
* `.south` (`∨`): `{aS, Sb}` (`k = 0 ∨ k = 1`),
* `.east` (`<`): `{aS, Na}` (`k = 0 ∨ k = 3`),
* `.west` (`>`): `{Sb, bN}` (`k = 1 ∨ k = 2`),
* `.slash` (`//`): `{Sb, Na} = {bS, aN}` (`k = 1 ∨ k = 3`),
* `.backslash` (`\\`): `{aS, bN}` (`k = 0 ∨ k = 2`). -/
def PairDir.memIndex (dir : PairDir) (k : Fin 4) : Prop :=
  match dir with
  | .north => k = 2 ∨ k = 3
  | .south => k = 0 ∨ k = 1
  | .east => k = 0 ∨ k = 3
  | .west => k = 1 ∨ k = 2
  | .slash => k = 1 ∨ k = 3
  | .backslash => k = 0 ∨ k = 2

@[simp]
theorem PairDir.memIndex_north (k : Fin 4) : PairDir.north.memIndex k ↔ k = 2 ∨ k = 3 := Iff.rfl

@[simp]
theorem PairDir.memIndex_south (k : Fin 4) : PairDir.south.memIndex k ↔ k = 0 ∨ k = 1 := Iff.rfl

@[simp]
theorem PairDir.memIndex_east (k : Fin 4) : PairDir.east.memIndex k ↔ k = 0 ∨ k = 3 := Iff.rfl

@[simp]
theorem PairDir.memIndex_west (k : Fin 4) : PairDir.west.memIndex k ↔ k = 1 ∨ k = 2 := Iff.rfl

@[simp]
theorem PairDir.memIndex_slash (k : Fin 4) : PairDir.slash.memIndex k ↔ k = 1 ∨ k = 3 := Iff.rfl

@[simp]
theorem PairDir.memIndex_backslash (k : Fin 4) :
    PairDir.backslash.memIndex k ↔ k = 0 ∨ k = 2 := Iff.rfl

instance instDecidablePairDirMemIndex (dir : PairDir) (k : Fin 4) :
    Decidable (dir.memIndex k) :=
  match dir with
  | .north => inferInstanceAs (Decidable (k = 2 ∨ k = 3))
  | .south => inferInstanceAs (Decidable (k = 0 ∨ k = 1))
  | .east => inferInstanceAs (Decidable (k = 0 ∨ k = 3))
  | .west => inferInstanceAs (Decidable (k = 1 ∨ k = 2))
  | .slash => inferInstanceAs (Decidable (k = 1 ∨ k = 3))
  | .backslash => inferInstanceAs (Decidable (k = 0 ∨ k = 2))

/-- Darts on the outer `4`-face of a `4`-semi-MPG are precisely `(Q.facePerm ^ k.1) d_out`. -/
lemma sameFace_iff_exists_outerQuad [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (d : G.Dart) :
    Q.SameFace d d_out ↔ ∃ k : Fin 4, (Q.facePerm ^ k.1) d_out = d := by
  rw [show Q.SameFace d d_out ↔ Q.SameFace d_out d from ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩,
    sameFace_iff_exists_lt_minimalPeriod, hQ.2.2.1]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨⟨k, hk⟩, heq⟩, fun ⟨k, heq⟩ ↦ ⟨k.1, k.2, heq⟩⟩

/-- $\mathcal{RT}_{0r}(Q)$: perfect R-tilings$^\ast$ on `(Q, d_out)` (zero outer edges in `T`). -/
def RT0r {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) : Set (Set (Sym2 V)) :=
  {T : Set (Sym2 V) | IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∉ T}

/-- $\mathcal{GT}_{2g}(Q)$: single-color tilings$^\ast$ on `(Q, d_out)` with exactly `2` of the
`4` outer boundary edges in `T`. -/
def GT2g {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) : Set (Set (Sym2 V)) :=
  {T : Set (Sym2 V) |
    let _ := Classical.propDecidable
    IsRTilingStar Q d_out T ∧
      (Finset.univ.filter (fun k : Fin 4 ↦ outerQuadEdge Q d_out k ∈ T)).card = 2}

/-- $\mathcal{GT}^{dir}_{2g}(Q)$: single-color tilings$^\ast$ on `(Q, d_out)` whose `2` outer
edges are precisely those in direction `dir`. -/
def GT2gDir {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (dir : PairDir) :
    Set (Set (Sym2 V)) :=
  {T : Set (Sym2 V) |
    IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∈ T ↔ dir.memIndex k}

/-- $\mathcal{BT}_{4b}(Q)$: single-color tilings$^\ast$ on `(Q, d_out)` containing all `4` outer
boundary edges. -/
def BT4b {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) : Set (Set (Sym2 V)) :=
  {T : Set (Sym2 V) | IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∈ T}

/-- Number of outer `4`-gon edges `(0, 1, 2, 3)` having color `c` under `T : RGBTiling Q d_out`. -/
noncomputable def outerQuadColorCount {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling Q d_out) (c : EdgeColor) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 ↦ T.color (outerQuadEdge Q d_out k) = c)).card

/-- $\mathcal{RGBT}_{0c}(Q)$: RGB-tilings on `(Q, d_out)` with `0` outer edges of color `c`. -/
def RGBT0 {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (c : EdgeColor) :
    Set (RGBTiling Q d_out) :=
  {T : RGBTiling Q d_out | outerQuadColorCount T c = 0}

/-- $\mathcal{RGBT}_{2c}(Q)$: RGB-tilings on `(Q, d_out)` with `2` outer edges of color `c`. -/
def RGBT2 {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (c : EdgeColor) :
    Set (RGBTiling Q d_out) :=
  {T : RGBTiling Q d_out | outerQuadColorCount T c = 2}

/-- $\mathcal{RGBT}^{dir}_{2c}(Q)$: RGB-tilings on `(Q, d_out)` whose `c`-colored outer edges
are precisely those in direction `dir`. -/
def RGBT2Dir {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (c : EdgeColor)
    (dir : PairDir) : Set (RGBTiling Q d_out) :=
  {T : RGBTiling Q d_out |
    ∀ k : Fin 4, T.color (outerQuadEdge Q d_out k) = c ↔ dir.memIndex k}

/-- $\mathcal{RGBT}_{4c}(Q)$: RGB-tilings on `(Q, d_out)` with all `4` outer edges of color `c`. -/
def RGBT4 {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart) (c : EdgeColor) :
    Set (RGBTiling Q d_out) :=
  {T : RGBTiling Q d_out | outerQuadColorCount T c = 4}

@[simp]
theorem mem_rt0r_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} :
    T ∈ RT0r Q d_out ↔ IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∉ T :=
  Iff.rfl

@[simp]
theorem mem_gt2g_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} :
    T ∈ GT2g Q d_out ↔
      (let _ := Classical.propDecidable
      IsRTilingStar Q d_out T ∧
        (Finset.univ.filter (fun k : Fin 4 ↦ outerQuadEdge Q d_out k ∈ T)).card = 2) :=
  Iff.rfl

@[simp]
theorem mem_gt2gDir_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {dir : PairDir} {T : Set (Sym2 V)} :
    T ∈ GT2gDir Q d_out dir ↔
      IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∈ T ↔ dir.memIndex k :=
  Iff.rfl

@[simp]
theorem mem_bt4b_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {T : Set (Sym2 V)} :
    T ∈ BT4b Q d_out ↔ IsRTilingStar Q d_out T ∧ ∀ k : Fin 4, outerQuadEdge Q d_out k ∈ T :=
  Iff.rfl

theorem outerQuadColorCount_def {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling Q d_out) (c : EdgeColor) :
    outerQuadColorCount T c =
      (Finset.univ.filter (fun k : Fin 4 ↦ T.color (outerQuadEdge Q d_out k) = c)).card := by
  dsimp only [outerQuadColorCount]

@[simp]
theorem mem_rgbT0_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {c : EdgeColor} {T : RGBTiling Q d_out} :
    T ∈ RGBT0 Q d_out c ↔ outerQuadColorCount T c = 0 := Iff.rfl

@[simp]
theorem mem_rgbT2_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {c : EdgeColor} {T : RGBTiling Q d_out} :
    T ∈ RGBT2 Q d_out c ↔ outerQuadColorCount T c = 2 := Iff.rfl

@[simp]
theorem mem_rgbT2Dir_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {c : EdgeColor} {dir : PairDir} {T : RGBTiling Q d_out} :
    T ∈ RGBT2Dir Q d_out c dir ↔
      ∀ k : Fin 4, T.color (outerQuadEdge Q d_out k) = c ↔ dir.memIndex k := Iff.rfl

@[simp]
theorem mem_rgbT4_iff {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    {c : EdgeColor} {T : RGBTiling Q d_out} :
    T ∈ RGBT4 Q d_out c ↔ outerQuadColorCount T c = 4 := Iff.rfl

/-- Membership in `RT0r Q d_out` is equivalent to `IsPerfectRTiling` plus `2`-colorability. -/
theorem rt0r_eq_perfect [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : Set (Sym2 V)) :
    T ∈ RT0r Q d_out ↔ IsPerfectRTiling Q d_out T ∧ (edgeSubgraph G T).Colorable 2 := by
  simp only [RT0r, Set.mem_ofPred_eq, isRTilingStar_iff, isPerfectRTiling_iff]
  constructor
  · rintro ⟨⟨hR, hbip⟩, h0⟩
    refine ⟨⟨hR, fun d hd ↦ ?_⟩, hbip⟩
    obtain ⟨k, rfl⟩ := (sameFace_iff_exists_outerQuad hQ d).mp hd
    exact h0 k
  · rintro ⟨⟨hR, hp⟩, hbip⟩
    refine ⟨⟨hR, hbip⟩, fun k ↦ hp ((Q.facePerm ^ k.1) d_out) ?_⟩
    exact Perm.SameCycle.symm ⟨(k.1 : ℤ), by rw [zpow_natCast]⟩

/-- Membership in `RT0r Q d_out` equals being the `.red` color set of some `T_rgb ∈ RGBT0`. -/
theorem mem_rt0r_iff_exists_rgbT0 [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : Set (Sym2 V)) :
    T ∈ RT0r Q d_out ↔ ∃ T_rgb ∈ RGBT0 Q d_out .red, T_rgb.colorSet .red = T := by
  constructor
  · rintro ⟨hT, h0⟩
    obtain ⟨T_rgb, hTr⟩ := hQ.exists_rgbTiling_extending .red hT
    refine ⟨T_rgb, ?_, hTr⟩
    change (Finset.univ.filter (fun k : Fin 4 ↦
      T_rgb.color (outerQuadEdge Q d_out k) = .red)).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hcol
    have hk_mem : outerQuadEdge Q d_out k ∈ T_rgb.colorSet .red :=
      (RGBTiling.mem_colorSet T_rgb .red _).mpr ⟨((Q.facePerm ^ k.1) d_out).adj, hcol⟩
    rw [hTr] at hk_mem; exact h0 k hk_mem
  · rintro ⟨T_rgb, h0, rfl⟩
    refine ⟨hQ.isRTilingStar_colorSet T_rgb .red, fun k hk ↦ ?_⟩
    have h0' : (Finset.univ.filter (fun k : Fin 4 ↦
        T_rgb.color (outerQuadEdge Q d_out k) = .red)).card = 0 := h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0'
    exact h0' (Finset.mem_univ k) ((RGBTiling.mem_colorSet T_rgb .red _).mp hk).2

/-- `GT2g Q d_out` decomposes as the union over all six directions of `GT2gDir Q d_out dir`. -/
theorem gt2g_eq_iUnion_dir :
    ∀ {G : SimpleGraph V} (Q : PlanarMap G) (d_out : G.Dart),
      GT2g Q d_out = ⋃ dir : PairDir, GT2gDir Q d_out dir := by
  intro G Q d_out
  classical
  ext T
  simp only [GT2g, GT2gDir, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hT, hcard⟩
    refine ⟨?_, hT, ?_⟩
    · by_cases h0 : outerQuadEdge Q d_out 0 ∈ T
      · by_cases h1 : outerQuadEdge Q d_out 1 ∈ T
        · exact .south
        · by_cases h2 : outerQuadEdge Q d_out 2 ∈ T
          · exact .backslash
          · exact .east
      · by_cases h1 : outerQuadEdge Q d_out 1 ∈ T
        · by_cases h2 : outerQuadEdge Q d_out 2 ∈ T
          · exact .west
          · exact .slash
        · exact .north
    · intro k
      let p : Fin 4 → Bool := fun i ↦ decide (outerQuadEdge Q d_out i ∈ T)
      have hsum :
          (Finset.univ.filter (fun i : Fin 4 ↦ outerQuadEdge Q d_out i ∈ T)).card =
            (if p 0 then 1 else 0) + (if p 1 then 1 else 0) +
            (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_four]
        simp [p]
      rw [hsum] at hcard
      by_cases h0 : outerQuadEdge Q d_out 0 ∈ T <;>
        by_cases h1 : outerQuadEdge Q d_out 1 ∈ T <;>
        by_cases h2 : outerQuadEdge Q d_out 2 ∈ T <;>
        by_cases h3 : outerQuadEdge Q d_out 3 ∈ T <;>
        fin_cases k <;>
        simp_all [p, PairDir.memIndex]
  · rintro ⟨dir, hT, hmem⟩
    refine ⟨hT, ?_⟩
    have hcard_dir :
        (Finset.univ.filter (fun k : Fin 4 ↦ dir.memIndex k)).card = 2 := by
      cases dir <;> decide
    convert hcard_dir using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem k

/-- The three edge-color counts along the outer `4`-gon sum to `4`. -/
theorem sum_outerQuadColorCount {G : SimpleGraph V} {Q : PlanarMap G} {d_out : G.Dart}
    (T : RGBTiling Q d_out) :
    outerQuadColorCount T .red + outerQuadColorCount T .green +
      outerQuadColorCount T .blue = 4 := by
  dsimp only [outerQuadColorCount]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases T.color (outerQuadEdge Q d_out 0) <;>
    rcases T.color (outerQuadEdge Q d_out 1) <;>
    rcases T.color (outerQuadEdge Q d_out 2) <;>
    rcases T.color (outerQuadEdge Q d_out 3) <;>
    decide

private lemma zmod2_eq_zero_or_one_ns (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Each color occurs an even number of times on the outer `4`-gon of any `RGBTiling`. -/
theorem even_outerQuadColorCount [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : RGBTiling Q d_out) (c : EdgeColor) :
    Even (outerQuadColorCount T c) := by
  obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T
  have hface_zero : ∑ k : Fin 4, (T.color (outerQuadEdge Q d_out k)).toKlein = 0 := by
    have hdiff := faceSum_diff_eq_zero Q φ d_out
    let e : Fin 4 ≃ Fin (Function.minimalPeriod Q.facePerm d_out) := finCongr hQ.2.2.1.symm
    rw [← Equiv.sum_comp e] at hdiff
    refine Eq.trans ?_ hdiff
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [outerQuadEdge, e] using (hφ ((Q.facePerm ^ k.1) d_out).adj).symm
  have hproj : ∑ k : Fin 4, c.grandProj (T.color (outerQuadEdge Q d_out k)).toKlein = 0 := by
    rw [← map_sum, hface_zero, map_zero]
  have hterm : ∑ k : Fin 4, c.grandProj (T.color (outerQuadEdge Q d_out k)).toKlein =
      ∑ k : Fin 4, (if T.color (outerQuadEdge Q d_out k) ≠ c then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : T.color (outerQuadEdge Q d_out k) = c
    · simp [h]
    · have hne : c.grandProj (T.color (outerQuadEdge Q d_out k)).toKlein ≠ 0 :=
        fun h0 ↦ h ((EdgeColor.grandProj_eq_zero_iff c _).mp h0)
      rcases zmod2_eq_zero_or_one_ns (c.grandProj (T.color (outerQuadEdge Q d_out k)).toKlein) with
        hz | hz
      · exact (hne hz).elim
      · simp [h, hz]
  rw [hterm, Finset.sum_boole] at hproj
  have heven_ne : Even (Finset.univ.filter (fun k : Fin 4 ↦
      T.color (outerQuadEdge Q d_out k) ≠ c)).card :=
    (ZMod.natCast_eq_zero_iff_even).mp hproj
  have hcompl := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun k : Fin 4 ↦ T.color (outerQuadEdge Q d_out k) = c)
  rw [Finset.card_univ, Fintype.card_fin] at hcompl
  obtain ⟨r, hr⟩ := heven_ne
  refine ⟨2 - r, ?_⟩
  change (Finset.univ.filter (fun k : Fin 4 ↦ T.color (outerQuadEdge Q d_out k) = c)).card = _
  have hr_eq : (Finset.univ.filter (fun k : Fin 4 ↦ ¬T.color (outerQuadEdge Q d_out k) = c)).card =
      2 * r := by simpa [two_mul] using hr
  have hle4 : r ≤ 2 := by omega
  omega

/-- Any `RGBTiling` with zero `.red` outer edges has boundary type `(0r, 4g, 0b)`, `(0r, 0g, 4b)`,
or `(0r, 2g, 2b)`. -/
theorem rgbT0_red_eq_union [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) :
    RGBT0 Q d_out .red =
      RGBT4 Q d_out .green ∪ RGBT4 Q d_out .blue ∪
        (RGBT2 Q d_out .green ∩ RGBT2 Q d_out .blue) := by
  ext T
  have hsum := sum_outerQuadColorCount T
  obtain ⟨kg, hkg⟩ := even_outerQuadColorCount hQ T .green
  obtain ⟨kb, hkb⟩ := even_outerQuadColorCount hQ T .blue
  simp only [RGBT0, RGBT4, RGBT2, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
  omega

/-- Membership in `GT2gDir Q d_out dir` equals being the `.green` color set of an `RGBT2Dir`. -/
theorem mem_gt2gDir_iff_exists_rgbT2Dir [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (dir : PairDir) (T : Set (Sym2 V)) :
    T ∈ GT2gDir Q d_out dir ↔
      ∃ T_rgb ∈ RGBT2Dir Q d_out .green dir, T_rgb.colorSet .green = T := by
  constructor
  · rintro ⟨hT, hmem⟩
    obtain ⟨T_rgb, hTg⟩ := hQ.exists_rgbTiling_extending .green hT
    refine ⟨T_rgb, fun k ↦ ?_, hTg⟩
    have hmemk := hmem k
    rw [← hTg, RGBTiling.mem_colorSet] at hmemk
    have hadj : outerQuadEdge Q d_out k ∈ G.edgeSet := ((Q.facePerm ^ k.1) d_out).adj
    simpa [hadj] using hmemk
  · rintro ⟨T_rgb, hmem, rfl⟩
    refine ⟨hQ.isRTilingStar_colorSet T_rgb .green, fun k ↦ ?_⟩
    have hadj : outerQuadEdge Q d_out k ∈ G.edgeSet := ((Q.facePerm ^ k.1) d_out).adj
    rw [RGBTiling.mem_colorSet]
    simpa [hadj] using hmem k

/-- Membership in `BT4b Q d_out` equals being the `.blue` color set of an `RGBT4`. -/
theorem mem_bt4b_iff_exists_rgbT4 [Finite V] {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (hQ : IsSemiMPG Q d_out 4) (T : Set (Sym2 V)) :
    T ∈ BT4b Q d_out ↔ ∃ T_rgb ∈ RGBT4 Q d_out .blue, T_rgb.colorSet .blue = T := by
  constructor
  · rintro ⟨hT, h4⟩
    obtain ⟨T_rgb, hTb⟩ := hQ.exists_rgbTiling_extending .blue hT
    refine ⟨T_rgb, ?_, hTb⟩
    change (Finset.univ.filter (fun k : Fin 4 ↦
      T_rgb.color (outerQuadEdge Q d_out k) = .blue)).card = 4
    have huniv :
        Finset.univ.filter (fun k : Fin 4 ↦ T_rgb.color (outerQuadEdge Q d_out k) = .blue) =
          Finset.univ := by
      rw [Finset.filter_eq_self]
      intro k _
      have hmem : outerQuadEdge Q d_out k ∈ T_rgb.colorSet .blue := hTb.symm ▸ h4 k
      exact ((RGBTiling.mem_colorSet T_rgb .blue _).mp hmem).2
    rw [huniv, Finset.card_fin]
  · rintro ⟨T_rgb, h4, rfl⟩
    refine ⟨hQ.isRTilingStar_colorSet T_rgb .blue, fun k ↦ ?_⟩
    change (Finset.univ.filter (fun i : Fin 4 ↦
      T_rgb.color (outerQuadEdge Q d_out i) = .blue)).card = 4 at h4
    have hmem := Finset.eq_univ_of_card _ (h4.trans (Fintype.card_fin 4).symm)
    have hk : k ∈ Finset.univ := Finset.mem_univ k
    rw [← hmem, Finset.mem_filter] at hk
    exact (RGBTiling.mem_colorSet T_rgb .blue _).mpr ⟨((Q.facePerm ^ k.1) d_out).adj, hk.2⟩

/-- `GT2g Q d_out` is nonempty iff some direction `GT2gDir Q d_out dir` is nonempty. -/
theorem gt2gDir_nonempty_iff_gt2g_nonempty {G : SimpleGraph V} (Q : PlanarMap G)
    (d_out : G.Dart) :
    (GT2g Q d_out).Nonempty ↔ ∃ dir : PairDir, (GT2gDir Q d_out dir).Nonempty := by
  rw [gt2g_eq_iUnion_dir Q d_out, Set.nonempty_iUnion]

end TilingCollections

end Papers.arxiv_2309_09999
