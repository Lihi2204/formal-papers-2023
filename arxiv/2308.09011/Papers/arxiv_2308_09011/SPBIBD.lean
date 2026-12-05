module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Special Partially Balanced Incomplete Block Designs and Quasi-Symmetric Designs

This module formalizes Section 3 of Fernández, Maksimović, and Rukavina
(`arXiv:2308.09011`):

1. **Designs and SPBIBDs**: `IsOneDesign` ($1$-$(v, b, r, k, \lambda)$ designs with $\lambda = r$),
   `IsSPBIBD` ($(v, b, r, k, \lambda_1, \lambda_2)$ special partially balanced incomplete block
   designs of type $(s, t)$), `IsQuasiSymmetricDesign` (proper quasi-symmetric designs with
   intersection numbers $x < y$), `IsPartialGeometry` (partial geometries $(r, k, t)$), and
   `IsGeneralizedQuadrangleDesign` (generalized quadrangles, bridged to
   `IsGeneralizedQuadrangle`).
2. **Duality (`\cite[Theorem 4.39]{SS-QS}`)**: the dual of a quasi-symmetric
   $(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers $0$ and
   $y > 0$ is a $(b, v, k, r, y, 0)$ SPBIBD of type $(r - 1, t\lambda_1 / y)$ (`dual_isSPBIBD`).
3. **Parameter inequalities (Lemma `\ref{cases}` and Theorem `\ref{cases2}`)**:
   - **Lemma `\ref{cases}`** (`cases_spbibd`): for a non-$2$-design ($t \ne k$, with distinct
     blocks having distinct point sets $y < k$) quasi-symmetric $(v, b, r, k, \lambda_1, 0)$ SPBIBD
     of type $(k - 1, t)$ with intersection numbers $x = 0$ and $y > 0$, we have $y \le t < k$,
     and when $y > 1$, $t > y$ and $\lambda_1 < t\lambda_1 / y < r$.
   - **Counterexample for $t = k$** (`agTwoTwo_isQuasiSymmetricSPBIBD`): the affine plane
     $\mathrm{AG}(2, 2)$ on `Fin 4` is a quasi-symmetric $(4, 6, 3, 2, 1, 0)$ SPBIBD of type
     $(1, 2)$ with $x = 0$ and $y = 1 > 0$ where $t = k = 2$, confirming that excluding
     $2$-designs ($t \ne k$, Section 3 text) is required for $t < k$.
   - **Theorem `\ref{cases2}`** (`cases2_spbibd`): when $y > 1$ (with $y < k$ and $t \ne k$),
     $k \ge 4$ and $r \ge 4$.
   - **Counterexample for Corollary `\ref{tnotr}` (`y > \lambda_1`)**
     (`hyperovalAffinePlanes_isQuasiSymmetricSPBIBD`): the $24$ affine planes in $\mathbb{F}_4^3$
     whose normal directions form a projective hyperoval in $\mathrm{PG}(2, 4)$ form a
     quasi-symmetric $(64, 24, 6, 16, 2, 0)$ SPBIBD of type $(15, 10)$ with $x = 0$ and $y = 4$
     satisfying $t = 10 > 6 = r$.

## Main declarations

- `Papers.arxiv_2308_09011.IsOneDesign`, `Papers.arxiv_2308_09011.IsSPBIBD`,
  `Papers.arxiv_2308_09011.IsQuasiSymmetricDesign`,
  `Papers.arxiv_2308_09011.IsPartialGeometry`,
  `Papers.arxiv_2308_09011.IsGeneralizedQuadrangleDesign`
- `Papers.arxiv_2308_09011.IsGeneralizedQuadrangleDesign.toIsGeneralizedQuadrangle`
- `Papers.arxiv_2308_09011.dual_isSPBIBD` (`\cite[Theorem 4.39]{SS-QS}`)
- `Papers.arxiv_2308_09011.cases_spbibd` (**Lemma `\ref{cases}`**)
- `Papers.arxiv_2308_09011.cases2_spbibd` (**Theorem `\ref{cases2}`**)
- `Papers.arxiv_2308_09011.agTwoTwo_isQuasiSymmetricSPBIBD`
- `Papers.arxiv_2308_09011.HyperovalPoint`, `Papers.arxiv_2308_09011.HyperovalBlock`,
  `Papers.arxiv_2308_09011.hyperovalAffinePlanes_isQuasiSymmetricSPBIBD`

## Source correspondence

- `1designs-2-3-3.tex`:
  - Section 3 definitions (lines 279–308): `IsOneDesign`, `IsSPBIBD`, `IsQuasiSymmetricDesign`,
    `IsPartialGeometry`, `IsGeneralizedQuadrangleDesign`, `dual_isSPBIBD`,
    `isPartialGeometry_iff_isQuasiSymmetric_spbibd`.
  - Lemma `\ref{cases}` (lines 311–320): `cases_spbibd`.
  - Theorem `\ref{cases2}` (lines 329–336): `cases2_spbibd`.

## Formalization Notes

See `README.md#formalization-notes` (`agTwoTwo_isQuasiSymmetricSPBIBD` for Lemma `\ref{cases}`
when $t = k$, and `hyperovalAffinePlanes_isQuasiSymmetricSPBIBD` for Corollary `\ref{tnotr}` when
$y > \lambda_1$).
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open Configuration Finset

section Definitions

/-- A combinatorial incidence structure `(P, L)` is a *$1$-$(v, b, r, k, \lambda)$ design* (with
replication parameter $\lambda = r$) if `Nat.card P = v`, `Nat.card L = b`, and `(P, L)` is
`(r, k)`-tactical. -/
structure IsOneDesign (P L : Type*) [Membership P L] (v b r k : ℕ) : Prop where
  /-- Number of points $v = |\mathcal{P}|$. -/
  card_points : Nat.card P = v
  /-- Number of blocks $b = |\mathcal{B}|$. -/
  card_lines : Nat.card L = b
  /-- `(r, k)`-tactical regularity: each point lies in `r` blocks and each block has `k` points. -/
  isTactical : Configuration.IsTactical P L r k

/-- A $1$-$(v, b, r, k, r)$ design `(P, L)` is a *special partially balanced incomplete block
design* (`(v, b, r, k, lam₁, lam₂)` SPBIBD of type `(s, t)`) if:
1. Any two distinct points are contained in either `lam₁` or `lam₂` blocks.
2. For every flag `(p, B)` (`p ∈ B`), the number of points `q ∈ B \ {p}` occurring with `p` in
   `lam₁` blocks is `s`.
3. For every non-flag `(p, B)` (`p ∉ B`), the number of points `q ∈ B` occurring with `p` in
   `lam₁` blocks is `t`. -/
structure IsSPBIBD (P L : Type*) [Membership P L]
    (v b r k lam₁ lam₂ s t : ℕ) : Prop extends IsOneDesign P L v b r k where
  /-- Any two distinct points lie together in either `lam₁` or `lam₂` blocks. -/
  pair_count_mem : ∀ {p q : P}, p ≠ q →
    Configuration.pairLineCount L p q = lam₁ ∨ Configuration.pairLineCount L p q = lam₂
  /-- For every flag `p ∈ B`, `s` other points of `B` occur with `p` in `lam₁` blocks. -/
  flag_assoc_count : ∀ {p : P} {B : L}, p ∈ B →
    {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁}.ncard = s
  /-- For every non-flag `p ∉ B`, `t` points of `B` occur with `p` in `lam₁` blocks. -/
  nonflag_assoc_count : ∀ {p : P} {B : L}, p ∉ B →
    {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁}.ncard = t

/-- A design `(P, L)` is *(proper) quasi-symmetric* with intersection numbers `x < y` if any two
distinct blocks intersect in either `x` or `y` points, and both intersection numbers are
realized. -/
structure IsQuasiSymmetricDesign (P L : Type*) [Membership P L] (x y : ℕ) : Prop where
  /-- Strict ordering `x < y` of the two intersection numbers. -/
  lt : x < y
  /-- Any two distinct blocks intersect in either `x` or `y` points. -/
  inter_count_mem : ∀ {B₁ B₂ : L}, B₁ ≠ B₂ →
    Configuration.blockInterCount P B₁ B₂ = x ∨ Configuration.blockInterCount P B₁ B₂ = y
  /-- The intersection number `x` is realized by some pair of distinct blocks. -/
  exists_inter_eq_left : ∃ B₁ B₂ : L, B₁ ≠ B₂ ∧ Configuration.blockInterCount P B₁ B₂ = x
  /-- The intersection number `y` is realized by some pair of distinct blocks. -/
  exists_inter_eq_right : ∃ B₁ B₂ : L, B₁ ≠ B₂ ∧ Configuration.blockInterCount P B₁ B₂ = y

/-- A *partial geometry* `(r, k, t)` is a $1$-$(v, b, r, k, r)$ design in which any two points are
incident with at most one block and, for every non-flag `(p, B)`, there exist exactly `t` blocks
incident with `p` and intersecting `B` (`1 ≤ t ≤ r`, `1 ≤ t ≤ k`). -/
structure IsPartialGeometry (P L : Type*) [Membership P L] (v b r k t : ℕ) : Prop extends
    IsOneDesign P L v b r k where
  /-- Bounds `1 ≤ t ≤ r` and `1 ≤ t ≤ k`. -/
  t_bounds : 1 ≤ t ∧ t ≤ r ∧ t ≤ k
  /-- Any two points are incident with at most one block. -/
  partialLinear : Configuration.PartialLinear P L
  /-- For every non-flag `(p, B)`, exactly `t` blocks contain `p` and meet `B`. -/
  nonflag_secant_count : ∀ {p : P} {B : L}, p ∉ B →
    {B' : L | p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B}.ncard = t

/-- A *generalized quadrangle* is a partial geometry with `t = 1`. -/
def IsGeneralizedQuadrangleDesign (P L : Type*) [Membership P L] (v b r k : ℕ) : Prop :=
  IsPartialGeometry P L v b r k 1

end Definitions

section BasicAPI

variable {P L : Type*} [Membership P L]

/-- Flag double-counting identity `v * r = b * k` for a $1$-$(v, b, r, k, r)$ design. -/
theorem IsOneDesign.card_points_mul_eq [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) : v * r = b * k := by
  have := hD.isTactical
  rw [← hD.card_points, ← hD.card_lines]
  exact Configuration.IsTactical.card_points_mul_eq_card_lines_mul

/-- If `0 < b` and `0 < k` in a $1$-$(v, b, r, k, r)$ design, then `0 < v`. -/
lemma IsOneDesign.pos_v_of_pos_k [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (hb : 0 < b) (hk : 0 < k) : 0 < v := by
  have hmul := hD.card_points_mul_eq
  by_contra hv0
  have hv : v = 0 := by omega
  rw [hv, zero_mul] at hmul
  exact absurd hmul.symm (Nat.mul_ne_zero hb.ne' hk.ne')

/-- If `0 < v` and `0 < r` in a $1$-$(v, b, r, k, r)$ design, then `0 < b`. -/
lemma IsOneDesign.pos_b_of_pos_r [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (hv : 0 < v) (hr : 0 < r) : 0 < b := by
  have hmul := hD.card_points_mul_eq
  by_contra hb0
  have hb : b = 0 := by omega
  rw [hb, zero_mul] at hmul
  exact absurd hmul (Nat.mul_ne_zero hv.ne' hr.ne')

/-- If `0 < v` and `r < b` in a $1$-$(v, b, r, k, r)$ design, then there exists a non-flag
`(p, B)` (`p ∉ B`). -/
lemma IsOneDesign.exists_nonflag_of_r_lt_b [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (hv : 0 < v) (hrb : r < b) : ∃ (p : P) (B : L), p ∉ B := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hP_pos : 0 < Fintype.card P := by rwa [← Nat.card_eq_fintype_card, hD.card_points]
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp hP_pos
  by_contra hall
  push Not at hall
  have hdeg : Configuration.lineCount L p = b := by
    rw [Configuration.lineCount, Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeUnivEquiv (hall p)), ← Nat.card_eq_fintype_card,
      hD.card_lines]
  have hr : Configuration.lineCount L p = r := hD.isTactical.lineCount_eq p
  omega

/-- If `0 < b` and `k < v` in a $1$-$(v, b, r, k, r)$ design, then there exists a non-flag
`(p, B)` (`p ∉ B`). -/
lemma IsOneDesign.exists_nonflag_of_k_lt_v [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (hb : 0 < b) (hkv : k < v) : ∃ (p : P) (B : L), p ∉ B := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have hL_pos : 0 < Fintype.card L := by rwa [← Nat.card_eq_fintype_card, hD.card_lines]
  obtain ⟨B⟩ := Fintype.card_pos_iff.mp hL_pos
  by_contra hall
  push Not at hall
  have hdeg : Configuration.pointCount P B = v := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card,
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun p ↦ hall p B), ← Nat.card_eq_fintype_card,
      hD.card_points]
  have hk : Configuration.pointCount P B = k := hD.isTactical.pointCount_eq B
  omega

/-- If a $1$-$(v, b, r, k, r)$ design has two disjoint blocks and `0 < k`, then `r < b`. -/
lemma IsOneDesign.r_lt_b_of_exists_disjoint [Finite P] [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (hk : 0 < k)
    (hdisj : ∃ B₁ B₂ : L, B₁ ≠ B₂ ∧ Configuration.blockInterCount P B₁ B₂ = 0) : r < b := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨B₁, B₂, _, h0⟩ := hdisj
  have hB₁_pos : 0 < Fintype.card {p : P // p ∈ B₁} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hD.isTactical.pointCount_eq B₁]
    exact hk
  obtain ⟨⟨p, hpB₁⟩⟩ := Fintype.card_pos_iff.mp hB₁_pos
  have hpB₂ : p ∉ B₂ := by
    intro hp2
    rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h0
    exact (Fintype.card_pos_iff.mpr ⟨⟨p, hpB₁, hp2⟩⟩).ne' h0
  rw [← hD.isTactical.lineCount_eq p, Configuration.lineCount, Nat.card_eq_fintype_card,
    ← hD.card_lines, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := (p ∈ ·)) hpB₂

/-- For any block `B : L` in a $1$-$(v, b, r, k, r)$ design, `{q : P | q ∈ B}.ncard = k`. -/
lemma IsOneDesign.ncard_pointsOn [Finite P] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (B : L) : {q : P | q ∈ B}.ncard = k := by
  have := Fintype.ofFinite P
  classical
  rw [← hD.isTactical.pointCount_eq B, Configuration.pointCount, Nat.card_eq_fintype_card,
    Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun q ↦ ⟨q.1, Set.mem_toFinset.mp q.2⟩, fun q ↦ ⟨q.1, Set.mem_toFinset.mpr q.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- For any point `p : P` in a $1$-$(v, b, r, k, r)$ design, `{B : L | p ∈ B}.ncard = r`. -/
lemma IsOneDesign.ncard_linesThrough [Finite L] {v b r k : ℕ}
    (hD : IsOneDesign P L v b r k) (p : P) : {B : L | p ∈ B}.ncard = r := by
  have := Fintype.ofFinite L
  classical
  rw [← hD.isTactical.lineCount_eq p, Configuration.lineCount, Nat.card_eq_fintype_card,
    Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
  exact Fintype.card_congr
    ⟨fun B ↦ ⟨B.1, Set.mem_toFinset.mp B.2⟩, fun B ↦ ⟨B.1, Set.mem_toFinset.mpr B.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- In a `(v, b, r, k, lam₁, 0)` SPBIBD with `0 < lam₁`, two distinct points `p ≠ q` lie in `lam₁`
blocks if and only if they share at least one common block. -/
lemma IsSPBIBD.pairLineCount_eq_lam₁_iff [Finite L] {v b r k lam₁ s t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hlam : 0 < lam₁) {p q : P} (hpq : p ≠ q) :
    Configuration.pairLineCount L p q = lam₁ ↔ ∃ B : L, p ∈ B ∧ q ∈ B := by
  have := Fintype.ofFinite L
  classical
  constructor
  · intro h
    rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at h
    obtain ⟨⟨B, hB⟩⟩ := Fintype.card_pos_iff.mp (h ▸ hlam)
    exact ⟨B, hB⟩
  · rintro ⟨B, hpB, hqB⟩
    have hpos : 0 < Configuration.pairLineCount L p q := by
      rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨⟨B, hpB, hqB⟩⟩
    rcases hD.pair_count_mem hpq with h1 | h0
    · exact h1
    · omega

/-- In an incomplete `(v, b, r, k, lam₁, lam₂)` SPBIBD (`0 < v` and `r < b`), `t ≤ k`. -/
lemma IsSPBIBD.t_le_k [Finite P] [Finite L] {v b r k lam₁ lam₂ s t : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ lam₂ s t) (hv : 0 < v) (hrb : r < b) : t ≤ k := by
  obtain ⟨p, B, hpB⟩ := hD.toIsOneDesign.exists_nonflag_of_r_lt_b hv hrb
  rw [← hD.nonflag_assoc_count hpB, ← hD.toIsOneDesign.ncard_pointsOn B]
  exact Set.ncard_le_ncard (fun _ hq ↦ hq.1) (Set.toFinite _)

/-- In a quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD with `2 ≤ y`, `2 ≤ lam₁`. -/
lemma two_le_lam₁_of_two_le_y [Finite P] [Finite L] {v b r k lam₁ s t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 2 ≤ y) : 2 ≤ lam₁ := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨B₁, B₂, hne, hy_cnt⟩ := hQS.exists_inter_eq_right
  have hinter_card : 2 ≤ Fintype.card {p : P // p ∈ B₁ ∧ p ∈ B₂} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.blockInterCount_def, hy_cnt]
    exact hy
  obtain ⟨⟨p₁, hp₁₁, hp₁₂⟩, ⟨p₂, hp₂₁, hp₂₂⟩, hp12⟩ := Fintype.one_lt_card_iff.mp hinter_card
  have hp12' : p₁ ≠ p₂ := fun h ↦ hp12 (Subtype.ext h)
  have hplc_ge2 : 2 ≤ Configuration.pairLineCount L p₁ p₂ := by
    rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
    refine Fintype.one_lt_card_iff.mpr ⟨⟨B₁, hp₁₁, hp₂₁⟩, ⟨B₂, hp₁₂, hp₂₂⟩, ?_⟩
    intro h
    injection h with h'
    exact hne h'
  rcases hD.pair_count_mem hp12' with h1 | h0
  · omega
  · omega

/-- Basic parameter positivity (`0 < k`, `0 < v`, `0 < r`, `2 ≤ b`, `r < b`, `1 ≤ lam₁`) for a
quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD with intersection numbers `0` and `y > 0` and
`t ≠ k`. -/
lemma quasiSymmetric_spbibd_pos_params [Finite P] [Finite L] {v b r k lam₁ s t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (htk : t ≠ k) :
    0 < k ∧ 0 < v ∧ 0 < r ∧ 2 ≤ b ∧ r < b ∧ 1 ≤ lam₁ := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨B₁, B₂, hne, hy_cnt⟩ := hQS.exists_inter_eq_right
  have hinter_card : 1 ≤ Fintype.card {p : P // p ∈ B₁ ∧ p ∈ B₂} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.blockInterCount_def, hy_cnt]
    exact hy
  obtain ⟨⟨p, hp₁, hp₂⟩⟩ := Fintype.card_pos_iff.mp hinter_card
  have hk_pos : 0 < k := by
    rw [← hD.isTactical.pointCount_eq B₁, Configuration.pointCount, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨p, hp₁⟩⟩
  have hv_pos : 0 < v := by
    rw [← hD.card_points, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨p⟩
  have hr_pos : 0 < r := by
    rw [← hD.isTactical.lineCount_eq p, Configuration.lineCount, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨B₁, hp₁⟩⟩
  have hb_ge2 : 2 ≤ b := by
    rw [← hD.card_lines, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨B₁, B₂, hne⟩
  have hrb : r < b := hD.toIsOneDesign.r_lt_b_of_exists_disjoint hk_pos hQS.exists_inter_eq_left
  have hlam1 : 1 ≤ lam₁ := by
    by_contra hlam0
    have hlam : lam₁ = 0 := by omega
    obtain ⟨p₀, B₀, hp₀B₀⟩ := hD.toIsOneDesign.exists_nonflag_of_r_lt_b hv_pos hrb
    have heq_set : {q : P | q ∈ B₀ ∧ q ≠ p₀ ∧ Configuration.pairLineCount L p₀ q = lam₁} =
        {q : P | q ∈ B₀} := by
      ext q
      simp only [Set.mem_ofPred_eq, hlam]
      refine ⟨fun h ↦ h.1, fun hqB₀ ↦ ?_⟩
      have hqp₀ : q ≠ p₀ := fun h ↦ hp₀B₀ (h ▸ hqB₀)
      refine ⟨hqB₀, hqp₀, ?_⟩
      rcases hD.pair_count_mem hqp₀.symm with h1 | h0
      · exact h1.trans hlam
      · exact h0
    have hcnt := hD.nonflag_assoc_count hp₀B₀
    rw [heq_set, hD.toIsOneDesign.ncard_pointsOn B₀] at hcnt
    exact htk hcnt.symm
  exact ⟨hk_pos, hv_pos, hr_pos, hb_ge2, hrb, hlam1⟩

/-- Double-counting incidence chains `(q, B')` with `q ∈ B` and `p, q ∈ B'` for a non-flag
`(p, B)` (`p ∉ B`) in a quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD with intersection numbers
`0` and `y > 0` (`t ≠ k`) yields `{B' : L | p ∈ B' ∧ blockInterCount P B' B = y}.ncard * y =
t * lam₁`, hence `y ∣ t * lam₁` and `{B' : L | p ∈ B' ∧ blockInterCount P B' B = y}.ncard =
t * lam₁ / y`. -/
theorem nonflag_secant_mul_y_eq [Finite P] [Finite L] {v b r k lam₁ s t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 s t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (htk : t ≠ k) {p : P} {B : L} (hpB : p ∉ B) :
    {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B = y}.ncard * y = t * lam₁ ∧
      y ∣ t * lam₁ ∧
      {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B = y}.ncard = t * lam₁ / y := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨_, _, _, _, _, hlam1⟩ := quasiSymmetric_spbibd_pos_params hD hQS hy htk
  let Bpts : Finset P := Finset.univ.filter (· ∈ B)
  let Lp : Finset L := Finset.univ.filter (p ∈ ·)
  have hsum_comm :
      ∑ q ∈ Bpts, ∑ B' ∈ Lp, (if q ∈ B' then 1 else 0) =
        ∑ B' ∈ Lp, ∑ q ∈ Bpts, (if q ∈ B' then 1 else 0) :=
    Finset.sum_comm
  have hleft_inner : ∀ q ∈ Bpts,
      (∑ B' ∈ Lp, if q ∈ B' then 1 else 0) = Configuration.pairLineCount L p q := by
    intro q _
    rw [← Finset.card_filter, Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun B' hB' ↦ ⟨B', (Finset.mem_filter.mp (Finset.mem_filter.mp hB').1).2,
        (Finset.mem_filter.mp hB').2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_
    rintro ⟨B', hpB', hqB'⟩ _
    exact ⟨B', Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB'⟩, hqB'⟩, rfl⟩
  have hleft : ∑ q ∈ Bpts, ∑ B' ∈ Lp, (if q ∈ B' then 1 else 0) = t * lam₁ := by
    rw [Finset.sum_congr rfl hleft_inner]
    have hsplit : ∀ q ∈ Bpts, Configuration.pairLineCount L p q =
        if q ≠ p ∧ Configuration.pairLineCount L p q = lam₁ then lam₁ else 0 := by
      intro q hq
      have hqB : q ∈ B := (Finset.mem_filter.mp hq).2
      have hqp : q ≠ p := fun h ↦ hpB (h ▸ hqB)
      rcases hD.pair_count_mem hqp.symm with h1 | h0
      · simp [hqp, h1]
      · simp [h0]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
    congr 1
    rw [← hD.nonflag_assoc_count hpB, Set.ncard_eq_toFinset_card']
    refine congrArg Finset.card (Finset.ext fun q ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq, Bpts]
  have hright_inner : ∀ B' ∈ Lp,
      (∑ q ∈ Bpts, if q ∈ B' then 1 else 0) = Configuration.blockInterCount P B' B := by
    intro B' _
    rw [← Finset.card_filter, Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
    refine Finset.card_bij
      (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h) ?_
    rintro ⟨q, hqB', hqB⟩ _
    exact ⟨q, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩, hqB'⟩, rfl⟩
  have hright : ∑ B' ∈ Lp, ∑ q ∈ Bpts, (if q ∈ B' then 1 else 0) =
      {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B = y}.ncard * y := by
    rw [Finset.sum_congr rfl hright_inner]
    have hsplit : ∀ B' ∈ Lp, Configuration.blockInterCount P B' B =
        if Configuration.blockInterCount P B' B = y then y else 0 := by
      intro B' hB'
      have hpB' : p ∈ B' := (Finset.mem_filter.mp hB').2
      have hne : B' ≠ B := fun h ↦ hpB (h ▸ hpB')
      rcases hQS.inter_count_mem hne with h0 | hy'
      · simp [h0]
      · simp [hy']
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero, add_zero]
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    refine congrArg Finset.card (Finset.ext fun B' ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_ofPred_eq, Lp]
  have hmul :
      {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B = y}.ncard * y = t * lam₁ := by
    rw [← hright, ← hsum_comm, hleft]
  exact ⟨hmul, ⟨_, hmul.symm.trans (mul_comm _ _)⟩,
    by rw [← hmul, Nat.mul_div_cancel _ hy]⟩

/-- **Duality of quasi-symmetric SPBIBDs (`\cite[Theorem 4.39]{SS-QS}`)**:
The dual of a quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD `(P, L)` of type `(k - 1, t)` with
intersection numbers `x = 0` and `y > 0` (`t ≠ k`) is a `(b, v, k, r, y, 0)` SPBIBD
`(Configuration.Dual L, Configuration.Dual P)` of type `(r - 1, t * lam₁ / y)`. -/
theorem dual_isSPBIBD [Finite P] [Finite L] {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (htk : t ≠ k) :
    IsSPBIBD (Configuration.Dual L) (Configuration.Dual P)
      b v k r y 0 (r - 1) (t * lam₁ / y) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  have := hD.isTactical
  refine
    { card_points := (Nat.card_congr Configuration.Dual.ofDual).trans hD.card_lines
      card_lines := (Nat.card_congr Configuration.Dual.ofDual).trans hD.card_points
      isTactical := inferInstance
      pair_count_mem := fun {B₁ B₂} hne ↦ by
        rw [Configuration.Dual.pairLineCount_eq]
        exact (hQS.inter_count_mem (Configuration.Dual.ofDual.injective.ne hne)).symm
      flag_assoc_count := fun {B p} hBp ↦ by
        have hpB : Configuration.Dual.ofDual p ∈ Configuration.Dual.ofDual B :=
          Configuration.Dual.ofDual_mem.mp hBp
        have hset :
            {B' : Configuration.Dual L | B' ∈ p ∧ B' ≠ B ∧
              Configuration.pairLineCount (Configuration.Dual P) B B' = y} =
              Configuration.Dual.toDual ''
                ({B₀ : L | Configuration.Dual.ofDual p ∈ B₀} \ {Configuration.Dual.ofDual B}) := by
          ext B'
          simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
            Configuration.Dual.pairLineCount_eq]
          constructor
          · rintro ⟨hB'p, hne, hy'⟩
            refine ⟨Configuration.Dual.ofDual B', ⟨Configuration.Dual.ofDual_mem.mp hB'p, ?_⟩, rfl⟩
            exact fun h ↦ hne (Configuration.Dual.ofDual.injective h)
          · rintro ⟨B₀, ⟨hpB₀, hne⟩, rfl⟩
            have hne' : Configuration.Dual.ofDual B ≠ B₀ := Ne.symm hne
            refine ⟨Configuration.Dual.mem_toDual.mpr hpB₀,
              Configuration.Dual.toDual.injective.ne hne, ?_⟩
            rcases hQS.inter_count_mem hne' with h0 | hy'
            · exfalso
              rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h0
              exact (Fintype.card_pos_iff.mpr ⟨⟨Configuration.Dual.ofDual p, hpB, hpB₀⟩⟩).ne' h0
            · exact hy'
        rw [hset, Set.ncard_image_of_injective _ Configuration.Dual.toDual.injective]
        have hmem : Configuration.Dual.ofDual B ∈ {B₀ : L | Configuration.Dual.ofDual p ∈ B₀} := hpB
        have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hmem)
        rw [Set.ncard_singleton, hD.toIsOneDesign.ncard_linesThrough] at hsdiff
        omega
      nonflag_assoc_count := fun {B p} hBp ↦ by
        have hpB : Configuration.Dual.ofDual p ∉ Configuration.Dual.ofDual B :=
          mt Configuration.Dual.ofDual_mem.mpr hBp
        have hset :
            {B' : Configuration.Dual L | B' ∈ p ∧ B' ≠ B ∧
              Configuration.pairLineCount (Configuration.Dual P) B B' = y} =
              Configuration.Dual.toDual ''
                {B₀ : L | Configuration.Dual.ofDual p ∈ B₀ ∧
                  Configuration.blockInterCount P B₀ (Configuration.Dual.ofDual B) = y} := by
          ext B'
          simp only [Set.mem_ofPred_eq, Set.mem_image, Configuration.Dual.pairLineCount_eq]
          constructor
          · rintro ⟨hB'p, _, hy'⟩
            refine ⟨Configuration.Dual.ofDual B', ⟨Configuration.Dual.ofDual_mem.mp hB'p, ?_⟩, rfl⟩
            rwa [Configuration.blockInterCount_comm]
          · rintro ⟨B₀, ⟨hpB₀, hy'⟩, rfl⟩
            have hne : Configuration.Dual.toDual B₀ ≠ B := fun h ↦
              hpB (h ▸ hpB₀)
            refine ⟨Configuration.Dual.mem_toDual.mpr hpB₀, hne, ?_⟩
            rwa [Configuration.blockInterCount_comm]
        rw [hset, Set.ncard_image_of_injective _ Configuration.Dual.toDual.injective]
        exact (nonflag_secant_mul_y_eq hD hQS hy htk hpB).2.2 }

end BasicAPI

section PartialGeometryAndGQ

variable {P L : Type*} [Membership P L]

/-- Every generalized quadrangle design (`IsGeneralizedQuadrangleDesign P L v b r k`) with `1 ≤ r`
and `1 ≤ k` induces an `IsGeneralizedQuadrangle` instance on the canonical `Finset P` block family
`fun l : L ↦ Finset.univ.filter (· ∈ l)` with parameters `s = k - 1` and `t = r - 1`. -/
theorem IsGeneralizedQuadrangleDesign.toIsGeneralizedQuadrangle [Fintype P] [Fintype L]
    [Nonempty L] {v b r k : ℕ} (hGQ : IsGeneralizedQuadrangleDesign P L v b r k)
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    IsGeneralizedQuadrangle
      (fun l : L ↦ @Finset.filter P (· ∈ l) (Classical.decPred _) Finset.univ)
      (k - 1) (r - 1) := by
  classical
  have := hGQ.isTactical
  have := hGQ.partialLinear
  have hb_pos : 0 < b := by
    rw [← hGQ.card_lines, Nat.card_eq_fintype_card]; exact Fintype.card_pos
  have hv_pos : 0 < v := hGQ.toIsOneDesign.pos_v_of_pos_k hb_pos (by omega)
  refine
    { lines_nonempty := Finset.univ_nonempty
      card_lines := fun l ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
          ← Configuration.pointCount, hGQ.isTactical.pointCount_eq l, Nat.sub_add_cancel hk]
      card_pointPencil := fun x ↦ by
        have hlc := hGQ.isTactical.lineCount_eq x
        rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hlc
        have hpen : BlockIncidence.pointPencil
              (fun l : L ↦ @Finset.filter P (· ∈ l) (Classical.decPred _) Finset.univ) x =
            Finset.univ.filter (x ∈ ·) := by
          ext l; simp [BlockIncidence.mem_pointPencil]
        rw [hpen, hlc, Nat.sub_add_cancel hr]
      inter_lines_subsingleton := fun {l₁ l₂} hne ↦ by
        intro p₁ hp₁ p₂ hp₂
        have hp₁' : p₁ ∈ l₁ ∧ p₁ ∈ l₂ := by simpa using hp₁
        have hp₂' : p₂ ∈ l₁ ∧ p₂ ∈ l₂ := by simpa using hp₂
        exact Configuration.PartialLinear.eq_of_ne_line hne hp₁'.1 hp₂'.1 hp₁'.2 hp₂'.2
      existsUnique_collinear_on_line := fun x l hxl ↦ by
        have hxl' : x ∉ l := by simpa using hxl
        have hcnt := hGQ.nonflag_secant_count hxl'
        obtain ⟨l', hl'⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hcnt ▸ Nat.one_pos)
        obtain ⟨hxl'_in, y, hyl', hyl⟩ := hl'
        have hsub : {B' : L | x ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ l} = {l'} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hxl'_in, y, hyl', hyl⟩, fun l'' hl'' ↦ by
            have hle1 : {B' : L | x ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ l}.ncard ≤ 1 := by omega
            exact (Set.ncard_le_one (Set.toFinite _)).mp hle1 l'' hl'' l'
              ⟨hxl'_in, y, hyl', hyl⟩⟩
        refine ⟨y, ⟨by simp [hyl], l', by simp [hxl'_in], by simp [hyl']⟩, ?_⟩
        rintro z ⟨hzl, m, hxm, hzm⟩
        have hzl' : z ∈ l := by simpa using hzl
        have hxm' : x ∈ m := by simpa using hxm
        have hzm' : z ∈ m := by simpa using hzm
        have hm_mem : m ∈ {B' : L | x ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ l} := ⟨hxm', z, hzm', hzl'⟩
        rw [hsub, Set.mem_singleton_iff] at hm_mem
        subst hm_mem
        have hml : m ≠ l := fun h ↦ hxl' (h ▸ hxm')
        exact Configuration.PartialLinear.eq_of_ne_line hml hzm' hyl' hzl' hyl }

/-- Equivalence between partial geometries `(r, k, t)` (with `1 ≤ t < k` and `t < r`) and
quasi-symmetric `(v, b, r, k, 1, 0)` SPBIBDs of type `(k - 1, t)` with intersection numbers
`x = 0` and `y = 1` (Section 3, line 304). -/
theorem isPartialGeometry_iff_isQuasiSymmetric_spbibd [Finite P] [Finite L] [Nonempty P]
    {v b r k t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (htr : t < r) :
    IsPartialGeometry P L v b r k t ↔
      IsSPBIBD P L v b r k 1 0 (k - 1) t ∧ IsQuasiSymmetricDesign P L 0 1 := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  constructor
  · intro hPG
    have := hPG.isTactical
    have := hPG.partialLinear
    have hv_pos : 0 < v := by
      rw [← hPG.card_points, Nat.card_eq_fintype_card]; exact Fintype.card_pos
    have hb_pos : 0 < b := hPG.toIsOneDesign.pos_b_of_pos_r hv_pos (by omega)
    have hsp : IsSPBIBD P L v b r k 1 0 (k - 1) t :=
      { toIsOneDesign := hPG.toIsOneDesign
        pair_count_mem := fun {p q} hpq ↦ by
          rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
          have hle1 : Fintype.card {l : L // p ∈ l ∧ q ∈ l} ≤ 1 :=
            Fintype.card_le_one_iff_subsingleton.mpr
              (Configuration.PartialLinear.subsingleton_linesThrough hpq)
          omega
        flag_assoc_count := fun {p B} hpB ↦ by
          have hset : {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = 1} =
              {q : P | q ∈ B} \ {p} := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hqB, hqp⟩ ↦ ⟨hqB, hqp, ?_⟩⟩
            rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
            have hle1 : Fintype.card {l : L // p ∈ l ∧ q ∈ l} ≤ 1 :=
              Fintype.card_le_one_iff_subsingleton.mpr
                (Configuration.PartialLinear.subsingleton_linesThrough (Ne.symm hqp))
            have hge1 : 1 ≤ Fintype.card {l : L // p ∈ l ∧ q ∈ l} :=
              Fintype.card_pos_iff.mpr ⟨⟨B, hpB, hqB⟩⟩
            omega
          rw [hset]
          have hmemB : p ∈ ({q : P | q ∈ B} : Set P) := hpB
          have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hmemB)
          rw [Set.ncard_singleton, hPG.toIsOneDesign.ncard_pointsOn B] at hsdiff
          omega
        nonflag_assoc_count := fun {p B} hpB ↦ by
          let f : {B' : L // p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B} →
              {q : P // q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = 1} := fun B' ↦
            let q := B'.2.2.choose
            have hq : q ∈ B'.1 ∧ q ∈ B := B'.2.2.choose_spec
            have hqp : q ≠ p := fun h ↦ hpB (h ▸ hq.2)
            have hplc : Configuration.pairLineCount L p q = 1 := by
              rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
              have hle1 : Fintype.card {l : L // p ∈ l ∧ q ∈ l} ≤ 1 :=
                Fintype.card_le_one_iff_subsingleton.mpr
                  (Configuration.PartialLinear.subsingleton_linesThrough (Ne.symm hqp))
              have hge1 : 1 ≤ Fintype.card {l : L // p ∈ l ∧ q ∈ l} :=
                Fintype.card_pos_iff.mpr ⟨⟨B'.1, B'.2.1, hq.1⟩⟩
              omega
            ⟨q, hq.2, hqp, hplc⟩
          have hf_bij : Function.Bijective f := by
            refine ⟨fun B₁ B₂ heq ↦ ?_, fun ⟨q, hqB, hqp, hplc⟩ ↦ ?_⟩
            · have hq1 := B₁.2.2.choose_spec
              have hq2 := B₂.2.2.choose_spec
              have hq_eq : B₁.2.2.choose = B₂.2.2.choose := congrArg Subtype.val heq
              have hqp1 : p ≠ B₁.2.2.choose := fun h ↦ hpB (h ▸ hq1.2)
              apply Subtype.ext
              exact Configuration.PartialLinear.eq_of_ne_point hqp1 B₁.2.1 hq1.1 B₂.2.1
                (hq_eq ▸ hq2.1)
            · rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card] at hplc
              obtain ⟨⟨B', hpB', hqB'⟩⟩ := Fintype.card_pos_iff.mp (hplc ▸ Nat.one_pos)
              refine ⟨⟨B', hpB', q, hqB', hqB⟩, Subtype.ext ?_⟩
              set q' := (⟨B', hpB', q, hqB', hqB⟩ :
                {B' : L // p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B}).2.2.choose
              have hq' := (⟨B', hpB', q, hqB', hqB⟩ :
                {B' : L // p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B}).2.2.choose_spec
              have hB'B : B' ≠ B := fun h ↦ hpB (h ▸ hpB')
              exact Configuration.PartialLinear.eq_of_ne_line hB'B hq'.1 hqB' hq'.2 hqB
          have hcard_eq : {B' : L | p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B}.ncard =
              {q : P | q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount L p q = 1}.ncard :=
            Set.ncard_congr (fun B' hB' ↦ (f ⟨B', hB'⟩).1) (fun _ hB' ↦ (f ⟨_, hB'⟩).2)
              (fun B₁ h₁ B₂ h₂ heq ↦ congrArg Subtype.val (hf_bij.1 (Subtype.ext heq)))
              (fun q hq ↦ let ⟨⟨B', hB'⟩, hfq⟩ := hf_bij.2 ⟨q, hq⟩;
                ⟨B', hB', congrArg Subtype.val hfq⟩)
          rw [← hcard_eq, hPG.nonflag_secant_count hpB] }
    have hqs : IsQuasiSymmetricDesign P L 0 1 := by
      have hinter_mem : ∀ {B₁ B₂ : L}, B₁ ≠ B₂ →
          Configuration.blockInterCount P B₁ B₂ = 0 ∨
            Configuration.blockInterCount P B₁ B₂ = 1 := by
        intro B₁ B₂ hne
        rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
        have hle1 : Fintype.card {p : P // p ∈ B₁ ∧ p ∈ B₂} ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr
            (Configuration.PartialLinear.subsingleton_pointsOn hne)
        omega
      have hex_nonflag : ∃ (p₀ : P) (B₁ : L), p₀ ∉ B₁ := by
        have hL_pos : 0 < Fintype.card L := by rwa [← Nat.card_eq_fintype_card, hPG.card_lines]
        obtain ⟨B₁⟩ := Fintype.card_pos_iff.mp hL_pos
        have hB₁_pos : 0 < Fintype.card {p : P // p ∈ B₁} := by
          rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
            hPG.isTactical.pointCount_eq B₁]
          omega
        obtain ⟨⟨p, hpB₁⟩⟩ := Fintype.card_pos_iff.mp hB₁_pos
        have hp_card : 2 ≤ Fintype.card {B : L // p ∈ B} := by
          rw [← Nat.card_eq_fintype_card, ← Configuration.lineCount, hPG.isTactical.lineCount_eq p]
          omega
        obtain ⟨⟨B', hpB'⟩, ⟨B'', hpB''⟩, hne'⟩ := Fintype.one_lt_card_iff.mp hp_card
        have hex_B₂ : ∃ B₂ : L, B₂ ≠ B₁ ∧ p ∈ B₂ := by
          by_cases h1 : B' = B₁
          · exact ⟨B'', fun h ↦ hne' (Subtype.ext (h1.trans h.symm)), hpB''⟩
          · exact ⟨B', h1, hpB'⟩
        obtain ⟨B₂, hB₂1, hpB₂⟩ := hex_B₂
        have hB₂_card : 2 ≤ Fintype.card {q : P // q ∈ B₂} := by
          rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount,
            hPG.isTactical.pointCount_eq B₂]
          omega
        obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hq12⟩ := Fintype.one_lt_card_iff.mp hB₂_card
        have hex_p₀ : ∃ p₀ : P, p₀ ∈ B₂ ∧ p₀ ≠ p := by
          by_cases h1 : q₁ = p
          · exact ⟨q₂, hq₂, fun h ↦ hq12 (Subtype.ext (h1.trans h.symm))⟩
          · exact ⟨q₁, hq₁, h1⟩
        obtain ⟨p₀, hp₀B₂, hp₀p⟩ := hex_p₀
        exact ⟨p₀, B₁, fun hp₀B₁ ↦ hB₂1
          (Configuration.PartialLinear.eq_of_ne_point hp₀p hp₀B₂ hpB₂ hp₀B₁ hpB₁)⟩
      obtain ⟨p₀, B₁, hp₀B₁⟩ := hex_nonflag
      have hex_right : ∃ B₂ B₃ : L, B₂ ≠ B₃ ∧ Configuration.blockInterCount P B₂ B₃ = 1 := by
        obtain ⟨B', hp₀B', q, hqB', hqB₁⟩ :=
          (Set.ncard_pos (Set.toFinite _)).mp (hPG.nonflag_secant_count hp₀B₁ ▸ ht1)
        have hne : B' ≠ B₁ := fun h ↦ hp₀B₁ (h ▸ hp₀B')
        refine ⟨B', B₁, hne, ?_⟩
        rcases hinter_mem hne with h0 | h1
        · exfalso
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h0
          exact (Fintype.card_pos_iff.mpr ⟨⟨q, hqB', hqB₁⟩⟩).ne' h0
        · exact h1
      have hex_left : ∃ B₂ B₃ : L, B₂ ≠ B₃ ∧ Configuration.blockInterCount P B₂ B₃ = 0 := by
        have hsub_base : {B' : L | p₀ ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B₁} ⊆ {B' : L | p₀ ∈ B'} :=
          fun _ h ↦ h.1
        have hsub : {B' : L | p₀ ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B₁} ⊂ {B' : L | p₀ ∈ B'} := by
          rw [Set.ssubset_iff_of_subset hsub_base]
          by_contra hall
          push Not at hall
          have heq : {B' : L | p₀ ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B₁} = {B' : L | p₀ ∈ B'} :=
            Set.Subset.antisymm hsub_base hall
          have hcnt := hPG.nonflag_secant_count hp₀B₁
          rw [heq, hPG.toIsOneDesign.ncard_linesThrough p₀] at hcnt
          omega
        obtain ⟨B₃, hp₀B₃, hnot⟩ := Set.exists_of_ssubset hsub
        have hB₃B₁ : B₃ ≠ B₁ := fun h ↦ hp₀B₁ (h ▸ hp₀B₃)
        refine ⟨B₃, B₁, hB₃B₁, ?_⟩
        rcases hinter_mem hB₃B₁ with h0 | h1
        · exact h0
        · exfalso
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h1
          obtain ⟨⟨q, hqB₃, hqB₁⟩⟩ := Fintype.card_pos_iff.mp (h1 ▸ Nat.one_pos)
          exact hnot ⟨hp₀B₃, q, hqB₃, hqB₁⟩
      exact ⟨Nat.zero_lt_one, hinter_mem, hex_left, hex_right⟩
    exact ⟨hsp, hqs⟩
  · rintro ⟨hsp, hqs⟩
    have hpl : Configuration.PartialLinear P L := by
      rw [Configuration.partialLinear_iff]
      intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
      by_contra hnot
      push Not at hnot
      obtain ⟨hp, hl⟩ := hnot
      have hplc : 2 ≤ Configuration.pairLineCount L p₁ p₂ := by
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr
          ⟨⟨l₁, h₁₁, h₂₁⟩, ⟨l₂, h₁₂, h₂₂⟩, Subtype.coe_ne_coe.mp hl⟩
      rcases hsp.pair_count_mem hp with h1 | h0 <;> omega
    refine
      { toIsOneDesign := hsp.toIsOneDesign
        t_bounds := ⟨ht1, htr.le, htk.le⟩
        partialLinear := hpl
        nonflag_secant_count := fun {p B} hpB ↦ ?_ }
    have hmul := (nonflag_secant_mul_y_eq hsp hqs Nat.one_pos htk.ne hpB).2.2
    simp only [mul_one, Nat.div_one] at hmul
    have hset : {B' : L | p ∈ B' ∧ ∃ q : P, q ∈ B' ∧ q ∈ B} =
        {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B = 1} := by
      ext B'
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun hpB' ↦ ?_
      have hne : B' ≠ B := fun h ↦ hpB (h ▸ hpB')
      constructor
      · rintro ⟨q, hqB', hqB⟩
        rcases hqs.inter_count_mem hne with h0 | h1
        · exfalso
          rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h0
          exact (Fintype.card_pos_iff.mpr ⟨⟨q, hqB', hqB⟩⟩).ne' h0
        · exact h1
      · intro h1
        rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h1
        obtain ⟨⟨q, hqB', hqB⟩⟩ := Fintype.card_pos_iff.mp (h1 ▸ Nat.one_pos)
        exact ⟨q, hqB', hqB⟩
    rwa [hset]

end PartialGeometryAndGQ

section CasesAndCounterexample

variable {P L : Type*} [Membership P L]

/-- **Lemma `\ref{cases}`**:
Let $\mathcal{D} = (\mathcal{P}, \mathcal{B}, \mathcal{I})$ be a quasi-symmetric
$(v, b, r, k, \lambda_1, 0)$ SPBIBD of type $(k - 1, t)$ with intersection numbers $x = 0$ and
$y > 0$ (where distinct blocks have distinct point sets $y < k$, and $t \ne k$, excluding
$2$-designs as in Section 3). Then $y \le t < k$, and if $y > 1$, then $t > y$ and
$\lambda_1 < t\lambda_1 / y < r$ (with $y \mid t\lambda_1$). -/
theorem cases_spbibd [Finite P] [Finite L] {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 0 < y) (hyk : y < k) (htk : t ≠ k) :
    y ≤ t ∧ t < k ∧ (1 < y → y < t ∧ y ∣ t * lam₁ ∧ lam₁ < t * lam₁ / y ∧ t * lam₁ / y < r) := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  classical
  obtain ⟨hk_pos, hv_pos, hr_pos, hb_ge2, hrb, hlam1⟩ :=
    quasiSymmetric_spbibd_pos_params hD hQS hy htk
  have ht_lt_k : t < k :=
    lt_of_le_of_ne (hD.t_le_k hv_pos hrb) htk
  obtain ⟨B₁, B₂, hne12, hy_cnt⟩ := hQS.exists_inter_eq_right
  have hinter_pos : 0 < Fintype.card {q : P // q ∈ B₁ ∧ q ∈ B₂} := by
    rw [← Nat.card_eq_fintype_card, ← Configuration.blockInterCount_def, hy_cnt]
    exact hy
  obtain ⟨⟨q₀, hq₀1, hq₀2⟩⟩ := Fintype.card_pos_iff.mp hinter_pos
  have hex_p : ∃ p : P, p ∈ B₂ ∧ p ∉ B₁ := by
    by_contra hall
    push Not at hall
    have h_inter_eq : Configuration.blockInterCount P B₁ B₂ = k := by
      rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card,
        ← hD.isTactical.pointCount_eq B₂, Configuration.pointCount, Nat.card_eq_fintype_card]
      exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun x ↦ ⟨x.1, hall x.1 x.2, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hy_cnt] at h_inter_eq
    omega
  obtain ⟨p, hpB₂, hpB₁⟩ := hex_p
  let S_inter : Set P := {q : P | q ∈ B₁ ∧ q ∈ B₂}
  let S_assoc : Set P := {q : P | q ∈ B₁ ∧ q ≠ p ∧ Configuration.pairLineCount L p q = lam₁}
  have hS_inter_card : S_inter.ncard = y := by
    rw [← hy_cnt, Configuration.blockInterCount_def, Nat.card_eq_fintype_card,
      Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun q ↦ ⟨q.1, Set.mem_toFinset.mp q.2⟩, fun q ↦ ⟨q.1, Set.mem_toFinset.mpr q.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS_assoc_card : S_assoc.ncard = t := hD.nonflag_assoc_count hpB₁
  have hsub : S_inter ⊆ S_assoc := by
    intro q ⟨hq1, hq2⟩
    have hqp : q ≠ p := fun h ↦ hpB₁ (h ▸ hq1)
    exact ⟨hq1, hqp, (hD.pairLineCount_eq_lam₁_iff hlam1 hqp.symm).mpr ⟨B₂, hpB₂, hq2⟩⟩
  have hy_le_t : y ≤ t := by
    rw [← hS_inter_card, ← hS_assoc_card]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  refine ⟨hy_le_t, ht_lt_k, fun hy1 ↦ ?_⟩
  have hy_lt_t : y < t := by
    refine lt_of_le_of_ne hy_le_t ?_
    intro hyt
    have heq_set : S_inter = S_assoc :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hS_inter_fin2 : 2 ≤ S_inter.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card', hS_inter_card]; omega
    obtain ⟨p₁, hp₁_in, p₂, hp₂_in, hp12⟩ := Finset.one_lt_card.mp hS_inter_fin2
    rw [Set.mem_toFinset] at hp₁_in hp₂_in
    have hp₁_assoc : p₁ ∈ S_assoc := heq_set ▸ hp₁_in
    have hp₂_assoc : p₂ ∈ S_assoc := heq_set ▸ hp₂_in
    let L_pp₁ : Set L := {B' : L | p ∈ B' ∧ p₁ ∈ B'}
    have hL_pp₁_card : L_pp₁.ncard = lam₁ := by
      rw [← hp₁_assoc.2.2, Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
        Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun B' ↦ ⟨B'.1, Set.mem_toFinset.mp B'.2⟩, fun B' ↦ ⟨B'.1, Set.mem_toFinset.mpr B'.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsub_lines : L_pp₁ ⊆ {B' : L | p₁ ∈ B' ∧ p₂ ∈ B'} := by
      intro B' ⟨hpB', hp₁B'⟩
      have hB'B₁ : B' ≠ B₁ := fun h ↦ hpB₁ (h ▸ hpB')
      have hinter_pos' : 0 < Configuration.blockInterCount P B₁ B' := by
        rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨⟨p₁, hp₁_in.1, hp₁B'⟩⟩
      have hinter_y : Configuration.blockInterCount P B₁ B' = y :=
        (hQS.inter_count_mem hB'B₁.symm).resolve_left (by omega)
      have hsub_B' : {q : P | q ∈ B₁ ∧ q ∈ B'} ⊆ S_assoc := by
        intro q ⟨hq1, hq'⟩
        have hqp : q ≠ p := fun h ↦ hpB₁ (h ▸ hq1)
        exact ⟨hq1, hqp, (hD.pairLineCount_eq_lam₁_iff hlam1 hqp.symm).mpr ⟨B', hpB', hq'⟩⟩
      have hcard_B' : {q : P | q ∈ B₁ ∧ q ∈ B'}.ncard = y := by
        rw [← hinter_y, Configuration.blockInterCount_def, Nat.card_eq_fintype_card,
          Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun q ↦ ⟨q.1, Set.mem_toFinset.mp q.2⟩, fun q ↦ ⟨q.1, Set.mem_toFinset.mpr q.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      have heq_B' : {q : P | q ∈ B₁ ∧ q ∈ B'} = S_assoc :=
        Set.eq_of_subset_of_ncard_le hsub_B' (by omega) (Set.toFinite _)
      have hp₂_in_B' : p₂ ∈ {q : P | q ∈ B₁ ∧ q ∈ B'} := heq_B' ▸ hp₂_assoc
      exact ⟨hp₁B', hp₂_in_B'.2⟩
    have hB₁_not_mem : B₁ ∉ L_pp₁ := fun h ↦ hpB₁ h.1
    have hB₁_mem : B₁ ∈ {B' : L | p₁ ∈ B' ∧ p₂ ∈ B'} := ⟨hp₁_in.1, hp₂_in.1⟩
    have hinsert_sub : insert B₁ L_pp₁ ⊆ {B' : L | p₁ ∈ B' ∧ p₂ ∈ B'} :=
      Set.insert_subset hB₁_mem hsub_lines
    have hle_plc : (insert B₁ L_pp₁).ncard ≤ Configuration.pairLineCount L p₁ p₂ := by
      have hplc_ncard : Configuration.pairLineCount L p₁ p₂ =
          {B' : L | p₁ ∈ B' ∧ p₂ ∈ B'}.ncard := by
        symm
        rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card,
          Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun B' ↦ ⟨B'.1, Set.mem_toFinset.mp B'.2⟩, fun B' ↦ ⟨B'.1, Set.mem_toFinset.mpr B'.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hplc_ncard]
      exact Set.ncard_le_ncard hinsert_sub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hB₁_not_mem (Set.toFinite _), hL_pp₁_card,
      (hD.pairLineCount_eq_lam₁_iff hlam1 hp12).mpr ⟨B₁, hp₁_in.1, hp₂_in.1⟩] at hle_plc
    omega
  obtain ⟨hmul, hdvd, hdiv⟩ := nonflag_secant_mul_y_eq hD hQS hy htk hpB₁
  have hlam_lt : lam₁ < t * lam₁ / y := by
    rw [← hdiv]
    have hlt_mul :
        lam₁ * y < {B' : L | p ∈ B' ∧ Configuration.blockInterCount P B' B₁ = y}.ncard * y := by
      rw [hmul, mul_comm lam₁ y]
      exact Nat.mul_lt_mul_of_pos_right hy_lt_t hlam1
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hdiv_lt_r : t * lam₁ / y < r := by
    obtain ⟨C₁, C₂, _, hC0⟩ := hQS.exists_inter_eq_left
    have hC₁_pos : 0 < Fintype.card {q : P // q ∈ C₁} := by
      rw [← Nat.card_eq_fintype_card, ← Configuration.pointCount, hD.isTactical.pointCount_eq C₁]
      exact hk_pos
    obtain ⟨⟨p₀, hp₀C₁⟩⟩ := Fintype.card_pos_iff.mp hC₁_pos
    have hp₀C₂ : p₀ ∉ C₂ := by
      intro hp₀2
      rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at hC0
      exact (Fintype.card_pos_iff.mpr ⟨⟨p₀, hp₀C₁, hp₀2⟩⟩).ne' hC0
    obtain ⟨_, _, hdiv₀⟩ := nonflag_secant_mul_y_eq hD hQS hy htk hp₀C₂
    rw [← hdiv₀, ← hD.toIsOneDesign.ncard_linesThrough p₀]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    have hsub_c : {B' : L | p₀ ∈ B' ∧ Configuration.blockInterCount P B' C₂ = y} ⊆
        {B' : L | p₀ ∈ B'} := fun _ h ↦ h.1
    rw [Set.ssubset_iff_of_subset hsub_c]
    refine ⟨C₁, hp₀C₁, fun h ↦ ?_⟩
    have hc_eq : Configuration.blockInterCount P C₁ C₂ = y := h.2
    rw [hC0] at hc_eq
    exact hy.ne hc_eq
  exact ⟨hy_lt_t, hdvd, hlam_lt, hdiv_lt_r⟩

/-- **Theorem `\ref{cases2}`**:
For a quasi-symmetric `(v, b, r, k, lam₁, 0)` SPBIBD of type `(k - 1, t)` with intersection numbers
`x = 0` and `y > 1` (with `y < k` and `t ≠ k`, excluding $2$-designs as in Section 3), we have
`k ≥ 4` and `r ≥ 4`. -/
theorem cases2_spbibd [Finite P] [Finite L] {v b r k lam₁ t y : ℕ}
    (hD : IsSPBIBD P L v b r k lam₁ 0 (k - 1) t) (hQS : IsQuasiSymmetricDesign P L 0 y)
    (hy : 1 < y) (hyk : y < k) (htk : t ≠ k) :
    4 ≤ k ∧ 4 ≤ r := by
  obtain ⟨_, htk_lt, hgt1⟩ := cases_spbibd hD hQS (by omega) hyk htk
  obtain ⟨hy_lt_t, _, hlam_lt, hdiv_lt_r⟩ := hgt1 hy
  have hlam2 : 2 ≤ lam₁ := two_le_lam₁_of_two_le_y hD hQS (by omega)
  exact ⟨by omega, by omega⟩

/-- **Counterexample showing `t ≠ k` is necessary for `t < k` in Lemma `\ref{cases}`**:
The affine plane $\mathrm{AG}(2, 2)$ on `Fin 4` (whose blocks are all `6` pairs of points) is a
quasi-symmetric `(4, 6, 3, 2, 1, 0)` SPBIBD of type `(1, 2)` with intersection numbers `x = 0` and
`y = 1 > 0` (`r = 3 < 6 = b`, `y = 1 < 2 = k`), for which `t = 2 = k` (`¬ (t < k)`). -/
theorem agTwoTwo_isQuasiSymmetricSPBIBD :
    let B : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    IsSPBIBD (Fin 4) B 4 6 3 2 1 0 (2 - 1) 2 ∧
      IsQuasiSymmetricDesign (Fin 4) B 0 1 ∧ ¬ (2 < 2) := by
  intro B
  have hbibd : B.IsBIBD 4 2 1 := by
    simpa [B] using Finset.isBIBD_powersetCard_univ (V := Fin 4) (k := 2) (by decide) (by decide)
  have hcfg := hbibd.configurationIsBlockDesign
  have htac : Configuration.IsTactical (Fin 4) B 3 2 := by
    simpa [B, Configuration.replicationNumber_def] using hcfg.isTactical (by decide : 2 ≤ 2)
  have hcardB : Fintype.card B = 6 := by
    rw [Fintype.card_coe]; decide
  have hsp : IsSPBIBD (Fin 4) B 4 6 3 2 1 0 (2 - 1) 2 :=
    { card_points := by simp
      card_lines := by rw [Nat.card_eq_fintype_card, hcardB]
      isTactical := htac
      pair_count_mem := fun {p q} hpq ↦ Or.inl (hcfg.pairLineCount_eq hpq)
      flag_assoc_count := fun {p β} hpβ ↦ by
        rw [Set.ncard_eq_toFinset_card']
        have hset : {q : Fin 4 | q ∈ β ∧ q ≠ p ∧ Configuration.pairLineCount B p q = 1}.toFinset =
            β.1.erase p := by
          ext q
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_blockSubtype_iff,
            Finset.mem_erase]
          refine ⟨fun ⟨hqβ, hqp, _⟩ ↦ ⟨hqp, hqβ⟩, fun ⟨hqp, hqβ⟩ ↦
            ⟨hqβ, hqp, hcfg.pairLineCount_eq hqp.symm⟩⟩
        rw [hset, Finset.card_erase_of_mem hpβ, (Finset.mem_powersetCard.mp β.2).2]
      nonflag_assoc_count := fun {p β} hpβ ↦ by
        rw [Set.ncard_eq_toFinset_card']
        have hset : {q : Fin 4 | q ∈ β ∧ q ≠ p ∧ Configuration.pairLineCount B p q = 1}.toFinset =
            β.1 := by
          ext q
          simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_blockSubtype_iff]
          refine ⟨fun h ↦ h.1, fun hqβ ↦ ?_⟩
          have hqp : q ≠ p := fun h ↦ hpβ (h ▸ hqβ)
          exact ⟨hqβ, hqp, hcfg.pairLineCount_eq hqp.symm⟩
        rw [hset, (Finset.mem_powersetCard.mp β.2).2] }
  have hqs : IsQuasiSymmetricDesign (Fin 4) B 0 1 := by
    refine
      { lt := Nat.zero_lt_one
        inter_count_mem := fun {β₁ β₂} hne ↦ by
          rw [Finset.blockInterCount_blockSubtype_eq_card_inter]
          have hsub : β₁.1 ∩ β₂.1 ⊂ β₁.1 := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_left, fun heq ↦ hne (Subtype.ext ?_)⟩
            have hle : β₁.1 ⊆ β₂.1 := heq ▸ Finset.inter_subset_right
            exact Finset.eq_of_subset_of_card_le hle
              (by rw [(Finset.mem_powersetCard.mp β₁.2).2, (Finset.mem_powersetCard.mp β₂.2).2])
          have hlt2 : #(β₁.1 ∩ β₂.1) < 2 := by
            rw [← (Finset.mem_powersetCard.mp β₁.2).2]
            exact Finset.card_lt_card hsub
          omega
        exists_inter_eq_left := by
          refine ⟨⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, by decide, ?_⟩
          rw [Finset.blockInterCount_blockSubtype_eq_card_inter]; decide
        exists_inter_eq_right := by
          refine ⟨⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, by decide, ?_⟩
          rw [Finset.blockInterCount_blockSubtype_eq_card_inter]; decide }
  exact ⟨hsp, hqs, Nat.lt_irrefl 2⟩

end CasesAndCounterexample

section HyperovalCounterexample

/-- Point carrier `(GF(4))^3` (`64` points) for the hyperoval affine-plane SPBIBD. -/
abbrev HyperovalPoint : Type := GaloisField 2 2 × GaloisField 2 2 × GaloisField 2 2

/-- Block carrier (`24` affine planes in `(GF(4))^3` whose `6` normal directions form a projective
hyperoval in `PG(2, 4)`) witnessing `t = 10 > 6 = r` in Corollary `\ref{tnotr}`. -/
structure HyperovalBlock : Type where
  /-- Projective normal direction (`4` conic directions `(1, a, a^2)` plus `(0, 1, 0)` and
  `(0, 0, 1)`). -/
  dir : GaloisField 2 2 ⊕ Bool
  /-- Affine plane offset scalar in `GF(4)`. -/
  offset : GaloisField 2 2

private def hyperovalBlockEquiv :
    HyperovalBlock ≃ (GaloisField 2 2 ⊕ Bool) × GaloisField 2 2 :=
  ⟨fun B ↦ (B.dir, B.offset), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- `HyperovalBlock` is finite (`6 × 4 = 24` blocks). -/
instance instFiniteHyperovalBlock : Finite HyperovalBlock :=
  Finite.of_equiv _ hyperovalBlockEquiv.symm

/-- Projective hyperoval normal vector in `(GF(4))^3` associated with a direction index. -/
noncomputable def hyperovalNormal : GaloisField 2 2 ⊕ Bool → HyperovalPoint
  | Sum.inl a => (1, a, a ^ 2)
  | Sum.inr false => (0, 1, 0)
  | Sum.inr true => (0, 0, 1)

/-- Bilinear pairing `⟨hyperovalNormal i, p⟩` in `(GF(4))^3`. -/
noncomputable def hyperovalEval (i : GaloisField 2 2 ⊕ Bool) (p : HyperovalPoint) :
    GaloisField 2 2 :=
  (hyperovalNormal i).1 * p.1 + (hyperovalNormal i).2.1 * p.2.1 +
    (hyperovalNormal i).2.2 * p.2.2

/-- Point-block incidence `p ∈ B` on `(HyperovalPoint, HyperovalBlock)`: the affine plane
`⟨hyperovalNormal B.dir, p⟩ = B.offset` in `(GF(4))^3`. -/
@[instance_reducible]
def hyperovalBlockMembership : Membership HyperovalPoint HyperovalBlock where
  mem B p := hyperovalEval B.dir p = B.offset

scoped[Papers.arxiv_2308_09011] attribute [instance] hyperovalBlockMembership

@[scoped simp]
lemma mem_hyperovalBlock_iff {p : HyperovalPoint} {B : HyperovalBlock} :
    p ∈ B ↔ hyperovalEval B.dir p = B.offset := Iff.rfl

private lemma card_gf4 : Nat.card (GaloisField 2 2) = 4 :=
  GaloisField.card 2 (n := 2) (by decide)

private lemma gf4_two_eq_zero : (2 : GaloisField 2 2) = 0 :=
  CharP.cast_eq_zero (GaloisField 2 2) 2

private lemma gf4_pow_four (a : GaloisField 2 2) : a ^ 4 = a := by
  have := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact card_gf4
  simpa only [hcard] using FiniteField.pow_card a

private lemma hyperoval_kernel_trivial {i₁ i₂ i₃ : GaloisField 2 2 ⊕ Bool}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) {p : HyperovalPoint}
    (hp₁ : hyperovalEval i₁ p = 0) (hp₂ : hyperovalEval i₂ p = 0)
    (hp₃ : hyperovalEval i₃ p = 0) : p = (0, 0, 0) := by
  rcases p with ⟨x, y, z⟩
  have h2 := gf4_two_eq_zero
  have hinl_diff : ∀ {a b : GaloisField 2 2}, a ≠ b →
      hyperovalEval (Sum.inl a) (x, y, z) = 0 →
      hyperovalEval (Sum.inl b) (x, y, z) = 0 → y + (a + b) * z = 0 := by
    intro a b hab ha hb
    dsimp only [hyperovalEval, hyperovalNormal] at ha hb
    have hmul : (a - b) * (y + (a + b) * z) = 0 := by linear_combination ha - hb
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)
  have h_three : ∀ {a b c : GaloisField 2 2}, a ≠ b → a ≠ c → b ≠ c →
      hyperovalEval (Sum.inl a) (x, y, z) = 0 →
      hyperovalEval (Sum.inl b) (x, y, z) = 0 →
      hyperovalEval (Sum.inl c) (x, y, z) = 0 → (x, y, z) = (0, 0, 0) := by
    intro a b c hab hac hbc ha hb hc
    have e1 := hinl_diff hab ha hb
    have e2 := hinl_diff hac ha hc
    have hz : z = 0 := (mul_eq_zero.mp (show (b - c) * z = 0 by
      linear_combination e1 - e2)).resolve_left (sub_ne_zero.mpr hbc)
    have hy : y = 0 := by rw [hz] at e1; simpa using e1
    dsimp only [hyperovalEval, hyperovalNormal] at ha
    have hx : x = 0 := by rw [hy, hz] at ha; simpa using ha
    simp [hx, hy, hz]
  have h_two_f : ∀ {a b : GaloisField 2 2}, a ≠ b →
      hyperovalEval (Sum.inl a) (x, y, z) = 0 →
      hyperovalEval (Sum.inl b) (x, y, z) = 0 →
      hyperovalEval (Sum.inr false) (x, y, z) = 0 → (x, y, z) = (0, 0, 0) := by
    intro a b hab ha hb hf
    have e1 := hinl_diff hab ha hb
    have hy : y = 0 := by simpa [hyperovalEval, hyperovalNormal] using hf
    have hab_sum : a + b ≠ 0 := fun hs ↦ hab (sub_eq_zero.mp (by linear_combination hs - b * h2))
    have hz : z = 0 := (mul_eq_zero.mp (by rw [hy, zero_add] at e1; exact e1)).resolve_left hab_sum
    dsimp only [hyperovalEval, hyperovalNormal] at ha
    have hx : x = 0 := by rw [hy, hz] at ha; simpa using ha
    simp [hx, hy, hz]
  have h_two_t : ∀ {a b : GaloisField 2 2}, a ≠ b →
      hyperovalEval (Sum.inl a) (x, y, z) = 0 →
      hyperovalEval (Sum.inl b) (x, y, z) = 0 →
      hyperovalEval (Sum.inr true) (x, y, z) = 0 → (x, y, z) = (0, 0, 0) := by
    intro a b hab ha hb ht
    have e1 := hinl_diff hab ha hb
    have hz : z = 0 := by simpa [hyperovalEval, hyperovalNormal] using ht
    have hy : y = 0 := by rw [hz] at e1; simpa using e1
    dsimp only [hyperovalEval, hyperovalNormal] at ha
    have hx : x = 0 := by rw [hy, hz] at ha; simpa using ha
    simp [hx, hy, hz]
  have h_one : ∀ {a : GaloisField 2 2},
      hyperovalEval (Sum.inl a) (x, y, z) = 0 →
      hyperovalEval (Sum.inr false) (x, y, z) = 0 →
      hyperovalEval (Sum.inr true) (x, y, z) = 0 → (x, y, z) = (0, 0, 0) := by
    intro a ha hf ht
    have hy : y = 0 := by simpa [hyperovalEval, hyperovalNormal] using hf
    have hz : z = 0 := by simpa [hyperovalEval, hyperovalNormal] using ht
    dsimp only [hyperovalEval, hyperovalNormal] at ha
    have hx : x = 0 := by rw [hy, hz] at ha; simpa using ha
    simp [hx, hy, hz]
  have hinj : ∀ {a b : GaloisField 2 2},
      (Sum.inl a : GaloisField 2 2 ⊕ Bool) ≠ Sum.inl b → a ≠ b :=
    fun h hab ↦ h (congrArg Sum.inl hab)
  rcases i₁ with a | (_ | _) <;> rcases i₂ with b | (_ | _) <;> rcases i₃ with c | (_ | _)
  · exact h_three (hinj h12) (hinj h13) (hinj h23) hp₁ hp₂ hp₃
  · exact h_two_f (hinj h12) hp₁ hp₂ hp₃
  · exact h_two_t (hinj h12) hp₁ hp₂ hp₃
  · exact h_two_f (hinj h13) hp₁ hp₃ hp₂
  · exact absurd rfl h23
  · exact h_one hp₁ hp₂ hp₃
  · exact h_two_t (hinj h13) hp₁ hp₃ hp₂
  · exact h_one hp₁ hp₃ hp₂
  · exact absurd rfl h23
  · exact h_two_f (hinj h23) hp₂ hp₃ hp₁
  · exact absurd rfl h13
  · exact h_one hp₂ hp₁ hp₃
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact h_one hp₃ hp₁ hp₂
  · exact absurd rfl h13
  · exact absurd rfl h23
  · exact h_two_t (hinj h23) hp₂ hp₃ hp₁
  · exact h_one hp₂ hp₃ hp₁
  · exact absurd rfl h13
  · exact h_one hp₃ hp₂ hp₁
  · exact absurd rfl h23
  · exact absurd rfl h13
  · exact absurd rfl h12
  · exact absurd rfl h12
  · exact absurd rfl h12

private noncomputable def hyperovalTripleEquiv {i₁ i₂ i₃ : GaloisField 2 2 ⊕ Bool}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    HyperovalPoint ≃ GaloisField 2 2 × GaloisField 2 2 × GaloisField 2 2 := by
  refine Equiv.ofBijective (fun p ↦ (hyperovalEval i₁ p, hyperovalEval i₂ p, hyperovalEval i₃ p))
    (Finite.injective_iff_bijective.mp fun p q hpq ↦ ?_)
  have hsub : ∀ i, hyperovalEval i (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2) =
      hyperovalEval i p - hyperovalEval i q := fun i ↦ by
    dsimp only [hyperovalEval]; ring
  have hd := hyperoval_kernel_trivial h12 h13 h23
    (by rw [hsub, sub_eq_zero]; exact congrArg Prod.fst hpq)
    (by rw [hsub, sub_eq_zero]; exact congrArg (Prod.fst ∘ Prod.snd) hpq)
    (by rw [hsub, sub_eq_zero]; exact congrArg (Prod.snd ∘ Prod.snd) hpq)
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst hd))
    (Prod.ext (sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) hd))
      (sub_eq_zero.mp (congrArg (Prod.snd ∘ Prod.snd) hd)))

private lemma exists_third_dir (i₁ i₂ : GaloisField 2 2 ⊕ Bool) :
    ∃ i₃ : GaloisField 2 2 ⊕ Bool, i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
  by_cases h0 : i₁ ≠ Sum.inl 0 ∧ i₂ ≠ Sum.inl 0
  · exact ⟨Sum.inl 0, h0⟩
  · by_cases h1 : i₁ ≠ Sum.inl 1 ∧ i₂ ≠ Sum.inl 1
    · exact ⟨Sum.inl 1, h1⟩
    · have h01 : (Sum.inl 0 : GaloisField 2 2 ⊕ Bool) ≠ Sum.inl 1 :=
        fun h ↦ zero_ne_one (Sum.inl.inj h)
      refine ⟨Sum.inr false, fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;>
          push Not at h h'
        · exact h01 (h.symm.trans h')
        · exact Sum.inl_ne_inr (h.symm.trans heq)
        · exact Sum.inl_ne_inr (h'.symm.trans heq)
        · exact h01 (h.symm.trans h')
      · rcases not_and_or.mp h0 with h | h <;> rcases not_and_or.mp h1 with h' | h' <;>
          push Not at h h'
        · exact h01 (h.symm.trans h')
        · exact Sum.inl_ne_inr (h'.symm.trans heq)
        · exact Sum.inl_ne_inr (h.symm.trans heq)
        · exact h01 (h.symm.trans h')

private lemma exists_second_root {d : HyperovalPoint} (hd : d ≠ (0, 0, 0))
    {i₁ : GaloisField 2 2 ⊕ Bool} (h₁ : hyperovalEval i₁ d = 0) :
    ∃ i₂ : GaloisField 2 2 ⊕ Bool, i₂ ≠ i₁ ∧ hyperovalEval i₂ d = 0 := by
  rcases d with ⟨x, y, z⟩
  have h2 := gf4_two_eq_zero
  rcases i₁ with a | (_ | _)
  · by_cases hy : y = 0
    · exact ⟨Sum.inr false, Sum.inr_ne_inl, by simp [hyperovalEval, hyperovalNormal, hy]⟩
    · by_cases hz : z = 0
      · exact ⟨Sum.inr true, Sum.inr_ne_inl, by simp [hyperovalEval, hyperovalNormal, hz]⟩
      · refine ⟨Sum.inl (a + y * z⁻¹), fun h ↦ ?_, ?_⟩
        · exact mul_ne_zero hy (inv_ne_zero hz) (add_eq_left.mp (Sum.inl.inj h))
        · dsimp only [hyperovalEval, hyperovalNormal] at h₁ ⊢
          have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
          rw [show (a + y * z⁻¹) ^ 2 * z = a ^ 2 * z + 2 * a * y * (z * z⁻¹) +
            y ^ 2 * z⁻¹ * (z * z⁻¹) by ring, hzz]
          linear_combination h₁ + (a * y + y ^ 2 * z⁻¹) * h2
  · have hy : y = 0 := by simpa [hyperovalEval, hyperovalNormal] using h₁
    by_cases hz : z = 0
    · exact ⟨Sum.inr true, fun h ↦ Bool.false_ne_true (Sum.inr.inj h).symm,
        by simp [hyperovalEval, hyperovalNormal, hz]⟩
    · refine ⟨Sum.inl ((x * z⁻¹) ^ 2), Sum.inl_ne_inr, ?_⟩
      dsimp only [hyperovalEval, hyperovalNormal]
      have h4 : ((x * z⁻¹) ^ 2) ^ 2 = x * z⁻¹ := by rw [← pow_mul, gf4_pow_four]
      rw [hy, mul_zero, h4, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      linear_combination x * h2
  · have hz : z = 0 := by simpa [hyperovalEval, hyperovalNormal] using h₁
    by_cases hy : y = 0
    · exact ⟨Sum.inr false, fun h ↦ Bool.false_ne_true (Sum.inr.inj h),
        by simp [hyperovalEval, hyperovalNormal, hy]⟩
    · refine ⟨Sum.inl (x * y⁻¹), Sum.inl_ne_inr, ?_⟩
      dsimp only [hyperovalEval, hyperovalNormal]
      rw [hz, mul_zero, mul_assoc, inv_mul_cancel₀ hy, mul_one]
      linear_combination x * h2

/-- **Counterexample for Corollary `\ref{tnotr}` (`y > lam₁` case)**: the `24` affine planes in
`(GF(4))^3` whose `6` normal directions form a projective hyperoval in `PG(2, 4)` form a
quasi-symmetric `(64, 24, 6, 16, 2, 0)` SPBIBD of type `(16 - 1, 10)` with intersection numbers
`x = 0` and `y = 4` (`0 < y`, `y < k`, `t ≠ k`, `r < b`) for which `t = 10` and `r = 6`, so
`¬ (t < r)`. -/
theorem hyperovalAffinePlanes_isQuasiSymmetricSPBIBD :
    IsSPBIBD HyperovalPoint HyperovalBlock 64 24 6 16 2 0 (16 - 1) 10 ∧
      IsQuasiSymmetricDesign HyperovalPoint HyperovalBlock 0 4 ∧
      ¬ (10 < 6) := by
  classical
  have := Fintype.ofFinite (GaloisField 2 2)
  have := Fintype.ofFinite HyperovalBlock
  have hcardK : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact card_gf4
  have hcardDir : Fintype.card (GaloisField 2 2 ⊕ Bool) = 6 := by
    rw [Fintype.card_sum, hcardK]; rfl
  have hcardP : Nat.card HyperovalPoint = 64 := by
    rw [HyperovalPoint, Nat.card_prod, Nat.card_prod, card_gf4]
  have hcardL : Nat.card HyperovalBlock = 24 := by
    rw [Nat.card_congr hyperovalBlockEquiv, Nat.card_prod, Nat.card_eq_fintype_card, hcardDir,
      card_gf4]
  have hline_deg : ∀ p : HyperovalPoint, Configuration.lineCount HyperovalBlock p = 6 := by
    intro p
    rw [Configuration.lineCount, ← hcardDir, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      ⟨fun B ↦ B.1.dir, fun i ↦ ⟨⟨i, hyperovalEval i p⟩, mem_hyperovalBlock_iff.mpr rfl⟩,
        fun ⟨⟨i, c⟩, h⟩ ↦ Subtype.ext (by
          have hc := mem_hyperovalBlock_iff.mp h; dsimp only at hc; subst hc; rfl),
        fun _ ↦ rfl⟩
  have hpt_deg : ∀ B : HyperovalBlock, Configuration.pointCount HyperovalPoint B = 16 := by
    intro B
    obtain ⟨i₂, h12, _⟩ := exists_third_dir B.dir B.dir
    obtain ⟨i₃, h13, h23⟩ := exists_third_dir B.dir i₂
    let e := hyperovalTripleEquiv h12 h13 h23
    have he1 : ∀ p, (e p).1 = hyperovalEval B.dir p := fun _ ↦ rfl
    rw [Configuration.pointCount]
    have hcard16 : Nat.card (GaloisField 2 2 × GaloisField 2 2) = 16 := by
      rw [Nat.card_prod, card_gf4]
    rw [← hcard16]
    exact Nat.card_congr
      ⟨fun p ↦ (e p).2, fun uv ↦ ⟨e.symm (B.offset, uv), mem_hyperovalBlock_iff.mpr (by
        rw [← he1, e.apply_symm_apply])⟩,
        fun ⟨p, hp⟩ ↦ Subtype.ext (by
          have hp' := mem_hyperovalBlock_iff.mp hp
          apply e.injective; rw [e.apply_symm_apply]; exact Prod.ext (by rw [he1, hp']) rfl),
        fun uv ↦ by simp only [e.apply_symm_apply]⟩
  have hinter_ne_dir : ∀ {B₁ B₂ : HyperovalBlock}, B₁.dir ≠ B₂.dir →
      Configuration.blockInterCount HyperovalPoint B₁ B₂ = 4 := by
    intro B₁ B₂ h12
    obtain ⟨i₃, h13, h23⟩ := exists_third_dir B₁.dir B₂.dir
    let e := hyperovalTripleEquiv h12 h13 h23
    have he1 : ∀ p, (e p).1 = hyperovalEval B₁.dir p := fun _ ↦ rfl
    have he2 : ∀ p, (e p).2.1 = hyperovalEval B₂.dir p := fun _ ↦ rfl
    rw [Configuration.blockInterCount_def, ← card_gf4]
    exact Nat.card_congr
      ⟨fun p ↦ (e p).2.2, fun w ↦ ⟨e.symm (B₁.offset, B₂.offset, w),
        ⟨mem_hyperovalBlock_iff.mpr (by rw [← he1, e.apply_symm_apply]),
          mem_hyperovalBlock_iff.mpr (by rw [← he2, e.apply_symm_apply])⟩⟩,
        fun ⟨p, hp₁, hp₂⟩ ↦ Subtype.ext (by
          have hp₁' := mem_hyperovalBlock_iff.mp hp₁
          have hp₂' := mem_hyperovalBlock_iff.mp hp₂
          apply e.injective; rw [e.apply_symm_apply]
          exact Prod.ext (by rw [he1, hp₁']) (Prod.ext (by rw [he2, hp₂']) rfl)),
        fun w ↦ by simp only [e.apply_symm_apply]⟩
  have hinter_eq_dir : ∀ {B₁ B₂ : HyperovalBlock}, B₁ ≠ B₂ → B₁.dir = B₂.dir →
      Configuration.blockInterCount HyperovalPoint B₁ B₂ = 0 := by
    intro B₁ B₂ hne hdir
    rw [Configuration.blockInterCount_def]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨p, hp₁, hp₂⟩ ↦ hne ?_⟩)
    have hp₁' := mem_hyperovalBlock_iff.mp hp₁
    have hp₂' := mem_hyperovalBlock_iff.mp hp₂
    cases B₁; cases B₂; dsimp only at hdir hp₁' hp₂'
    subst hdir
    have hoff := hp₁'.symm.trans hp₂'
    subst hoff; rfl
  have hpair_iff : ∀ {p q : HyperovalPoint}, p ≠ q →
      (Configuration.pairLineCount HyperovalBlock p q = 2 ∨
        Configuration.pairLineCount HyperovalBlock p q = 0) ∧
      (Configuration.pairLineCount HyperovalBlock p q = 2 ↔
        ∃ B : HyperovalBlock, p ∈ B ∧ q ∈ B) := by
    intro p q hpq
    let d : HyperovalPoint := (p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2)
    have hd_ne : d ≠ (0, 0, 0) := fun hd0 ↦ hpq (Prod.ext
      (sub_eq_zero.mp (congrArg Prod.fst hd0))
      (Prod.ext (sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) hd0))
        (sub_eq_zero.mp (congrArg (Prod.snd ∘ Prod.snd) hd0))))
    have hsub : ∀ i, hyperovalEval i d = hyperovalEval i p - hyperovalEval i q := fun i ↦ by
      dsimp only [hyperovalEval, d]; ring
    let S := Finset.univ.filter fun i : GaloisField 2 2 ⊕ Bool ↦ hyperovalEval i d = 0
    have hcard_eq : Configuration.pairLineCount HyperovalBlock p q = S.card := by
      rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun B ↦ ⟨B.1.dir, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
          fun i ↦ ⟨⟨i.1, hyperovalEval i.1 p⟩, mem_hyperovalBlock_iff.mpr rfl,
            mem_hyperovalBlock_iff.mpr ?_⟩,
          fun ⟨⟨i, c⟩, hp, _⟩ ↦ Subtype.ext (by
            have hpc := mem_hyperovalBlock_iff.mp hp; dsimp only at hpc; subst hpc; rfl),
          fun _ ↦ rfl⟩
      · rw [hsub, sub_eq_zero]
        exact (mem_hyperovalBlock_iff.mp B.2.1).trans (mem_hyperovalBlock_iff.mp B.2.2).symm
      · dsimp only
        have hi0 := (Finset.mem_filter.mp i.2).2
        rw [hsub, sub_eq_zero] at hi0; exact hi0.symm
    have hle2 : S.card ≤ 2 := by
      by_contra hgt
      obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h13, h23⟩ :=
        Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
      exact hd_ne (hyperoval_kernel_trivial h12 h13 h23
        (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₃).2)
    have hne1 : S.card ≠ 1 := by
      intro h1
      obtain ⟨i₁, hS⟩ := Finset.card_eq_one.mp h1
      have hi₁ : i₁ ∈ S := hS ▸ Finset.mem_singleton_self i₁
      obtain ⟨i₂, hne21, hi₂0⟩ := exists_second_root hd_ne (Finset.mem_filter.mp hi₁).2
      have hi₂ : i₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂0⟩
      rw [hS, Finset.mem_singleton] at hi₂
      exact hne21 hi₂
    have hor : S.card = 2 ∨ S.card = 0 := by omega
    rw [hcard_eq]
    refine ⟨hor, ⟨fun h2 ↦ ?_, fun ⟨B, hpB, hqB⟩ ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hi0 := (Finset.mem_filter.mp hi).2
      rw [hsub, sub_eq_zero] at hi0
      exact ⟨⟨i, hyperovalEval i p⟩, mem_hyperovalBlock_iff.mpr rfl,
        mem_hyperovalBlock_iff.mpr hi0.symm⟩
    · have hi : B.dir ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hsub, sub_eq_zero]
        exact (mem_hyperovalBlock_iff.mp hpB).trans (mem_hyperovalBlock_iff.mp hqB).symm⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨B.dir, hi⟩
      omega
  have htac : Configuration.IsTactical HyperovalPoint HyperovalBlock 6 16 :=
    Configuration.isTactical_iff.mpr
      ⟨⟨fun _ ↦ inferInstance, hline_deg⟩, ⟨fun _ ↦ inferInstance, hpt_deg⟩⟩
  have hone : IsOneDesign HyperovalPoint HyperovalBlock 64 24 6 16 :=
    ⟨hcardP, hcardL, htac⟩
  have hsp : IsSPBIBD HyperovalPoint HyperovalBlock 64 24 6 16 2 0 (16 - 1) 10 :=
    { toIsOneDesign := hone
      pair_count_mem := fun hpq ↦ (hpair_iff hpq).1
      flag_assoc_count := fun {p B} hpB ↦ by
        have hset : {q : HyperovalPoint | q ∈ B ∧ q ≠ p ∧
            Configuration.pairLineCount HyperovalBlock p q = 2} =
            {q : HyperovalPoint | q ∈ B} \ {p} := by
          ext q
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
          refine ⟨fun ⟨hqB, hqp, _⟩ ↦ ⟨hqB, hqp⟩, fun ⟨hqB, hqp⟩ ↦
            ⟨hqB, hqp, (hpair_iff (Ne.symm hqp)).2.mpr ⟨B, hpB, hqB⟩⟩⟩
        rw [hset, Set.ncard_sdiff_singleton_of_mem hpB, hone.ncard_pointsOn B]
      nonflag_assoc_count := fun {p B} hpB ↦ by
        let PB := Finset.univ.filter fun q : HyperovalPoint ↦ q ∈ B
        let T := Finset.univ.filter fun q : HyperovalPoint ↦
          q ∈ B ∧ q ≠ p ∧ Configuration.pairLineCount HyperovalBlock p q = 2
        let Lp := Finset.univ.filter fun B' : HyperovalBlock ↦ p ∈ B' ∧ B'.dir ≠ B.dir
        have hT_ncard : {q : HyperovalPoint | q ∈ B ∧ q ≠ p ∧
            Configuration.pairLineCount HyperovalBlock p q = 2}.ncard = T.card := by
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext q; simp [T]
        have hLp_card : Lp.card = 5 := by
          have heq : Lp = (Finset.univ.erase B.dir).image
              (fun i ↦ (⟨i, hyperovalEval i p⟩ : HyperovalBlock)) := by
            ext ⟨i, c⟩
            simp only [Lp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_erase, mem_hyperovalBlock_iff]
            refine ⟨fun ⟨hpc, hne⟩ ↦ ⟨i, ⟨hne, trivial⟩, by subst hpc; rfl⟩, ?_⟩
            rintro ⟨j, ⟨hne, _⟩, hmk⟩
            cases hmk; exact ⟨rfl, hne⟩
          rw [heq, Finset.card_image_of_injective _ (fun i j h ↦ by cases h; rfl),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardDir]
        have hsum_Lp : (∑ B' ∈ Lp, ∑ q ∈ PB, if q ∈ B' then (1 : ℕ) else 0) = 20 := by
          have hinner : ∀ B' ∈ Lp, (∑ q ∈ PB, if q ∈ B' then (1 : ℕ) else 0) = 4 := by
            intro B' hB'
            have hdir_ne : B.dir ≠ B'.dir := (Finset.mem_filter.mp hB').2.2.symm
            rw [← Finset.card_filter]
            have h4 := hinter_ne_dir hdir_ne
            rw [Configuration.blockInterCount_def, Nat.card_eq_fintype_card] at h4
            rw [← h4, ← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun q ↦ ⟨q.1, (Finset.mem_filter.mp (Finset.mem_filter.mp q.2).1).2,
                  (Finset.mem_filter.mp q.2).2⟩,
                fun q ↦ ⟨q.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2.1⟩, q.2.2⟩⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hLp_card]
        have hsum_PB : (∑ q ∈ PB, ∑ B' ∈ Lp, if q ∈ B' then (1 : ℕ) else 0) = 2 * T.card := by
          have hinner : ∀ q ∈ PB, (∑ B' ∈ Lp, if q ∈ B' then (1 : ℕ) else 0) =
              if q ∈ T then 2 else 0 := by
            intro q hq
            have hqB : q ∈ B := (Finset.mem_filter.mp hq).2
            have hqp : q ≠ p := fun h ↦ hpB (h ▸ hqB)
            rw [← Finset.card_filter]
            have hcnt : #(Lp.filter (q ∈ ·)) = Configuration.pairLineCount HyperovalBlock p q := by
              rw [Configuration.pairLineCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
              refine Fintype.card_congr
                ⟨fun B' ↦ ⟨B'.1, (Finset.mem_filter.mp (Finset.mem_filter.mp B'.2).1).2.1,
                    (Finset.mem_filter.mp B'.2).2⟩,
                  fun B' ↦ ⟨B'.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, B'.2.1, fun hd ↦ hpB ?_⟩, B'.2.2⟩⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩
              have h1 := mem_hyperovalBlock_iff.mp B'.2.1
              have h2 := mem_hyperovalBlock_iff.mp B'.2.2
              have h3 := mem_hyperovalBlock_iff.mp hqB
              exact mem_hyperovalBlock_iff.mpr (by rw [← hd, h1, ← h2, hd, h3])
            rw [hcnt]
            by_cases hqT : q ∈ T
            · simp only [hqT, ↓reduceIte]; exact (Finset.mem_filter.mp hqT).2.2.2
            · simp only [hqT, ↓reduceIte]
              rcases (hpair_iff hqp.symm).1 with h2 | h0
              · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB, hqp, h2⟩) hqT
              · exact h0
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
          have hfilt : PB.filter (· ∈ T) = T := by
            ext q; simp only [PB, T, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [hfilt, Finset.sum_const, smul_eq_mul, mul_comm]
        rw [Finset.sum_comm] at hsum_Lp
        rw [hT_ncard]; omega }
  have hqs : IsQuasiSymmetricDesign HyperovalPoint HyperovalBlock 0 4 :=
    { lt := by decide
      inter_count_mem := fun {B₁ B₂} hne ↦ by
        by_cases hdir : B₁.dir = B₂.dir
        · exact Or.inl (hinter_eq_dir hne hdir)
        · exact Or.inr (hinter_ne_dir hdir)
      exists_inter_eq_left := by
        refine ⟨⟨Sum.inr false, 0⟩, ⟨Sum.inr false, 1⟩,
          fun h ↦ zero_ne_one (congrArg HyperovalBlock.offset h), ?_⟩
        exact hinter_eq_dir (fun h ↦ zero_ne_one (congrArg HyperovalBlock.offset h)) rfl
      exists_inter_eq_right := by
        refine ⟨⟨Sum.inr false, 0⟩, ⟨Sum.inr true, 0⟩,
          fun h ↦ Bool.false_ne_true (Sum.inr.inj (congrArg HyperovalBlock.dir h)), ?_⟩
        exact hinter_ne_dir (fun h ↦ Bool.false_ne_true (Sum.inr.inj h)) }
  exact ⟨hsp, hqs, by decide⟩

end HyperovalCounterexample

end Papers.arxiv_2308_09011
