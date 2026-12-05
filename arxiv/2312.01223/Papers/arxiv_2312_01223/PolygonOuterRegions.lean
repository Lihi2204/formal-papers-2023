module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.PolygonRegions

/-!
# Outer Regions and Boundary Curves for the Polygon Construction

Formalizes the outer region $\mathbf{O}$, the boundary curves $\overleftrightarrow{C_2}$ and
$\overleftrightarrow{C_{n-2}}$, the partition into $\mathbf{O}_{UL}, \mathbf{O}_{UR},
\mathbf{O}_{DL}, \mathbf{O}_{DR}, \mathbf{O}_{L}, \mathbf{O}_{R}$ (`main.tex:1057-1099`), and
shared slope/height helpers for `prop:outer`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section OuterRegions

/-- Lower boundary piecewise-linear curve $\overleftrightarrow{C_2}$ (`main.tex:1057`)
consisting of $\mathsf{ray}(p_2^2, p_2^1)$, segment $p_2^2 p_2^{n-3}$, and
$\mathsf{ray}(p_2^{n-3}, p_2^{n-2})$. -/
noncomputable def gonLowerY {n : ℕ} (cfg : GonConfig n) (x : ℝ) : ℝ :=
  have hn := cfg.hn
  let c := cfg.cap_open_down.choose
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cₙ := c ⟨n - 3, by omega⟩
  if x ≤ c₁ 0 then c₁ 1 + planarSlope c₀ c₁ * (x - c₁ 0)
  else if x ≤ cₘ 0 then c₁ 1 + planarSlope c₁ cₘ * (x - c₁ 0)
  else cₘ 1 + planarSlope cₘ cₙ * (x - cₘ 0)

theorem gonLowerY_def {n : ℕ} (cfg : GonConfig n) (x : ℝ) :
    gonLowerY cfg x =
      have hn := cfg.hn
      let c := cfg.cap_open_down.choose
      let c₀ := c ⟨0, by omega⟩
      let c₁ := c ⟨1, by omega⟩
      let cₘ := c ⟨n - 4, by omega⟩
      let cₙ := c ⟨n - 3, by omega⟩
      if x ≤ c₁ 0 then c₁ 1 + planarSlope c₀ c₁ * (x - c₁ 0)
      else if x ≤ cₘ 0 then c₁ 1 + planarSlope c₁ cₘ * (x - c₁ 0)
      else cₘ 1 + planarSlope cₘ cₙ * (x - cₘ 0) := by
  rfl

/-- Upper boundary piecewise-linear curve $\overleftrightarrow{C_{n-2}}$ (`main.tex:1057`)
consisting of $\mathsf{ray}(p_{n-2}^2, p_{n-2}^1)$, segment $p_{n-2}^2 p_{n-2}^{n-3}$, and
$\mathsf{ray}(p_{n-2}^{n-3}, p_{n-2}^{n-2})$. -/
noncomputable def gonUpperY {n : ℕ} (cfg : GonConfig n) (x : ℝ) : ℝ :=
  have hn := cfg.hn
  let d := cfg.cup_open_up.choose
  let d₀ := d ⟨0, by omega⟩
  let d₁ := d ⟨1, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dₙ := d ⟨n - 3, by omega⟩
  if x ≤ d₁ 0 then d₁ 1 + planarSlope d₀ d₁ * (x - d₁ 0)
  else if x ≤ dₘ 0 then d₁ 1 + planarSlope d₁ dₘ * (x - d₁ 0)
  else dₘ 1 + planarSlope dₘ dₙ * (x - dₘ 0)

theorem gonUpperY_def {n : ℕ} (cfg : GonConfig n) (x : ℝ) :
    gonUpperY cfg x =
      have hn := cfg.hn
      let d := cfg.cup_open_up.choose
      let d₀ := d ⟨0, by omega⟩
      let d₁ := d ⟨1, by omega⟩
      let dₘ := d ⟨n - 4, by omega⟩
      let dₙ := d ⟨n - 3, by omega⟩
      if x ≤ d₁ 0 then d₁ 1 + planarSlope d₀ d₁ * (x - d₁ 0)
      else if x ≤ dₘ 0 then d₁ 1 + planarSlope d₁ dₘ * (x - d₁ 0)
      else dₘ 1 + planarSlope dₘ dₙ * (x - dₘ 0) := by
  rfl

/-- The outer region $\mathbf{O}$ of points outside all interior disks and all tubes
(`main.tex:1057`). -/
noncomputable def gonOuter {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (gonDisksUnion cfg ∪ gonTubesUnion cfg)ᶜ

theorem gonOuter_def {n : ℕ} (cfg : GonConfig n) :
    gonOuter cfg = (gonDisksUnion cfg ∪ gonTubesUnion cfg)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_gonOuter_iff {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonOuter cfg ↔ q ∉ gonDisksUnion cfg ∧ q ∉ gonTubesUnion cfg := by
  simp only [gonOuter_def, Set.mem_compl_iff, Set.mem_union, not_or]

/-- Lower outer region $\mathbf{O}_{DL} \cup \mathbf{O}_{DR}$ (`main.tex:1057, 1105`). -/
noncomputable def gonOuterLower {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ gonOuter cfg | z 1 < gonLowerY cfg (z 0)}

@[simp, grind =]
theorem mem_gonOuterLower_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterLower cfg ↔ z ∈ gonOuter cfg ∧ z 1 < gonLowerY cfg (z 0) :=
  Iff.rfl

/-- Upper outer region $\mathbf{O}_{UL} \cup \mathbf{O}_{UR}$ (`main.tex:1057, 1105`). -/
noncomputable def gonOuterUpper {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ gonOuter cfg | gonUpperY cfg (z 0) < z 1}

@[simp, grind =]
theorem mem_gonOuterUpper_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterUpper cfg ↔ z ∈ gonOuter cfg ∧ gonUpperY cfg (z 0) < z 1 :=
  Iff.rfl

/-- Middle outer region $\mathbf{O}_{L} \cup \mathbf{O}_{R}$ (`main.tex:1057, 1105`). -/
noncomputable def gonOuterMiddle {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ gonOuter cfg | gonLowerY cfg (z 0) < z 1 ∧ z 1 < gonUpperY cfg (z 0)}

@[simp, grind =]
theorem mem_gonOuterMiddle_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterMiddle cfg ↔
      z ∈ gonOuter cfg ∧ gonLowerY cfg (z 0) < z 1 ∧ z 1 < gonUpperY cfg (z 0) :=
  Iff.rfl

/-- Lower-left outer region $\mathbf{O}_{DL}$ (`main.tex:1058, Fig. 6`). -/
noncomputable def gonOuterDL {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  have hn := cfg.hn
  let p₁ := gonCenter (n := n) ⟨0, by omega⟩
  let c := cfg.cap_open_down.choose
  let cR := c ⟨n - 3, by omega⟩
  {z ∈ gonOuterLower cfg | z 0 ≤ p₁ 0 ∨ StrictAboveLine p₁ cR z}

theorem mem_gonOuterDL_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterDL cfg ↔
      have hn := cfg.hn
      let p₁ := gonCenter (n := n) ⟨0, by omega⟩
      let c := cfg.cap_open_down.choose
      let cR := c ⟨n - 3, by omega⟩
      z ∈ gonOuterLower cfg ∧ (z 0 ≤ p₁ 0 ∨ StrictAboveLine p₁ cR z) :=
  Iff.rfl

/-- Lower-right outer region $\mathbf{O}_{DR}$ (`main.tex:1058, Fig. 6`). -/
noncomputable def gonOuterDR {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gonOuterLower cfg \ gonOuterDL cfg

theorem mem_gonOuterDR_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterDR cfg ↔ z ∈ gonOuterLower cfg ∧ z ∉ gonOuterDL cfg :=
  Iff.rfl

/-- Upper-left outer region $\mathbf{O}_{UL}$ (`main.tex:1058, Fig. 6`). -/
noncomputable def gonOuterUL {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  have hn := cfg.hn
  let pn := gonCenter (n := n) ⟨n - 2, by omega⟩
  let d := cfg.cup_open_up.choose
  let dL := d ⟨0, by omega⟩
  {z ∈ gonOuterUpper cfg | z 0 ≤ pn 0 ∨ StrictAboveLine dL pn z}

theorem mem_gonOuterUL_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterUL cfg ↔
      have hn := cfg.hn
      let pn := gonCenter (n := n) ⟨n - 2, by omega⟩
      let d := cfg.cup_open_up.choose
      let dL := d ⟨0, by omega⟩
      z ∈ gonOuterUpper cfg ∧ (z 0 ≤ pn 0 ∨ StrictAboveLine dL pn z) :=
  Iff.rfl

/-- Upper-right outer region $\mathbf{O}_{UR}$ (`main.tex:1058, Fig. 6`). -/
noncomputable def gonOuterUR {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gonOuterUpper cfg \ gonOuterUL cfg

theorem mem_gonOuterUR_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterUR cfg ↔ z ∈ gonOuterUpper cfg ∧ z ∉ gonOuterUL cfg :=
  Iff.rfl

/-- Middle-left outer region $\mathbf{O}_{L}$ (`main.tex:1058, Fig. 6`): outer middle points
lying left of the chain of centers `gonCenter 1, ..., gonCenter (n - 3)` (below/above the
piecewise center curve, i.e., `z 0 ≤ k + 1 + sqrt(...)` — specifically `z 0 < gonLowerCenter...`
captured by the left half-plane of `gonCenter ⟨1, _⟩` through `gonCenter ⟨n - 3, _⟩`). -/
noncomputable def gonOuterL {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  have hn := cfg.hn
  {z ∈ gonOuterMiddle cfg |
    StrictAboveLine (gonCenter (n := n) ⟨1, by omega⟩)
      (gonCenter (n := n) ⟨n - 3, by omega⟩) z}

theorem mem_gonOuterL_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterL cfg ↔
      have hn := cfg.hn
      z ∈ gonOuterMiddle cfg ∧
        StrictAboveLine (gonCenter (n := n) ⟨1, by omega⟩)
          (gonCenter (n := n) ⟨n - 3, by omega⟩) z :=
  Iff.rfl

/-- Middle-right outer region $\mathbf{O}_{R}$ (`main.tex:1058, Fig. 6`). -/
noncomputable def gonOuterR {n : ℕ} (cfg : GonConfig n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gonOuterMiddle cfg \ gonOuterL cfg

theorem mem_gonOuterR_iff {n : ℕ} (cfg : GonConfig n) {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gonOuterR cfg ↔ z ∈ gonOuterMiddle cfg ∧ z ∉ gonOuterL cfg :=
  Iff.rfl

/-- Membership in a block implies membership in `cfg.blocksUnion`. -/
theorem mem_blocksUnion_of_block {n : ℕ} (cfg : GonConfig n) {k : Fin (n - 1)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cfg.blocks k) : x ∈ cfg.blocksUnion :=
  (mem_blocksUnion_iff cfg).mpr ⟨k, hx⟩

/-- Tight `cfg.delta` coordinate error bounds for points in `cfg.blocks i`. -/
theorem block_coord_bounds_delta {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cfg.blocks i) :
    |x 0 - ((i.1 : ℝ) + 1)| < cfg.delta ∧ |x 1 - ((i.1 : ℝ) + 1) ^ 2| < cfg.delta := by
  have hdist := cfg.in_ball i x hx
  have hle : ∀ j : Fin 2, |x j - gonCenter (n := n) i j| ≤ dist x (gonCenter i) := fun j ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
    fin_cases j
    exacts [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))]
  have h0 := lt_of_le_of_lt (hle 0) hdist
  have h1 := lt_of_le_of_lt (hle 1) hdist
  simp only [gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one] at h0 h1
  exact ⟨h0, h1⟩

/-- For every `x : ℝ`, `gonLowerY cfg x < 4 + 2 * cfg.delta`. -/
theorem gonLowerY_lt_bound {n : ℕ} (cfg : GonConfig n) (x : ℝ) :
    gonLowerY cfg x < 4 + 2 * cfg.delta := by
  have hn := cfg.hn
  let c := cfg.cap_open_down.choose
  have hc := cfg.cap_open_down.choose_spec
  let c₀ := c ⟨0, by omega⟩
  let c₁ := c ⟨1, by omega⟩
  let cₘ := c ⟨n - 4, by omega⟩
  let cₙ := c ⟨n - 3, by omega⟩
  have hmem : ∀ k : Fin (n - 2), c k ∈ cfg.blocks ⟨1, by omega⟩ := fun k ↦ by
    have h := Set.mem_range_self (f := c) k
    rwa [hc.1, Finset.mem_coe] at h
  have hcb : ∀ k : Fin (n - 2), |c k 0 - 2| < cfg.delta ∧ |c k 1 - 4| < cfg.delta := fun k ↦ by
    have hb := block_coord_bounds_delta cfg ⟨1, by omega⟩ (hmem k)
    dsimp only at hb; norm_num at hb; exact hb
  have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
    have h1 := mul_lt_mul_of_pos_left (eps_lt_quarter cfg)
      (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
    linarith only [h1, cfg.hdelta_pos]
  rw [gonLowerY_def]
  dsimp only
  split_ifs with hx1 hx2
  · have hslp_pos : 0 < planarSlope c₀ c₁ := hc.2.2.1
    have hmul : planarSlope c₀ c₁ * (x - c₁ 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hslp_pos.le (sub_nonpos.mpr hx1)
    have hc1 := (abs_lt.mp (hcb ⟨1, by omega⟩).2).2
    linarith only [hmul, hc1, cfg.hdelta_pos]
  · have hne : c₁ ≠ cₘ := fun h ↦ by
      have hx0 : x ≤ c₁ 0 := by rw [h]; exact hx2
      exact hx1 hx0
    have hslp := (cfg.slope_bound ⟨1, by omega⟩ c₁ (hmem _) cₘ (hmem _) hne).le
    have h0a := (abs_lt.mp (hcb ⟨1, by omega⟩).1).1
    have h0b := (abs_lt.mp (hcb ⟨n - 4, by omega⟩).1).2
    have h1c := (abs_lt.mp (hcb ⟨1, by omega⟩).2).2
    have hdx_nn : 0 < x - c₁ 0 := sub_pos.mpr (lt_of_not_ge hx1)
    have hdx_le : x - c₁ 0 ≤ 2 * cfg.delta := by linarith only [hx2, h0a, h0b]
    have hmul : planarSlope c₁ cₘ * (x - c₁ 0) ≤ cfg.eps * (2 * cfg.delta) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos hdx_nn]
        exact mul_le_mul hslp hdx_le hdx_nn.le cfg.heps_pos.le)
    linarith only [hmul, h1c, hdel_le]
  · have hslp_neg : planarSlope cₘ cₙ < 0 := hc.2.2.2
    have hdx_pos : 0 < x - cₘ 0 := sub_pos.mpr (lt_of_not_ge hx2)
    have hmul : planarSlope cₘ cₙ * (x - cₘ 0) < 0 := mul_neg_of_neg_of_pos hslp_neg hdx_pos
    have hcm := (abs_lt.mp (hcb ⟨n - 4, by omega⟩).2).2
    linarith only [hmul, hcm, cfg.hdelta_pos]

/-- For every `x : ℝ`, `((n - 2 : ℕ) : ℝ) ^ 2 - 2 * cfg.delta < gonUpperY cfg x`. -/
theorem bound_lt_gonUpperY {n : ℕ} (cfg : GonConfig n) (x : ℝ) :
    ((n - 2 : ℕ) : ℝ) ^ 2 - 2 * cfg.delta < gonUpperY cfg x := by
  have hn := cfg.hn
  let d := cfg.cup_open_up.choose
  have hd := cfg.cup_open_up.choose_spec
  let d₀ := d ⟨0, by omega⟩
  let d₁ := d ⟨1, by omega⟩
  let dₘ := d ⟨n - 4, by omega⟩
  let dₙ := d ⟨n - 3, by omega⟩
  have hmem : ∀ k : Fin (n - 2), d k ∈ cfg.blocks ⟨n - 3, by omega⟩ := fun k ↦ by
    have h := Set.mem_range_self (f := d) k
    rwa [hd.1, Finset.mem_coe] at h
  have hdb : ∀ k : Fin (n - 2),
      |d k 0 - ((n - 2 : ℕ) : ℝ)| < cfg.delta ∧
        |d k 1 - ((n - 2 : ℕ) : ℝ) ^ 2| < cfg.delta := fun k ↦ by
    have hb := block_coord_bounds_delta cfg ⟨n - 3, by omega⟩ (hmem k)
    have hidx : (((⟨n - 3, by omega⟩ : Fin (n - 1)).1 : ℝ) + 1) = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n - 3 + 1 = n - 2)
    rwa [hidx] at hb
  have hdel_le : 2 * cfg.delta * cfg.eps < cfg.delta := by
    have h1 := mul_lt_mul_of_pos_left (eps_lt_quarter cfg)
      (mul_pos (by norm_num : (0 : ℝ) < 2) cfg.hdelta_pos)
    linarith only [h1, cfg.hdelta_pos]
  rw [gonUpperY_def]
  dsimp only
  split_ifs with hx1 hx2
  · have hslp_neg : planarSlope d₀ d₁ < 0 := hd.2.2.1
    have hmul : 0 ≤ planarSlope d₀ d₁ * (x - d₁ 0) :=
      mul_nonneg_of_nonpos_of_nonpos hslp_neg.le (sub_nonpos.mpr hx1)
    have hd1 := (abs_lt.mp (hdb ⟨1, by omega⟩).2).1
    linarith only [hmul, hd1, cfg.hdelta_pos]
  · have hne : d₁ ≠ dₘ := fun h ↦ by
      have hx0 : x ≤ d₁ 0 := by rw [h]; exact hx2
      exact hx1 hx0
    have hslp := (cfg.slope_bound ⟨n - 3, by omega⟩ d₁ (hmem _) dₘ (hmem _) hne).le
    have h0a := (abs_lt.mp (hdb ⟨1, by omega⟩).1).1
    have h0b := (abs_lt.mp (hdb ⟨n - 4, by omega⟩).1).2
    have h1c := (abs_lt.mp (hdb ⟨1, by omega⟩).2).1
    have hdx_nn : 0 < x - d₁ 0 := sub_pos.mpr (lt_of_not_ge hx1)
    have hdx_le : x - d₁ 0 ≤ 2 * cfg.delta := by linarith only [hx2, h0a, h0b]
    have hmul : -(cfg.eps * (2 * cfg.delta)) ≤ planarSlope d₁ dₘ * (x - d₁ 0) := by
      have habs : |planarSlope d₁ dₘ * (x - d₁ 0)| ≤ cfg.eps * (2 * cfg.delta) := by
        rw [abs_mul, abs_of_pos hdx_nn]
        exact mul_le_mul hslp hdx_le hdx_nn.le cfg.heps_pos.le
      linarith only [(abs_le.mp habs).1]
    linarith only [hmul, h1c, hdel_le]
  · have hslp_pos : 0 < planarSlope dₘ dₙ := hd.2.2.2
    have hdx_pos : 0 < x - dₘ 0 := sub_pos.mpr (lt_of_not_ge hx2)
    have hmul : 0 < planarSlope dₘ dₙ * (x - dₘ 0) := mul_pos hslp_pos hdx_pos
    have hdm := (abs_lt.mp (hdb ⟨n - 4, by omega⟩).2).1
    linarith only [hmul, hdm, cfg.hdelta_pos]

/-- For every `x : ℝ`, `gonLowerY cfg x < gonUpperY cfg x`. -/
theorem gonLowerY_lt_gonUpperY {n : ℕ} (cfg : GonConfig n) (x : ℝ) :
    gonLowerY cfg x < gonUpperY cfg x := by
  have hn := cfg.hn
  have h1 := gonLowerY_lt_bound cfg x
  have h2 := bound_lt_gonUpperY cfg x
  have h9 : (9 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) ^ 2 := by
    have h3 : (3 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n - 2)
    nlinarith only [h3]
  have hdel : cfg.delta < 1 / 4 := lt_trans cfg.hdelta_lt (eps_lt_quarter cfg)
  linarith only [h1, h2, h9, hdel]

/-- If `q` is generic wrt `cfg.blocksUnion`, then `q 1 ≠ gonLowerY cfg (q 0)` and
`q 1 ≠ gonUpperY cfg (q 0)`. -/
theorem coord_ne_outer_curves {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    q 1 ≠ gonLowerY cfg (q 0) ∧ q 1 ≠ gonUpperY cfg (q 0) := by
  have hn := cfg.hn
  have hgen := isGenericWithRespectTo_iff.mp hqgen
  have hnotlineA : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ cfg.blocksUnion → b ∈ cfg.blocksUnion → a 0 < b 0 →
      q 1 ≠ a 1 + planarSlope a b * (q 0 - a 0) := by
    intro a b ha hb hab hq1
    have hqa : q ≠ a := fun h ↦ hqP (h ▸ ha)
    have hqb : q ≠ b := fun h ↦ hqP (h ▸ hb)
    have harea : stdPlaneOrientation.areaForm (b - a) (q - a) = 0 := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
      rw [hq1, planarSlope_def]; field_simp [(sub_pos.mpr hab).ne']; ring
    exact hgen.areaForm_ne_zero (Set.mem_insert_of_mem q ha) (Set.mem_insert_of_mem q hb)
      (Set.mem_insert q _) (ne_of_apply_ne (· 0) hab.ne) hqa.symm hqb.symm harea
  have hnotlineB : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ cfg.blocksUnion → b ∈ cfg.blocksUnion → a 0 < b 0 →
      q 1 ≠ b 1 + planarSlope a b * (q 0 - b 0) := by
    intro a b ha hb hab hq1
    refine hnotlineA ha hb hab ?_
    rw [hq1, planarSlope_def]; field_simp [(sub_pos.mpr hab).ne']; ring
  constructor
  · rw [gonLowerY_def]; dsimp only
    have hc := cfg.cap_open_down.choose_spec
    have hmem : ∀ k : Fin (n - 2), cfg.cap_open_down.choose k ∈ cfg.blocksUnion := fun k ↦
      mem_blocksUnion_of_block cfg (by
        have h := Set.mem_range_self (f := cfg.cap_open_down.choose) k
        rwa [hc.1, Finset.mem_coe] at h)
    split_ifs with hx1 hx2
    · exact hnotlineB (hmem ⟨0, by omega⟩) (hmem ⟨1, by omega⟩)
        (hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega)))
    · have h1m : 1 < n - 4 := by
        by_contra hle
        have heq : (⟨1, by omega⟩ : Fin (n - 2)) = ⟨n - 4, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hx1 (congrArg (fun k ↦ cfg.cap_open_down.choose k 0) heq ▸ hx2)
      exact hnotlineA (hmem ⟨1, by omega⟩) (hmem ⟨n - 4, by omega⟩)
        (hc.2.1.1 (Fin.mk_lt_mk.mpr h1m))
    · exact hnotlineA (hmem ⟨n - 4, by omega⟩) (hmem ⟨n - 3, by omega⟩)
        (hc.2.1.1 (Fin.mk_lt_mk.mpr (by omega)))
  · rw [gonUpperY_def]; dsimp only
    have hd := cfg.cup_open_up.choose_spec
    have hmem : ∀ k : Fin (n - 2), cfg.cup_open_up.choose k ∈ cfg.blocksUnion := fun k ↦
      mem_blocksUnion_of_block cfg (by
        have h := Set.mem_range_self (f := cfg.cup_open_up.choose) k
        rwa [hd.1, Finset.mem_coe] at h)
    split_ifs with hx1 hx2
    · exact hnotlineB (hmem ⟨0, by omega⟩) (hmem ⟨1, by omega⟩)
        (hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega)))
    · have h1m : 1 < n - 4 := by
        by_contra hle
        have heq : (⟨1, by omega⟩ : Fin (n - 2)) = ⟨n - 4, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hx1 (congrArg (fun k ↦ cfg.cup_open_up.choose k 0) heq ▸ hx2)
      exact hnotlineA (hmem ⟨1, by omega⟩) (hmem ⟨n - 4, by omega⟩)
        (hd.2.1.1 (Fin.mk_lt_mk.mpr h1m))
    · exact hnotlineA (hmem ⟨n - 4, by omega⟩) (hmem ⟨n - 3, by omega⟩)
        (hd.2.1.1 (Fin.mk_lt_mk.mpr (by omega)))

/-- Partition of generic outer points into the six outer regions (`main.tex:1057-1058`). -/
theorem mem_gonOuter_partition_six {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)}
    (hqP : q ∉ cfg.blocksUnion) (hqO : q ∈ gonOuter cfg)
    (hqgen : IsGenericWithRespectTo (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) q) :
    q ∈ gonOuterDL cfg ∪ gonOuterDR cfg ∪ gonOuterUL cfg ∪ gonOuterUR cfg ∪
      gonOuterL cfg ∪ gonOuterR cfg := by
  obtain ⟨hnl, hnu⟩ := coord_ne_outer_curves cfg hqP hqgen
  have hl_lt_u := gonLowerY_lt_gonUpperY cfg (q 0)
  rcases lt_or_gt_of_ne hnl with hl | hu
  · by_cases hdl : q ∈ gonOuterDL cfg
    · left; left; left; left; left; exact hdl
    · left; left; left; left; right; exact ⟨⟨hqO, hl⟩, hdl⟩
  · rcases lt_or_gt_of_ne hnu with hm | hu2
    · by_cases hml : q ∈ gonOuterL cfg
      · left; right; exact hml
      · right; exact ⟨⟨hqO, hu, hm⟩, hml⟩
    · by_cases hul : q ∈ gonOuterUL cfg
      · left; left; left; right; exact hul
      · left; left; right; exact ⟨⟨hqO, hu2⟩, hul⟩

end OuterRegions

end Papers.arxiv_2312_01223
