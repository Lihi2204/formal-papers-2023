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

public import Papers.arxiv_2312_01223.GonConstruction

/-!
# Disk and Tube Regions and Shared Helpers for the Polygon Construction

Formalizes good points, the $n - 3$ interior disks $\mathbf{D}_i$, the $n$ tube regions
$\mathbf{T}_0, \dots, \mathbf{T}_{n-1}$, and shared coordinate, slope, ball-separation, and
cup/cap sequence extension helpers from Section 5 of Damásdi, Dong, Scheucher, and Zeng,
*Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), all under standard Lean axioms.

## Main declarations

- **Good points, disks, and tubes (`main.tex:823, 985-993`)**: `IsGoodPoint`, `gonDisk`,
  `gonDisksUnion`, `gonTube`, `gonLeftCone`, `gonRightCone`, `gonTubesUnion`.
- **Shared helpers**: `mem_blocksUnion_iff`, `block_coord_bounds`, `eps_lt_quarter`,
  `block_nonempty`, `ball_fst_lt`, `consecutive_ball_diffs`, `planarSlope_ball_near`,
  `height_above_ball`, `height_below_ball`, `isCupSeq_snoc`, `isCupSeq_cons`, `isCapSeq_cons`,
  `isCapSeq_snoc`, `isGoodPoint_image_affineEquiv_iff`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

/-! ### 1. Good Points, Disks, and Tubes (`main.tex:823, 985-993`) -/

section RegionsDefs

/-- A point `q` is **good** with respect to `P` (`main.tex:823`) if there is an `n`-element
subset `G ⊆ insert q P` containing `q` in convex position. -/
def IsGoodPoint (P : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
    q ∈ G ∧
      (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      G.card = n ∧ IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2)))

theorem isGoodPoint_def (P : Finset (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    IsGoodPoint P n q =
      ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
        q ∈ G ∧
        (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        G.card = n ∧ IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[grind =]
theorem isGoodPoint_iff {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {q : EuclideanSpace ℝ (Fin 2)} :
    IsGoodPoint P n q ↔
      ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
        q ∈ G ∧
        (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ insert q (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        G.card = n ∧ IsInPlanarConvexPosition (G : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Every good point produces a convex `n`-gon in `insert q P`. -/
theorem IsGoodPoint.hasConvexNGon {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {q : EuclideanSpace ℝ (Fin 2)} (h : IsGoodPoint P n q) :
    HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n := by
  rcases h with ⟨G, _, hsub, hcard, hconv⟩
  rw [hasConvexNGon_iff]
  exact ⟨G, hsub, hcard, hconv⟩

/-- Open disk $\mathbf{B}(p_i, \varepsilon)$ around the $i$-th block center (`main.tex:823`). -/
noncomputable def gonDisk {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (gonCenter i) cfg.eps

theorem gonDisk_def {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    gonDisk cfg i = Metric.ball (gonCenter i) cfg.eps := by
  rfl

@[simp, grind =]
theorem mem_gonDisk_iff {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonDisk cfg i ↔ dist q (gonCenter i) < cfg.eps := by
  rfl

theorem convex_gonDisk {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    Convex ℝ (gonDisk cfg i) :=
  convex_ball (gonCenter i) cfg.eps

theorem blocks_subset_gonDisk {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    (cfg.blocks i : Set (EuclideanSpace ℝ (Fin 2))) ⊆ gonDisk cfg i :=
  fun x hx ↦ lt_trans (cfg.in_ball i x hx) cfg.hdelta_lt

/-- Union $\mathbf{D} = \bigcup_{i=2}^{n-2} \mathbf{D}_i$ of all interior disks
(`main.tex:823, 1057`). -/
noncomputable def gonDisksUnion {n : ℕ} (cfg : GonConfig n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : {i : Fin (n - 1) // 1 ≤ i.1 ∧ i.1 ≤ n - 3}, gonDisk cfg i.1

theorem gonDisksUnion_def {n : ℕ} (cfg : GonConfig n) :
    gonDisksUnion cfg =
      ⋃ i : {i : Fin (n - 1) // 1 ≤ i.1 ∧ i.1 ≤ n - 3}, gonDisk cfg i.1 := by
  rfl

@[simp, grind =]
theorem mem_gonDisksUnion_iff {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonDisksUnion cfg ↔
      ∃ i : Fin (n - 1), 1 ≤ i.1 ∧ i.1 ≤ n - 3 ∧ q ∈ gonDisk cfg i := by
  simp only [gonDisksUnion_def, Set.mem_iUnion, Subtype.exists]
  exact ⟨fun ⟨i, ⟨hi1, hi3⟩, hq⟩ ↦ ⟨i, hi1, hi3, hq⟩,
    fun ⟨i, hi1, hi3, hq⟩ ↦ ⟨i, ⟨hi1, hi3⟩, hq⟩⟩

/-- Interior tube $\mathbf{T}_i = \mathrm{conv}(P_i \cup P_{i+1}) \setminus \mathbf{D}$ for
`i : Fin (n - 2)` (`main.tex:985-987`). -/
noncomputable def gonTube {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ
    ((cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))) \
    gonDisksUnion cfg

theorem gonTube_def {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2)) :
    gonTube cfg i =
      convexHull ℝ
        ((cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))) \
        gonDisksUnion cfg := by
  rfl

@[simp, grind =]
theorem mem_gonTube_iff {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 2))
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonTube cfg i ↔
      q ∈ convexHull ℝ
        ((cfg.blocks ⟨i.1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) ∪
          (cfg.blocks ⟨i.1 + 1, by have := cfg.hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        q ∉ gonDisksUnion cfg := by
  rfl

/-- Unbounded left cone $\mathbf{T}_0$ (`main.tex:990`), enclosed by $\mathsf{ray}(p_2^1, p_1)$
and $\mathsf{ray}(p_2^{n-2}, p_1)$ with apex $p_1$. -/
noncomputable def gonLeftCone {n : ℕ} (cfg : GonConfig n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  let p₁ := gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩
  let c := cfg.cap_open_down.choose
  let cL := c ⟨0, by have := cfg.hn; omega⟩
  let cR := c ⟨n - 3, by have := cfg.hn; omega⟩
  {z | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ z = p₁ + t₁ • (p₁ - cL) + t₂ • (p₁ - cR)}

theorem gonLeftCone_def {n : ℕ} (cfg : GonConfig n) :
    gonLeftCone cfg =
      let p₁ := gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩
      let c := cfg.cap_open_down.choose
      let cL := c ⟨0, by have := cfg.hn; omega⟩
      let cR := c ⟨n - 3, by have := cfg.hn; omega⟩
      {z | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ z = p₁ + t₁ • (p₁ - cL) + t₂ • (p₁ - cR)} := by
  rfl

@[simp, grind =]
theorem mem_gonLeftCone_iff {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonLeftCone cfg ↔
      let p₁ := gonCenter (n := n) ⟨0, by have := cfg.hn; omega⟩
      let c := cfg.cap_open_down.choose
      let cL := c ⟨0, by have := cfg.hn; omega⟩
      let cR := c ⟨n - 3, by have := cfg.hn; omega⟩
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ q = p₁ + t₁ • (p₁ - cL) + t₂ • (p₁ - cR) := by
  rfl

/-- Unbounded right cone $\mathbf{T}_{n-1}$ (`main.tex:991`), enclosed by
$\mathsf{ray}(p_{n-2}^1, p_{n-1})$ and $\mathsf{ray}(p_{n-2}^{n-2}, p_{n-1})$ with apex
$p_{n-1}$. -/
noncomputable def gonRightCone {n : ℕ} (cfg : GonConfig n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  let pn := gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩
  let d := cfg.cup_open_up.choose
  let dL := d ⟨0, by have := cfg.hn; omega⟩
  let dR := d ⟨n - 3, by have := cfg.hn; omega⟩
  {z | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ z = pn + t₁ • (pn - dL) + t₂ • (pn - dR)}

theorem gonRightCone_def {n : ℕ} (cfg : GonConfig n) :
    gonRightCone cfg =
      let pn := gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩
      let d := cfg.cup_open_up.choose
      let dL := d ⟨0, by have := cfg.hn; omega⟩
      let dR := d ⟨n - 3, by have := cfg.hn; omega⟩
      {z | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ z = pn + t₁ • (pn - dL) + t₂ • (pn - dR)} := by
  rfl

@[simp, grind =]
theorem mem_gonRightCone_iff {n : ℕ} (cfg : GonConfig n) {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ gonRightCone cfg ↔
      let pn := gonCenter (n := n) ⟨n - 2, by have := cfg.hn; omega⟩
      let d := cfg.cup_open_up.choose
      let dL := d ⟨0, by have := cfg.hn; omega⟩
      let dR := d ⟨n - 3, by have := cfg.hn; omega⟩
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ q = pn + t₁ • (pn - dL) + t₂ • (pn - dR) := by
  rfl

/-- Union of all $n$ tubes $\mathbf{T}_0 \cup \bigl(\bigcup_{i=1}^{n-2} \mathbf{T}_i\bigr) \cup
\mathbf{T}_{n-1}$ (`main.tex:993, 1057`). -/
noncomputable def gonTubesUnion {n : ℕ} (cfg : GonConfig n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  gonLeftCone cfg ∪ (⋃ i : Fin (n - 2), gonTube cfg i) ∪ gonRightCone cfg

theorem gonTubesUnion_def {n : ℕ} (cfg : GonConfig n) :
    gonTubesUnion cfg =
      gonLeftCone cfg ∪ (⋃ i : Fin (n - 2), gonTube cfg i) ∪ gonRightCone cfg := by
  rfl

theorem strictMono_fin_of_lt_succ {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩) :
    StrictMono f := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ x y : Fin n, y.1 = x.1 + d + 1 → f x < f y := by
    intro d
    induction d with
    | zero =>
      intro x y hy
      have hyx : y = ⟨x.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hyx]; exact hstep x.1 (by omega)
    | succ d ih =>
      intro x y hy
      have hmid := ih x ⟨x.1 + d + 1, by omega⟩ (by simp)
      have hyx : y = ⟨(x.1 + d + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hyx]
      exact hmid.trans (hstep (x.1 + d + 1) (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hab : a.1 < b.1)
  exact haux d a b (by omega)

end RegionsDefs

/-! ### 2. Shared Coordinate, Ball, and Cup/Cap Helpers -/

section Helpers

private lemma abs_coord_sub_lt_of_ball {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : dist x c < r) : |x 0 - c 0| < r ∧ |x 1 - c 1| < r := by
  have hle : ∀ i : Fin 2, |x i - c i| ≤ dist x c := fun i ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
    fin_cases i
    exacts [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))]
  exact ⟨lt_of_le_of_lt (hle 0) hr, lt_of_le_of_lt (hle 1) hr⟩

/-- Membership characterization for `cfg.blocksUnion`. -/
theorem mem_blocksUnion_iff {n : ℕ} (cfg : GonConfig n) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cfg.blocksUnion ↔ ∃ k : Fin (n - 1), x ∈ cfg.blocks k := by
  rw [GonConfig.blocksUnion_def, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]

/-- Coordinate error bounds for any point inside `gonDisk cfg i`. -/
theorem block_coord_bounds {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : dist x (gonCenter i) < cfg.eps) :
    |x 0 - ((i.1 : ℝ) + 1)| < cfg.eps ∧ |x 1 - ((i.1 : ℝ) + 1) ^ 2| < cfg.eps := by
  have hs := abs_coord_sub_lt_of_ball hx
  rwa [gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one] at hs

theorem eps_lt_quarter {n : ℕ} (cfg : GonConfig n) : cfg.eps < 1 / 4 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  exact lt_trans cfg.heps_small
    (one_div_lt_one_div_of_lt (by norm_num) (by nlinarith only [hn5]))

/-- Every block `cfg.blocks i` is nonempty. -/
theorem block_nonempty {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    (cfg.blocks i).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsat := (cfg.sat_angle i).isCupCapSaturated (by positivity)
  have hfree := hsat.not_isCupCapFree_insert (by simp [hemp])
    (by rw [hemp, Finset.coe_empty, ← Set.singleton_def]; exact isPlanarGeneric_singleton 0)
  apply hfree
  refine ⟨fun ⟨C, hCsub, hCcard, _⟩ ↦ ?_, fun ⟨D, hDsub, hDcard, _⟩ ↦ ?_⟩
  · have hle : C.card ≤ ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _).card :=
      Finset.card_le_card (Finset.coe_subset.mp (by simpa [hemp] using hCsub))
    simp at hle; omega
  · have hle : D.card ≤ ({(0 : EuclideanSpace ℝ (Fin 2))} : Finset _).card :=
      Finset.card_le_card (Finset.coe_subset.mp (by simpa [hemp] using hDsub))
    simp at hle; omega

/-- Points in distinct disks `gonDisk cfg i` and `gonDisk cfg j` (`i < j`) have `x 0 < y 0`. -/
theorem ball_fst_lt {n : ℕ} (cfg : GonConfig n) {i j : Fin (n - 1)} (hij : i < j)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : dist x (gonCenter i) < cfg.eps)
    (hy : dist y (gonCenter j) < cfg.eps) : x 0 < y 0 := by
  have hx_b := abs_lt.mp (block_coord_bounds cfg i hx).1
  have hy_b := abs_lt.mp (block_coord_bounds cfg j hy).1
  have heps_q := eps_lt_quarter cfg
  have hidx : ((i.1 : ℝ) + 1) + 1 ≤ (j.1 : ℝ) + 1 := by
    exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)
  linarith only [hx_b.2, hy_b.1, heps_q, hidx]

/-- Coordinate difference bounds between consecutive disks `gonDisk cfg a` and `gonDisk cfg b`. -/
theorem consecutive_ball_diffs {n : ℕ} (cfg : GonConfig n) {a b : Fin (n - 1)}
    (hab : b.1 = a.1 + 1) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : dist x (gonCenter a) < cfg.eps) (hy : dist y (gonCenter b) < cfg.eps) :
    1 - 2 * cfg.eps < y 0 - x 0 ∧ y 0 - x 0 < 1 + 2 * cfg.eps ∧
      ((2 * a.1 + 3 : ℕ) : ℝ) - 2 * cfg.eps < y 1 - x 1 ∧
      y 1 - x 1 < ((2 * a.1 + 3 : ℕ) : ℝ) + 2 * cfg.eps := by
  have hx0 := abs_lt.mp (block_coord_bounds cfg a hx).1
  have hx1 := abs_lt.mp (block_coord_bounds cfg a hx).2
  have hy0 := abs_lt.mp (block_coord_bounds cfg b hy).1
  have hy1 := abs_lt.mp (block_coord_bounds cfg b hy).2
  have hidx0 : ((b.1 : ℝ) + 1) = ((a.1 : ℝ) + 1) + 1 := by
    exact_mod_cast (by omega : b.1 + 1 = a.1 + 2)
  have hidx1 : ((b.1 : ℝ) + 1) ^ 2 - ((a.1 : ℝ) + 1) ^ 2 = ((2 * a.1 + 3 : ℕ) : ℝ) := by
    rw [hidx0]; push_cast; ring
  exact ⟨by linarith only [hx0.2, hy0.1, hidx0], by linarith only [hx0.1, hy0.2, hidx0],
    by linarith only [hx1.2, hy1.1, hidx1], by linarith only [hx1.1, hy1.2, hidx1]⟩

/-- Near-integer slope approximation for points inside `gonDisk cfg i` and `gonDisk cfg j`. -/
theorem planarSlope_ball_near {n : ℕ} (cfg : GonConfig n) (i j : Fin (n - 1)) (hij : i < j)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : dist a (gonCenter i) < cfg.eps)
    (hb : dist b (gonCenter j) < cfg.eps) :
    |planarSlope a b - (((i.1 : ℝ) + 1) + ((j.1 : ℝ) + 1))| < 1 / 4 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  have heps_16 : cfg.eps < 1 / (16 * 25) :=
    lt_of_lt_of_le cfg.heps_small
      (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hn5]))
  have ha_b := abs_lt.mp (block_coord_bounds cfg i ha).1
  have hb_b := abs_lt.mp (block_coord_bounds cfg j hb).1
  have hij_r : ((i.1 : ℝ) + 1) + 1 ≤ (j.1 : ℝ) + 1 := by
    exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)
  have hj_le : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
  have hdx : 1 / 2 < b 0 - a 0 := by linarith only [ha_b.2, hb_b.1, hij_r, heps_16]
  let xa : ℝ := (i.1 : ℝ) + 1
  let xb : ℝ := (j.1 : ℝ) + 1
  have hnum_eq : (b 1 - a 1) - (xa + xb) * (b 0 - a 0) =
      (b 1 - xb ^ 2) - (a 1 - xa ^ 2) - (xa + xb) * ((b 0 - xb) - (a 0 - xa)) := by ring
  have htri1 := abs_sub (b 1 - xb ^ 2) (a 1 - xa ^ 2)
  have htri2 := abs_sub (b 0 - xb) (a 0 - xa)
  have htri3 :=
    abs_sub ((b 1 - xb ^ 2) - (a 1 - xa ^ 2)) ((xa + xb) * ((b 0 - xb) - (a 0 - xa)))
  have hsum2n : 0 ≤ xa + xb ∧ xa + xb ≤ 2 * n := ⟨by positivity, by linarith only [hij_r, hj_le]⟩
  rw [abs_mul, abs_of_nonneg hsum2n.1] at htri3
  have hdx_err : |b 0 - xb - (a 0 - xa)| ≤ 2 * cfg.eps := by
    linarith only [htri2, (block_coord_bounds cfg j hb).1, (block_coord_bounds cfg i ha).1]
  have hmul := mul_le_mul hsum2n.2 hdx_err (abs_nonneg _) (by positivity)
  have hnum_abs : |(b 1 - a 1) - (xa + xb) * (b 0 - a 0)| < (2 + 4 * n) * cfg.eps := by
    rw [hnum_eq]
    linarith only [htri1, htri3, hmul, (block_coord_bounds cfg i ha).2,
      (block_coord_bounds cfg j hb).2]
  have hbound : (2 + 4 * (n : ℝ)) * cfg.eps < 1 / 8 := by
    have hmul' := mul_lt_mul_of_pos_left cfg.heps_small (by positivity : (0 : ℝ) < 2 + 4 * n)
    rw [mul_one_div] at hmul'
    have hle' : (2 + 4 * (n : ℝ)) / (16 * (n : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hn5]
    linarith only [hmul', hle']
  have hdiv_eq : planarSlope a b - (xa + xb) =
      ((b 1 - a 1) - (xa + xb) * (b 0 - a 0)) / (b 0 - a 0) := by
    rw [planarSlope_def]; field_simp [(by linarith only [hdx] : b 0 - a 0 ≠ 0)]
  rw [hdiv_eq, abs_div, abs_of_pos (by linarith only [hdx] : 0 < b 0 - a 0),
    div_lt_iff₀ (by linarith only [hdx] : 0 < b 0 - a 0)]
  linarith only [hnum_abs, hbound,
    mul_lt_mul_of_pos_left hdx (by norm_num : (0 : ℝ) < 1 / 4)]

/-- Any chord in `cfg.blocks i` lies strictly below any point `z ∈ gonDisk cfg j` with `i < j`.
-/
theorem height_above_ball {n : ℕ} (cfg : GonConfig n) (i j : Fin (n - 1)) (hij : i < j)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cfg.blocks i) (hy : y ∈ cfg.blocks i)
    (hxy : x ≠ y) {z : EuclideanSpace ℝ (Fin 2)} (hz : dist z (gonCenter j) < cfg.eps) :
    StrictAboveLine x y z := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  refine strictAboveLine_iff.mpr ⟨(cfg.isPlanarGeneric_block i).fst_ne hx hy hxy, ?_⟩
  have hxs :=
    abs_lt.mp (block_coord_bounds cfg i (lt_trans (cfg.in_ball i x hx) cfg.hdelta_lt)).1
  have hx1 :=
    (abs_lt.mp (block_coord_bounds cfg i (lt_trans (cfg.in_ball i x hx) cfg.hdelta_lt)).2).2
  have hzs := abs_lt.mp (block_coord_bounds cfg j hz).1
  have hz1 := (abs_lt.mp (block_coord_bounds cfg j hz).2).1
  have hi_le : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
  have hj_le : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
  have hi_nn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have heps_h : cfg.eps < 1 / 2 := lt_trans (eps_lt_quarter cfg) (by norm_num)
  have hdx : |z 0 - x 0| ≤ n := by
    rw [abs_le]; constructor <;> linarith only [hxs.1, hxs.2, hzs.1, hzs.2, hi_le, hj_le, hi_nn,
      hj_nn, heps_h]
  have hslp_mul : |planarSlope x y * (z 0 - x 0)| < cfg.eps * n := by
    rw [abs_mul]
    calc |planarSlope x y| * |z 0 - x 0| ≤ |planarSlope x y| * n :=
          mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
      _ < cfg.eps * n :=
          mul_lt_mul_of_pos_right (cfg.slope_bound i x hx y hy hxy) (by positivity)
  have heps_n : (n + 2) * cfg.eps < 3 := by
    have h1 := mul_lt_mul_of_pos_left cfg.heps_small (by positivity : (0 : ℝ) < n + 2)
    rw [mul_one_div, lt_div_iff₀ (by positivity)] at h1; nlinarith only [h1, hn5]
  have hsq_gap : ((i.1 : ℝ) + 1) ^ 2 + 3 ≤ ((j.1 : ℝ) + 1) ^ 2 := by
    have h1 : ((i.1 : ℝ) + 1) + 1 ≤ (j.1 : ℝ) + 1 := by
      exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)
    nlinarith only [h1, hi_nn]
  linarith only [hsq_gap, heps_n, hx1, hz1, (abs_lt.mp hslp_mul).2]

/-- Any chord in `cfg.blocks j` lies strictly above any point `z ∈ gonDisk cfg i` with `i < j`.
-/
theorem height_below_ball {n : ℕ} (cfg : GonConfig n) (i j : Fin (n - 1)) (hij : i < j)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cfg.blocks j) (hy : y ∈ cfg.blocks j)
    (hxy : x ≠ y) {z : EuclideanSpace ℝ (Fin 2)} (hz : dist z (gonCenter i) < cfg.eps) :
    StrictBelowLine x y z := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  refine strictBelowLine_iff.mpr ⟨(cfg.isPlanarGeneric_block j).fst_ne hx hy hxy, ?_⟩
  have hxs :=
    abs_lt.mp (block_coord_bounds cfg j (lt_trans (cfg.in_ball j x hx) cfg.hdelta_lt)).1
  have hx1 :=
    (abs_lt.mp (block_coord_bounds cfg j (lt_trans (cfg.in_ball j x hx) cfg.hdelta_lt)).2).1
  have hzs := abs_lt.mp (block_coord_bounds cfg i hz).1
  have hz1 := (abs_lt.mp (block_coord_bounds cfg i hz).2).2
  have hi_le : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
  have hj_le : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
  have hi_nn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
  have hj_nn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have heps_h : cfg.eps < 1 / 2 := lt_trans (eps_lt_quarter cfg) (by norm_num)
  have hdx : |z 0 - x 0| ≤ n := by
    rw [abs_le]; constructor <;> linarith only [hxs.1, hxs.2, hzs.1, hzs.2, hi_le, hj_le, hi_nn,
      hj_nn, heps_h]
  have hslp_mul : |planarSlope x y * (z 0 - x 0)| < cfg.eps * n := by
    rw [abs_mul]
    calc |planarSlope x y| * |z 0 - x 0| ≤ |planarSlope x y| * n :=
          mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
      _ < cfg.eps * n :=
          mul_lt_mul_of_pos_right (cfg.slope_bound j x hx y hy hxy) (by positivity)
  have heps_n : (n + 2) * cfg.eps < 3 := by
    have h1 := mul_lt_mul_of_pos_left cfg.heps_small (by positivity : (0 : ℝ) < n + 2)
    rw [mul_one_div, lt_div_iff₀ (by positivity)] at h1; nlinarith only [h1, hn5]
  have hsq_gap : ((i.1 : ℝ) + 1) ^ 2 + 3 ≤ ((j.1 : ℝ) + 1) ^ 2 := by
    have h1 : ((i.1 : ℝ) + 1) + 1 ≤ (j.1 : ℝ) + 1 := by
      exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)
    nlinarith only [h1, hi_nn]
  linarith only [hsq_gap, heps_n, hx1, hz1, (abs_lt.mp hslp_mul).1]

/-- Extending a cup sequence on the right via slope convexity. -/
theorem isCupSeq_snoc {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hk : 1 ≤ k)
    (hp : IsCupSeq p) {t : EuclideanSpace ℝ (Fin 2)} (hlast : p ⟨k - 1, by omega⟩ 0 < t 0)
    (hstep : ∀ hk2 : 2 ≤ k,
      planarSlope (p ⟨k - 2, by omega⟩) (p ⟨k - 1, by omega⟩) <
        planarSlope (p ⟨k - 1, by omega⟩) t) :
    IsCupSeq (Fin.snoc p t) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · refine Fin.lastCases (fun j hij ↦ absurd hij (Fin.not_lt.mpr (Fin.le_last _)))
      (fun i j hij ↦ Fin.lastCases (fun _ ↦ by
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hp.1.monotone (Fin.mk_le_mk.mpr (by omega : i.1 ≤ k - 1))).trans_lt hlast)
        (fun j hij ↦ by
          simp only [Fin.snoc_castSucc]; exact hp.1 (Fin.castSucc_lt_castSucc_iff.mp hij)) j hij)
      i j hij
  · by_cases hi2 : i + 2 < k
    · have hc0 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i, by omega⟩ : Fin k).castSucc := rfl
      have hc1 : (⟨i + 1, by omega⟩ : Fin (k + 1)) = (⟨i + 1, by omega⟩ : Fin k).castSucc := rfl
      have hc2 : (⟨i + 2, hi⟩ : Fin (k + 1)) = (⟨i + 2, hi2⟩ : Fin k).castSucc := rfl
      rw [hc0, hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hp.2 i hi2
    · have hik : i + 2 = k := by omega
      have hk2 : 2 ≤ k := by omega
      have hc0 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨k - 2, by omega⟩ : Fin k).castSucc :=
        Fin.ext (by simp; omega)
      have hc1 : (⟨i + 1, by omega⟩ : Fin (k + 1)) = (⟨k - 1, by omega⟩ : Fin k).castSucc :=
        Fin.ext (by simp; omega)
      have hc2 : (⟨i + 2, hi⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
      rw [hc0, hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      exact hstep hk2

/-- Extending a cup sequence on the left via slope convexity. -/
theorem isCupSeq_cons {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hk : 1 ≤ k)
    (hp : IsCupSeq p) {t : EuclideanSpace ℝ (Fin 2)} (hfirst : t 0 < p ⟨0, by omega⟩ 0)
    (hstep : ∀ hk2 : 2 ≤ k,
      planarSlope t (p ⟨0, by omega⟩) < planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)) :
    IsCupSeq (Fin.cons t p) := by
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · refine Fin.cases (fun j hij ↦ Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j _ ↦ by
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hfirst.trans_le (hp.1.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))) j hij)
      (fun i j hij ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt.mpr (Fin.zero_le _)))
        (fun j hij ↦ by
          simp only [Fin.cons_succ]; exact hp.1 (Fin.succ_lt_succ_iff.mp hij)) j hij) i j hij
  · by_cases hi0 : i = 0
    · subst hi0
      have hs1 : (⟨0 + 1, by omega⟩ : Fin (k + 1)) = (⟨0, by omega⟩ : Fin k).succ := Fin.ext rfl
      have hs2 : (⟨0 + 2, hi⟩ : Fin (k + 1)) = (⟨1, by omega⟩ : Fin k).succ := Fin.ext rfl
      rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hs1, hs2,
        Fin.cons_zero, Fin.cons_succ, Fin.cons_succ]
      exact hstep (by omega)
    · have hs0 : (⟨i, by omega⟩ : Fin (k + 1)) = (⟨i - 1, by omega⟩ : Fin k).succ :=
        Fin.ext (by simp; omega)
      have hs1 : (⟨i + 1, by omega⟩ : Fin (k + 1)) = (⟨i, by omega⟩ : Fin k).succ := Fin.ext rfl
      have hs2 : (⟨i + 2, hi⟩ : Fin (k + 1)) = (⟨i + 1, by omega⟩ : Fin k).succ := Fin.ext rfl
      rw [hs0, hs1, hs2, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      have hp2 := hp.2 (i - 1) (by omega)
      simpa only [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] using hp2

/-- Extending a cap sequence on the left via slope concavity. -/
theorem isCapSeq_cons {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hk : 1 ≤ k)
    (hp : IsCapSeq p) {t : EuclideanSpace ℝ (Fin 2)} (hfirst : t 0 < p ⟨0, by omega⟩ 0)
    (hstep : ∀ hk2 : 2 ≤ k,
      planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) < planarSlope t (p ⟨0, by omega⟩)) :
    IsCapSeq (Fin.cons t p) := by
  rw [← isCupSeq_planarReflectY_comp_iff]
  have hcomp : planarReflectY ∘ Fin.cons t p =
      Fin.cons (planarReflectY t) (planarReflectY ∘ p) := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  rw [hcomp]
  exact isCupSeq_cons hk ((isCupSeq_planarReflectY_comp_iff p).mpr hp)
    (by simpa using hfirst) (fun hk2 ↦ by simpa [planarSlope_planarReflectY] using hstep hk2)

/-- Extending a cap sequence on the right via slope concavity. -/
theorem isCapSeq_snoc {k : ℕ} {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hk : 1 ≤ k)
    (hp : IsCapSeq p) {t : EuclideanSpace ℝ (Fin 2)} (hlast : p ⟨k - 1, by omega⟩ 0 < t 0)
    (hstep : ∀ hk2 : 2 ≤ k,
      planarSlope (p ⟨k - 1, by omega⟩) t <
        planarSlope (p ⟨k - 2, by omega⟩) (p ⟨k - 1, by omega⟩)) :
    IsCapSeq (Fin.snoc p t) := by
  rw [← isCupSeq_planarReflectY_comp_iff]
  have hcomp : planarReflectY ∘ Fin.snoc p t =
      Fin.snoc (planarReflectY ∘ p) (planarReflectY t) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hcomp]
  exact isCupSeq_snoc hk ((isCupSeq_planarReflectY_comp_iff p).mpr hp)
    (by simpa using hlast) (fun hk2 ↦ by simpa [planarSlope_planarReflectY] using hstep hk2)

/-- Affine equivalence invariance of `IsGoodPoint`. -/
theorem isGoodPoint_image_affineEquiv_iff
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {q : EuclideanSpace ℝ (Fin 2)} :
    IsGoodPoint (P.image e) n (e q) ↔ IsGoodPoint P n q := by
  classical
  have hiff : ∀ (f : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Q : Finset (EuclideanSpace ℝ (Fin 2))) (r : EuclideanSpace ℝ (Fin 2)),
      IsGoodPoint Q n r → IsGoodPoint (Q.image f) n (f r) := by
    rintro f Q r ⟨G, hrG, hGsub, hGcard, hGconv⟩
    refine ⟨G.image f, Finset.mem_image_of_mem f hrG, ?_,
      (Finset.card_image_of_injective G f.injective).trans hGcard, ?_⟩
    · rw [Finset.coe_image, Finset.coe_image, ← Set.image_insert_eq]; exact Set.image_mono hGsub
    · rw [Finset.coe_image, isInPlanarConvexPosition_image_affineEquiv_iff]; exact hGconv
  refine ⟨fun h ↦ ?_, hiff e P q⟩
  have h' := hiff e.symm (P.image e) (e q) h
  have hP : (P.image e).image e.symm = P := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ by
      rw [e.symm_apply_apply] at hx; exact hx ▸ ha,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  simpa [hP, e.symm_apply_apply] using h'

end Helpers

end Papers.arxiv_2312_01223
