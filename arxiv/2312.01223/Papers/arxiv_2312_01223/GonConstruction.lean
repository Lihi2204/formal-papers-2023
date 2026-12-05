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

public import Papers.arxiv_2312_01223.AngleSaturation
public import Papers.arxiv_2312_01223.CupCapLowerBounds
public import PaperLib.Geometry.Euclidean.PolygonRamsey

/-!
# Polygon Construction Package (Properties I)–VI)) and $n$-Gon-Freeness

Formalizes Properties I)–VI) (`GonConfig`, `exists_gonConfig`, `main.tex:806-821`) and proves
that the union of blocks in any `GonConfig n` is planar generic and $n$-gon-free via the parabolic
height hierarchy from `PolygonRamsey` (`main.tex:1122-1129`).

## Main declarations

- `gonCenter`, `gonCenter_def`, `gonCenter_apply_zero`, `gonCenter_apply_one`
- `GonConfig`, `GonConfig.isPlanarGeneric_block`, `exists_gonConfig`
- `GonConfig.blocksUnion`, `GonConfig.card_blocksUnion`, `GonConfig.height_hierarchy`,
  `GonConfig.isPlanarGeneric_blocksUnion`, `GonConfig.isPolygonFree_blocksUnion`

## Source correspondence & errata

- Anchored to `main.tex` (`arXiv:2312.01223`): Properties I)–VI)
  (`main.tex:806-821`) and the $n$-gon-freeness proof (`main.tex:1125-1128`).
- **Erratum (`main.tex:812`)**: Property V) writes $\mathbf{B}(p_i, \varepsilon)$ for
  $(x, y, z, w) \in P_i \times P_{i+1} \times P_{i+1} \times P_{i+2}$, whereas $y, z$ lie near
  $p_{i+1}$ and Proposition `\label{prop:tube}` (`main.tex:1020-1023`) uses
  $\mathbf{B}(p_{i+1}, \varepsilon)$. `GonConfig.inter_in_ball` formalizes $\mathbf{B}(p_{i+1},
  \varepsilon)$.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

section GonConfigPackage

private lemma abs_coord_sub_lt_of_dist_lt {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : dist x c < r) : |x 0 - c 0| < r ∧ |x 1 - c 1| < r := by
  have hle : ∀ i : Fin 2, |x i - c i| ≤ dist x c := fun i ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
    fin_cases i
    exacts [Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)),
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))]
  exact ⟨lt_of_le_of_lt (hle 0) hr, lt_of_le_of_lt (hle 1) hr⟩

private lemma dist_le_abs_sub_add (u c : EuclideanSpace ℝ (Fin 2)) :
    dist u c ≤ |u 0 - c 0| + |u 1 - c 1| := by
  have hsq : dist u c ^ 2 ≤ (|u 0 - c 0| + |u 1 - c 1|) ^ 2 := by
    rw [dist_sq_eq, ← sq_abs (u 0 - c 0), ← sq_abs (u 1 - c 1)]
    nlinarith only [abs_nonneg (u 0 - c 0), abs_nonneg (u 1 - c 1)]
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Center point $p_i = (i + 1, (i + 1)^2)$ for block `i : Fin (n - 1)` (`main.tex:806`). -/
noncomputable def gonCenter {n : ℕ} (i : Fin (n - 1)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint ((i.1 + 1 : ℕ) : ℝ) (((i.1 + 1 : ℕ) : ℝ) ^ 2)

theorem gonCenter_def {n : ℕ} (i : Fin (n - 1)) :
    gonCenter i = planarPoint ((i.1 + 1 : ℕ) : ℝ) (((i.1 + 1 : ℕ) : ℝ) ^ 2) := by
  rfl

@[simp]
theorem gonCenter_apply_zero {n : ℕ} (i : Fin (n - 1)) :
    gonCenter i 0 = ((i.1 + 1 : ℕ) : ℝ) := by
  simp [gonCenter_def]

@[simp]
theorem gonCenter_apply_one {n : ℕ} (i : Fin (n - 1)) :
    gonCenter i 1 = ((i.1 + 1 : ℕ) : ℝ) ^ 2 := by
  simp [gonCenter_def]

/-- Construction package encoding Properties I)–VI) from `main.tex:806-821` (with the intended
disk $\mathbf{B}(p_{i+1}, \varepsilon)$ in Property V) corresponding to `main.tex:1020-1023`). -/
structure GonConfig (n : ℕ) where
  /-- Blocks $P_0, \dots, P_{n-2}$ (`i : Fin (n - 1)` corresponding to $1$-based $i + 1$). -/
  blocks : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))
  /-- Disk and slope tolerance parameter $\varepsilon > 0$. -/
  eps : ℝ
  /-- Tight inner neighborhood radius $\delta \in (0, \varepsilon)$. -/
  delta : ℝ
  hn : 5 ≤ n
  heps_pos : 0 < eps
  hdelta_pos : 0 < delta
  hdelta_lt : delta < eps
  heps_small : eps < 1 / (16 * (n : ℝ) ^ 2)
  hdelta_small : 64 * (n : ℝ) ^ 2 * delta ≤ eps
  sat_angle : ∀ i : Fin (n - 1),
    IsAngleCupCapSaturated (i.1 + 2) (n - i.1) (Real.pi / 3) (blocks i)
  in_ball : ∀ i : Fin (n - 1), ∀ x ∈ blocks i, dist x (gonCenter i) < delta
  slope_bound : ∀ i : Fin (n - 1), ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y →
    |planarSlope x y| < eps
  height_above : ∀ i j : Fin (n - 1), i < j →
    ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y → ∀ z ∈ blocks j, StrictAboveLine x y z
  height_below : ∀ i j : Fin (n - 1), i < j →
    ∀ x ∈ blocks j, ∀ y ∈ blocks j, x ≠ y → ∀ z ∈ blocks i, StrictBelowLine x y z
  inter_in_ball : ∀ (i : ℕ) (hi : i + 2 < n - 1),
    ∀ x ∈ blocks ⟨i, by omega⟩, ∀ y ∈ blocks ⟨i + 1, by omega⟩,
    ∀ z ∈ blocks ⟨i + 1, by omega⟩, ∀ w ∈ blocks ⟨i + 2, hi⟩,
    ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ line[ℝ, x, y] → u ∈ line[ℝ, z, w] →
    dist u (gonCenter (n := n) ⟨i + 1, by omega⟩) < eps
  ext_in_ball : ∀ i : Fin (n - 1), ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (blocks i : Set _) →
    3 ≤ C.card → (IsCup C ∨ IsCap C) →
    ∀ q : EuclideanSpace ℝ (Fin 2),
      (∃ a ∈ C, a 0 < q 0) → (∃ b ∈ C, q 0 < b 0) →
      (IsCup (insert q C) ∨ IsCap (insert q C)) → dist q (gonCenter i) < delta
  singleton_left : ∀ i : Fin (n - 1), i.1 = 0 → blocks i = {gonCenter i}
  singleton_right : ∀ i : Fin (n - 1), i.1 = n - 2 → blocks i = {gonCenter i}
  cap_open_down :
    ∃ p : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
      Set.range p = (blocks ⟨1, by have := hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCapSeq p ∧
      0 < planarSlope (p ⟨0, by have := hn; omega⟩) (p ⟨1, by have := hn; omega⟩) ∧
      planarSlope (p ⟨n - 4, by have := hn; omega⟩) (p ⟨n - 3, by have := hn; omega⟩) < 0
  cup_open_up :
    ∃ q : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
      Set.range q = (blocks ⟨n - 3, by have := hn; omega⟩ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupSeq q ∧
      planarSlope (q ⟨0, by have := hn; omega⟩) (q ⟨1, by have := hn; omega⟩) < 0 ∧
      0 < planarSlope (q ⟨n - 4, by have := hn; omega⟩) (q ⟨n - 3, by have := hn; omega⟩)

/-- Each block `cfg.blocks i` in a `GonConfig` is planar generic. -/
theorem GonConfig.isPlanarGeneric_block {n : ℕ} (cfg : GonConfig n) (i : Fin (n - 1)) :
    IsPlanarGeneric (cfg.blocks i : Set (EuclideanSpace ℝ (Fin 2))) :=
  ((cfg.sat_angle i).isCupCapSaturated (by positivity)).isPlanarGeneric

private lemma isAngleCupCapSaturated_singleton_two_left {l : ℕ} (hl : 2 ≤ l) (φ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsAngleCupCapSaturated 2 l φ ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  rw [isAngleCupCapSaturated_iff_planarRotate]; intro θ _
  rw [Finset.image_singleton, isCupCapSaturated_iff]
  refine ⟨by rw [Finset.coe_singleton]; exact isPlanarGeneric_singleton _,
    ⟨fun ⟨C, hC, _, _⟩ ↦ by
      have := Finset.card_le_card (Finset.coe_subset.mp hC); simp at *; omega,
     fun ⟨D, hD, _, _⟩ ↦ by
      have := Finset.card_le_card (Finset.coe_subset.mp hD); simp at *; omega⟩,
    fun q hqP hqgen hfree ↦ ?_⟩
  have hne : q ≠ planarRotate θ p := by simpa using hqP
  have h0ne := hqgen.fst_ne (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _))) hne
  exact hfree.1 ⟨{q, planarRotate θ p}, by simp,
    Finset.card_pair hne, isCup_pair_of_fst_ne h0ne⟩

private lemma isAngleCupCapSaturated_singleton_two_right {k : ℕ} (hk : 2 ≤ k) (φ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsAngleCupCapSaturated k 2 φ ({p} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  rw [isAngleCupCapSaturated_iff_planarRotate]; intro θ hθ
  have h := (isAngleCupCapSaturated_singleton_two_left hk φ
    (planarReflectY p)).isCupCapSaturated_planarRotate (θ := -θ)
    ⟨by linarith only [hθ.2], by linarith only [hθ.1]⟩
  rw [Finset.image_singleton] at h ⊢
  rwa [← isCupCapSaturated_image_planarReflectY_iff, Finset.image_singleton,
    planarReflectY_planarRotate]

private lemma cup_interior_ext_bound (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    {M₀ M_slp : ℝ} (hM₀_ge : 1 ≤ M₀) (hMslp_ge : 0 ≤ M_slp)
    (hQ_bound : ∀ z ∈ Q, |z 0| + |z 1| < M₀)
    (hslp_bound : ∀ u ∈ Q, ∀ v ∈ Q, |planarSlope u v| ≤ M_slp)
    {C : Finset (EuclideanSpace ℝ (Fin 2))}
    (hCQ : (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))))
    (hCcard : 3 ≤ C.card) (q : EuclideanSpace ℝ (Fin 2))
    (ha : ∃ a ∈ C, a 0 < q 0) (hb : ∃ b ∈ C, q 0 < b 0) (hcup : IsCup (insert q C)) :
    dist q 0 < 1 + 2 * M₀ + 2 * M_slp * M₀ := by
  classical
  by_cases hqC : q ∈ C
  · have hq0 := hQ_bound q (hCQ hqC); have hqd := dist_le_abs_sub_add q 0
    have hmul : 0 ≤ M_slp * M₀ := mul_nonneg hMslp_ge (by linarith only [hM₀_ge])
    simp only [PiLp.zero_apply, sub_zero] at hqd; linarith only [hq0, hqd, hmul, hM₀_ge]
  · have hK_card : 4 ≤ (insert q C).card := by rw [Finset.card_insert_of_notMem hqC]; omega
    obtain ⟨p, hpr, hpcup⟩ := isCup_iff.mp hcup
    have hpr' : Set.range p = insert q (C : Set _) := by simpa [Finset.coe_insert] using hpr
    obtain ⟨i_q, hiq⟩ : q ∈ Set.range p := hpr'.symm ▸ Set.mem_insert q _
    obtain ⟨i_a, hia⟩ : ha.choose ∈ Set.range p :=
      hpr'.symm ▸ Set.mem_insert_of_mem q ha.choose_spec.1
    obtain ⟨i_b, hib⟩ : hb.choose ∈ Set.range p :=
      hpr'.symm ▸ Set.mem_insert_of_mem q hb.choose_spec.1
    have hia_lt : i_a < i_q := not_le.mp fun hle ↦
      ha.choose_spec.2.not_ge (hia ▸ hiq ▸ hpcup.1.monotone hle)
    have hib_gt : i_q < i_b := not_le.mp fun hle ↦
      hb.choose_spec.2.not_ge (hib ▸ hiq ▸ hpcup.1.monotone hle)
    have hmemQ : ∀ j ≠ i_q, p j ∈ Q := fun j hj ↦ hCQ ((Set.mem_insert_iff.mp
      (hpr' ▸ Set.mem_range_self j)).resolve_left fun h ↦ hj (hpcup.1.injective
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (h.trans hiq.symm))))
    let i0 : Fin (insert q C).card := ⟨0, by omega⟩
    let ilast : Fin (insert q C).card := ⟨(insert q C).card - 1, by omega⟩
    have h0q : i0 < i_q := Nat.lt_of_le_of_lt (Nat.zero_le _) hia_lt
    have hql : i_q < ilast :=
      Fin.lt_def.mpr ((hib_gt : i_q.1 < i_b.1).trans_le (Nat.le_sub_one_of_lt i_b.2))
    have hq0 : |q 0| ≤ M₀ := by
      have hb1 := hQ_bound (p i0) (hmemQ i0 h0q.ne)
      have hb2 := hQ_bound (p ilast) (hmemQ ilast hql.ne')
      have h1 : p i0 0 < q 0 := hiq ▸ hpcup.1 h0q
      have h2 : q 0 < p ilast 0 := hiq ▸ hpcup.1 hql
      have ha1 := abs_nonneg (p i0 1)
      have ha2 := abs_nonneg (p ilast 1)
      have hm1 := abs_le.mp (by linarith only [hb1, ha1] : |p i0 0| ≤ M₀)
      have hm2 := abs_le.mp (by linarith only [hb2, ha2] : |p ilast 0| ≤ M₀)
      rw [abs_le]; exact ⟨by linarith only [h1, hm1.1], by linarith only [h2, hm2.2]⟩
    have hub_r := hpcup.strictBelowLine_between h0q hql; rw [hiq] at hub_r
    have hlb_ex : ∃ a₁ ∈ Q, ∃ b₁ ∈ Q, a₁ 1 + planarSlope a₁ b₁ * (q 0 - a₁ 0) < q 1 := by
      by_cases hiq2 : 2 ≤ i_q.1
      · let i1 : Fin (insert q C).card := ⟨1, by omega⟩
        have h01 : i0 < i1 := Fin.lt_def.mpr (by dsimp [i0, i1]; omega)
        have h1q : i1 < i_q := Fin.lt_def.mpr (by dsimp [i1]; omega)
        have h := hpcup.strictAboveLine_right h01 h1q; rw [hiq] at h
        exact ⟨p i0, hmemQ i0 h0q.ne, p i1, hmemQ i1 h1q.ne, (strictAboveLine_iff.mp h).2⟩
      · let i2 : Fin (insert q C).card := ⟨2, by omega⟩
        let i3 : Fin (insert q C).card := ⟨3, by omega⟩
        have hq2 : i_q < i2 := Fin.lt_def.mpr (by dsimp [i2]; omega)
        have h23 : i2 < i3 := Fin.lt_def.mpr (by dsimp [i2, i3]; omega)
        have h := hpcup.strictAboveLine_left hq2 h23; rw [hiq] at h
        exact ⟨p i2, hmemQ i2 hq2.ne', p i3, hmemQ i3 (hq2.trans h23).ne',
          (strictAboveLine_iff.mp h).2⟩
    rcases hlb_ex with ⟨a₁, ha₁, b₁, hb₁, hlb⟩
    have hcb : ∀ u ∈ Q, ∀ v ∈ Q, |u 1 + planarSlope u v * (q 0 - u 0)| ≤ M₀ + 2 * M_slp * M₀ :=
      fun u hu v hv ↦ by
        have hu1 := hQ_bound u hu
        have hadd := abs_add_le (u 1) (planarSlope u v * (q 0 - u 0))
        have hsub := abs_sub (q 0) (u 0)
        have hu0a := abs_nonneg (u 0); have hu1a := abs_nonneg (u 1)
        have hdy : |q 0 - u 0| ≤ 2 * M₀ := by linarith only [hq0, hu1, hsub, hu0a, hu1a]
        have hmul : |planarSlope u v * (q 0 - u 0)| ≤ M_slp * (2 * M₀) := by
          rw [abs_mul]; exact mul_le_mul (hslp_bound u hu v hv) hdy (abs_nonneg _) hMslp_ge
        linarith only [hu1, hu0a, hadd, hmul]
    have h1 := (abs_le.mp (hcb a₁ ha₁ b₁ hb₁)).1
    have h2 := (abs_le.mp (hcb (p i0) (hmemQ i0 h0q.ne) (p ilast) (hmemQ ilast hql.ne'))).2
    have h3 := (strictBelowLine_iff.mp hub_r).2
    have hq1_le : |q 1| ≤ M₀ + 2 * M_slp * M₀ :=
      abs_le.mpr ⟨by linarith only [h1, hlb], by linarith only [h2, h3]⟩
    have hqd := dist_le_abs_sub_add q 0; simp only [PiLp.zero_apply, sub_zero] at hqd
    linarith only [hq0, hq1_le, hqd]

private lemma exists_cupCap_interior_ext_bound (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ z ∈ Q, dist z 0 < R) ∧
      (∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
        (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Q : Set (EuclideanSpace ℝ (Fin 2))) →
        3 ≤ C.card → (IsCup C ∨ IsCap C) → ∀ q : EuclideanSpace ℝ (Fin 2),
          (∃ a ∈ C, a 0 < q 0) → (∃ b ∈ C, q 0 < b 0) →
          (IsCup (insert q C) ∨ IsCap (insert q C)) → dist q 0 < R) := by
  classical
  let M₀ : ℝ := 1 + ∑ z ∈ Q, (|z 0| + |z 1|)
  let M_slp : ℝ := ∑ u ∈ Q, ∑ v ∈ Q, |planarSlope u v|
  let R : ℝ := 1 + 2 * M₀ + 2 * M_slp * M₀
  have hM₀_ge : 1 ≤ M₀ := by
    have hsn : 0 ≤ ∑ z ∈ Q, (|z 0| + |z 1|) :=
      Finset.sum_nonneg fun z _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    change 1 ≤ 1 + ∑ z ∈ Q, (|z 0| + |z 1|); linarith only [hsn]
  have hMslp_ge : 0 ≤ M_slp :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ abs_nonneg _
  have hQ_bound : ∀ z ∈ Q, |z 0| + |z 1| < M₀ := fun z hz ↦ by
    have hs := Finset.single_le_sum (fun w _ ↦ add_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))) hz
    change |z 0| + |z 1| < 1 + ∑ w ∈ Q, (|w 0| + |w 1|); linarith only [hs]
  have hslp_bound : ∀ u ∈ Q, ∀ v ∈ Q, |planarSlope u v| ≤ M_slp := fun u hu v hv ↦
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (planarSlope u x)) hv).trans
      (Finset.single_le_sum
        (fun w _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (planarSlope w x)) hu)
  refine ⟨R, ?_, fun z hz ↦ ?_, fun C hCQ hCcard _ q ha hb hins ↦ ?_⟩
  · change 1 ≤ 1 + 2 * M₀ + 2 * M_slp * M₀; nlinarith only [hM₀_ge, hMslp_ge]
  · have hz1 := hQ_bound z hz; have hzd := dist_le_abs_sub_add z 0
    have hmul : 0 ≤ M_slp * M₀ := mul_nonneg hMslp_ge (by linarith only [hM₀_ge])
    simp only [PiLp.zero_apply, sub_zero] at hzd
    change dist z 0 < 1 + 2 * M₀ + 2 * M_slp * M₀; linarith only [hz1, hzd, hmul, hM₀_ge]
  · rcases hins with hcup | hcap
    · exact cup_interior_ext_bound Q hM₀_ge hMslp_ge hQ_bound hslp_bound hCQ hCcard q ha hb hcup
    · have hdist_refl : dist (planarReflectY q) 0 = dist q 0 := by
        have hsq : dist (planarReflectY q) 0 ^ 2 = dist q 0 ^ 2 := by
          rw [dist_sq_eq, dist_sq_eq]; simp [planarReflectY_apply_zero, planarReflectY_apply_one]
        rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq dist_nonneg]
      rw [← hdist_refl]
      exact cup_interior_ext_bound (Q.image planarReflectY) hM₀_ge hMslp_ge
        (fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          simpa [planarReflectY_apply_zero, planarReflectY_apply_one] using hQ_bound w hw)
        (fun u hu v hv ↦ by
          rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
          simpa [planarSlope_planarReflectY] using hslp_bound u₀ hu₀ v₀ hv₀)
        (by simp only [Finset.coe_image]; exact Set.image_mono hCQ)
        (by rwa [Finset.card_image_of_injective _ planarReflectY_injective]) (planarReflectY q)
        ⟨planarReflectY ha.choose, Finset.mem_image_of_mem _ ha.choose_spec.1,
          by simpa [planarReflectY_apply_zero] using ha.choose_spec.2⟩
        ⟨planarReflectY hb.choose, Finset.mem_image_of_mem _ hb.choose_spec.1,
          by simpa [planarReflectY_apply_zero] using hb.choose_spec.2⟩
        (by rw [← Finset.image_insert, isCup_image_planarReflectY_iff]; exact hcap)

private lemma gonConfig_height_bounds {n : ℕ} (hn : 5 ≤ n) {eps delta : ℝ}
    (hdelta_lt : delta < eps) (heps_small : eps < 1 / (16 * (n : ℝ) ^ 2))
    {blocks : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : ∀ i, IsPlanarGeneric (blocks i : Set (EuclideanSpace ℝ (Fin 2))))
    (hin : ∀ i, ∀ x ∈ blocks i, dist x (gonCenter i) < delta)
    (hslope : ∀ i, ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y → |planarSlope x y| < eps) :
    (∀ i j : Fin (n - 1), i < j →
      ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y → ∀ z ∈ blocks j, StrictAboveLine x y z) ∧
    (∀ i j : Fin (n - 1), i < j →
      ∀ x ∈ blocks j, ∀ y ∈ blocks j, x ≠ y → ∀ z ∈ blocks i, StrictBelowLine x y z) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have heps_half : eps < 1 / 2 :=
    lt_trans heps_small (one_div_lt_one_div_of_lt (by norm_num) (by nlinarith only [hn5]))
  have heps_n : (n + 2) * eps < 3 := by
    have h1 := mul_lt_mul_of_pos_left heps_small (by positivity : 0 < (n : ℝ) + 2)
    rw [mul_one_div, lt_div_iff₀ (by positivity)] at h1; nlinarith only [h1, hn5]
  have hsq_gap : ∀ {a b : Fin (n - 1)}, a < b →
      ((a.1 + 1 : ℕ) : ℝ) ^ 2 + 3 ≤ ((b.1 + 1 : ℕ) : ℝ) ^ 2 := fun {a b} hab ↦ by
    have h1 : ((a.1 + 1 : ℕ) : ℝ) + 1 ≤ ((b.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a.1 + 2 ≤ b.1 + 1)
    have h2 : (1 : ℝ) ≤ ((a.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a.1 + 1)
    nlinarith only [h1, h2]
  have hline_gap : ∀ i j : Fin (n - 1), ∀ x ∈ blocks i, ∀ y ∈ blocks i, x ≠ y →
      ∀ z ∈ blocks j, |planarSlope x y * (z 0 - x 0)| < eps * n := fun i j x hx y hy hxy z hz ↦ by
    have hxs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin i x hx) hdelta_lt)
    have hzs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin j z hz) hdelta_lt)
    have hi1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
    have hin_le : ((i.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i.1 + 1 ≤ n)
    have hj1 : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j.1 + 1)
    have hjn_le : ((j.1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j.1 + 1 ≤ n)
    have hxa := abs_lt.mp (by simpa only [gonCenter_apply_zero] using hxs.1)
    have hza := abs_lt.mp (by simpa only [gonCenter_apply_zero] using hzs.1)
    have hdx : |z 0 - x 0| ≤ n := by
      rw [abs_le]
      constructor <;>
        linarith only [hxa.1, hxa.2, hza.1, hza.2, hi1, hin_le, hj1, hjn_le, heps_half]
    calc |planarSlope x y * (z 0 - x 0)| = |planarSlope x y| * |z 0 - x 0| := abs_mul _ _
      _ ≤ |planarSlope x y| * n := mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
      _ < eps * n := mul_lt_mul_of_pos_right (hslope i x hx y hy hxy) (by positivity)
  refine ⟨fun i j hij x hx y hy hxy z hz ↦ ?_, fun i j hij x hx y hy hxy z hz ↦ ?_⟩
  · refine strictAboveLine_iff.mpr ⟨(hgen i).fst_ne hx hy hxy, ?_⟩
    have hxs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin i x hx) hdelta_lt)
    have hzs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin j z hz) hdelta_lt)
    have hx1 := (abs_lt.mp (by simpa only [gonCenter_apply_one] using hxs.2)).2
    have hz1 := (abs_lt.mp (by simpa only [gonCenter_apply_one] using hzs.2)).1
    have hlg := (abs_lt.mp (hline_gap i j x hx y hy hxy z hz)).2
    linarith only [hsq_gap hij, heps_n, hx1, hz1, hlg]
  · refine strictBelowLine_iff.mpr ⟨(hgen j).fst_ne hx hy hxy, ?_⟩
    have hxs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin j x hx) hdelta_lt)
    have hzs := abs_coord_sub_lt_of_dist_lt (lt_trans (hin i z hz) hdelta_lt)
    have hx1 := (abs_lt.mp (by simpa only [gonCenter_apply_one] using hxs.2)).1
    have hz1 := (abs_lt.mp (by simpa only [gonCenter_apply_one] using hzs.2)).2
    have hlg := (abs_lt.mp (hline_gap j i x hx y hy hxy z hz)).1
    linarith only [hsq_gap hij, heps_n, hx1, hz1, hlg]

private lemma gonConfig_slope_near {n_r : ℝ} (hn5 : 5 ≤ n_r) {delta : ℝ}
    (hdelta_pos : 0 < delta) (a b : EuclideanSpace ℝ (Fin 2)) (xa xb : ℝ)
    (hsum0 : 0 ≤ xa + xb) (hsum2n : xa + xb ≤ 2 * n_r) (hdx : 1 / 2 < b 0 - a 0)
    (h1 : |a 0 - xa| < delta) (h2 : |a 1 - xa ^ 2| < delta)
    (h3 : |b 0 - xb| < delta) (h4 : |b 1 - xb ^ 2| < delta) :
    |planarSlope a b - (xa + xb)| < 10 * n_r * delta := by
  have hnum_eq : (b 1 - a 1) - (xa + xb) * (b 0 - a 0) =
      (b 1 - xb ^ 2) - (a 1 - xa ^ 2) - (xa + xb) * ((b 0 - xb) - (a 0 - xa)) := by ring
  have hnum_abs : |(b 1 - a 1) - (xa + xb) * (b 0 - a 0)| < 5 * n_r * delta := by
    rw [hnum_eq]
    have ha1 := abs_sub (b 1 - xb ^ 2) (a 1 - xa ^ 2)
    have ha2 := abs_sub (b 0 - xb) (a 0 - xa)
    have htri := abs_sub ((b 1 - xb ^ 2) - (a 1 - xa ^ 2))
      ((xa + xb) * ((b 0 - xb) - (a 0 - xa)))
    rw [abs_mul, abs_of_nonneg hsum0] at htri
    have hmul := mul_le_mul hsum2n
      (by linarith only [ha2, h1, h3] : |(b 0 - xb) - (a 0 - xa)| ≤ 2 * delta)
      (abs_nonneg _) (by positivity)
    have hdn : 2 * delta < n_r * delta :=
      mul_lt_mul_of_pos_right (by linarith only [hn5]) hdelta_pos
    linarith only [ha1, h2, h4, htri, hmul, hdn]
  have hdiv_eq : planarSlope a b - (xa + xb) =
      ((b 1 - a 1) - (xa + xb) * (b 0 - a 0)) / (b 0 - a 0) := by
    rw [planarSlope_def]; field_simp [(by linarith only [hdx] : b 0 - a 0 ≠ 0)]
  rw [hdiv_eq, abs_div, abs_of_pos (by linarith only [hdx] : 0 < b 0 - a 0),
    div_lt_iff₀ (by linarith only [hdx] : 0 < b 0 - a 0)]
  calc |(b 1 - a 1) - (xa + xb) * (b 0 - a 0)| < 5 * n_r * delta := hnum_abs
    _ = 10 * n_r * delta * (1 / 2) := by ring
    _ < 10 * n_r * delta * (b 0 - a 0) := mul_lt_mul_of_pos_left hdx (by positivity)

private lemma gonConfig_inter_dist_real {n_r eps delta xip1 y0 y1 z0 z1 u0 u1 m₁ m₂ : ℝ}
    (hn5 : 5 ≤ n_r) (heps_pos : 0 < eps) (hdelta_pos : 0 < delta)
    (hdelta_eq : delta = eps / (64 * n_r ^ 2)) (h10n_delta : 10 * n_r * delta < 1 / 2)
    (hm_gap : 1 < m₂ - m₁) (hm1_abs : |m₁| ≤ 3 * n_r) (hm2_abs : |m₂| ≤ 3 * n_r)
    (hy0 : |xip1 - y0| < delta) (hz0 : |xip1 - z0| < delta)
    (hy1 : |y1 - xip1 ^ 2| < delta) (hz1 : |z1 - xip1 ^ 2| < delta)
    (hu1_eq1 : u1 = y1 + m₁ * (u0 - y0)) (hu1_eq2 : u1 = z1 + m₂ * (u0 - z0)) :
    |u0 - xip1| + |u1 - xip1 ^ 2| < eps := by
  have _ := h10n_delta
  have hsq_n : n_r ≤ n_r ^ 2 := by nlinarith only [hn5]
  have hn25 : 25 ≤ n_r ^ 2 := by nlinarith only [hn5]
  have hm1_mul : |m₁ * (xip1 - y0)| ≤ 3 * n_r * delta := by
    rw [abs_mul]; exact mul_le_mul hm1_abs hy0.le (abs_nonneg _) (by positivity)
  have hm2_mul : |m₂ * (xip1 - z0)| ≤ 3 * n_r * delta := by
    rw [abs_mul]; exact mul_le_mul hm2_abs hz0.le (abs_nonneg _) (by positivity)
  have hu0_eq : (m₂ - m₁) * (u0 - xip1) =
      (y1 - xip1 ^ 2) - (z1 - xip1 ^ 2) + m₁ * (xip1 - y0) - m₂ * (xip1 - z0) := by
    linarith only [hu1_eq1, hu1_eq2]
  have hrhs : |(m₂ - m₁) * (u0 - xip1)| < (2 + 6 * n_r) * delta := by
    rw [hu0_eq]
    have ha1 := abs_sub (y1 - xip1 ^ 2) (z1 - xip1 ^ 2)
    have ha2 := abs_add_le ((y1 - xip1 ^ 2) - (z1 - xip1 ^ 2)) (m₁ * (xip1 - y0))
    have ha3 := abs_sub (((y1 - xip1 ^ 2) - (z1 - xip1 ^ 2)) + m₁ * (xip1 - y0))
      (m₂ * (xip1 - z0))
    linarith only [ha1, ha2, ha3, hy1, hz1, hm1_mul, hm2_mul]
  rw [abs_mul, abs_of_pos (by linarith only [hm_gap])] at hrhs
  have hmul1 := mul_le_mul_of_nonneg_right hm_gap.le (abs_nonneg (u0 - xip1))
  have hmul2 := mul_lt_mul_of_pos_right (by linarith only [hn5] : 2 + 6 * n_r < 7 * n_r) hdelta_pos
  have hu0_abs : |u0 - xip1| < 7 * n_r * delta := by linarith only [hrhs, hmul1, hmul2]
  have heq : u1 - xip1 ^ 2 = (y1 - xip1 ^ 2) + m₁ * ((u0 - xip1) + (xip1 - y0)) := by
    rw [hu1_eq1]; ring
  have hadd_u : |(u0 - xip1) + (xip1 - y0)| < (7 * n_r + 1) * delta := by
    have ha := abs_add_le (u0 - xip1) (xip1 - y0); linarith only [ha, hu0_abs, hy0]
  have hm1_u : |m₁ * ((u0 - xip1) + (xip1 - y0))| ≤ 3 * n_r * ((7 * n_r + 1) * delta) := by
    rw [abs_mul]; exact mul_le_mul hm1_abs hadd_u.le (abs_nonneg _) (by positivity)
  have h25 := mul_lt_mul_of_pos_right
    (by linarith only [hn25, hsq_n] : 1 + 3 * n_r + 21 * n_r ^ 2 < 25 * n_r ^ 2) hdelta_pos
  have ha_u1 : |u1 - xip1 ^ 2| ≤ |y1 - xip1 ^ 2| + |m₁ * ((u0 - xip1) + (xip1 - y0))| := by
    rw [heq]; exact abs_add_le _ _
  have hu1_abs : |u1 - xip1 ^ 2| < 25 * n_r ^ 2 * delta := by
    nlinarith only [ha_u1, hy1, hm1_u, h25]
  have h7n := mul_le_mul_of_nonneg_right (by linarith only [hsq_n] : 7 * n_r ≤ 7 * n_r ^ 2)
    hdelta_pos.le
  have h32_eps : 32 * n_r ^ 2 * delta < eps := by
    have : 32 * n_r ^ 2 * (eps / (64 * n_r ^ 2)) = eps / 2 := by
      field_simp [(by positivity : n_r ≠ 0)]; ring
    rw [hdelta_eq, this]; linarith only [heps_pos]
  linarith only [hu0_abs, hu1_abs, h7n, h32_eps]

private lemma gonConfig_inter_in_ball {n : ℕ} (hn : 5 ≤ n) {eps delta : ℝ}
    (heps_pos : 0 < eps) (hdelta_pos : 0 < delta) (heps_small : eps < 1 / (16 * (n : ℝ) ^ 2))
    (hdelta_eq : delta = eps / (64 * (n : ℝ) ^ 2))
    {blocks : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hin : ∀ i, ∀ x ∈ blocks i, dist x (gonCenter i) < delta) :
    ∀ (i : ℕ) (hi : i + 2 < n - 1),
      ∀ x ∈ blocks ⟨i, by omega⟩, ∀ y ∈ blocks ⟨i + 1, by omega⟩,
      ∀ z ∈ blocks ⟨i + 1, by omega⟩, ∀ w ∈ blocks ⟨i + 2, hi⟩,
      ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ line[ℝ, x, y] → u ∈ line[ℝ, z, w] →
      dist u (gonCenter (n := n) ⟨i + 1, by omega⟩) < eps := by
  intro i hi x hx y hy z hz w hw u huxy huzw
  have hgc : ∀ (k : ℕ) (hk : k < n - 1),
      ∀ v ∈ blocks ⟨k, hk⟩,
        |v 0 - ((k : ℝ) + 1)| < delta ∧ |v 1 - ((k : ℝ) + 1) ^ 2| < delta := by
    intro k hk v hv
    have hs := abs_coord_sub_lt_of_dist_lt (hin ⟨k, hk⟩ v hv)
    rwa [gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one] at hs
  have hx_s := hgc i (by omega) x hx
  have hy_s : |y 0 - ((i : ℝ) + 2)| < delta ∧ |y 1 - ((i : ℝ) + 2) ^ 2| < delta := by
    have h := hgc (i + 1) (by omega) y hy; push_cast at h; ring_nf at h ⊢; exact h
  have hz_s : |z 0 - ((i : ℝ) + 2)| < delta ∧ |z 1 - ((i : ℝ) + 2) ^ 2| < delta := by
    have h := hgc (i + 1) (by omega) z hz; push_cast at h; ring_nf at h ⊢; exact h
  have hw_s : |w 0 - ((i : ℝ) + 3)| < delta ∧ |w 1 - ((i : ℝ) + 3) ^ 2| < delta := by
    have h := hgc (i + 2) hi w hw; push_cast at h; ring_nf at h ⊢; exact h
  have hxi_le : (i : ℝ) + 3 ≤ n := by
    have h1 : ((i + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i + 3 ≤ n)
    push_cast at h1; exact h1
  have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hsum1 : 0 ≤ ((i : ℝ) + 1) + ((i : ℝ) + 2) ∧ ((i : ℝ) + 1) + ((i : ℝ) + 2) ≤ 2 * n :=
    ⟨by linarith only [hi_nn], by linarith only [hxi_le]⟩
  have hsum2 : 0 ≤ ((i : ℝ) + 2) + ((i : ℝ) + 3) ∧ ((i : ℝ) + 2) + ((i : ℝ) + 3) ≤ 2 * n :=
    ⟨by linarith only [hi_nn], by linarith only [hxi_le]⟩
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hdelta_tiny : delta < 1 / (1024 * (n : ℝ) ^ 4) := by
    rw [hdelta_eq, div_lt_iff₀ (by positivity)]
    calc eps < 1 / (16 * (n : ℝ) ^ 2) := heps_small
      _ = (1 / (1024 * (n : ℝ) ^ 4)) * (64 * (n : ℝ) ^ 2) := by field_simp; ring
  have hdelta_q : delta < 1 / 4 := lt_trans hdelta_tiny (by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    have h25 : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn5]
    nlinarith only [h25])
  have hx1 := (abs_lt.mp hx_s.1).2; have hy1 := (abs_lt.mp hy_s.1).1
  have hz1 := (abs_lt.mp hz_s.1).2; have hw1 := (abs_lt.mp hw_s.1).1
  have hxy0 : 1 / 2 < y 0 - x 0 := by linarith only [hx1, hy1, hdelta_q]
  have hzw0 : 1 / 2 < w 0 - z 0 := by linarith only [hz1, hw1, hdelta_q]
  have hu1_eq1 : u 1 = y 1 + planarSlope x y * (u 0 - y 0) := by
    rw [(mem_spannedLine_iff_of_ne (by linarith only [hxy0] : x 0 ≠ y 0)).mp huxy, planarSlope_def]
    field_simp [(by linarith only [hxy0] : y 0 - x 0 ≠ 0)]; ring
  have hu1_eq2 : u 1 = z 1 + planarSlope z w * (u 0 - z 0) :=
    (mem_spannedLine_iff_of_ne (by linarith only [hzw0] : z 0 ≠ w 0)).mp huzw
  have hm1_diff := gonConfig_slope_near hn5 hdelta_pos x y ((i : ℝ) + 1) ((i : ℝ) + 2)
    hsum1.1 hsum1.2 hxy0 hx_s.1 hx_s.2 hy_s.1 hy_s.2
  have hm2_diff := gonConfig_slope_near hn5 hdelta_pos z w ((i : ℝ) + 2) ((i : ℝ) + 3)
    hsum2.1 hsum2.2 hzw0 hz_s.1 hz_s.2 hw_s.1 hw_s.2
  have h10n_delta : 10 * (n : ℝ) * delta < 1 / 2 := by
    have hmul : delta * (1024 * (n : ℝ) ^ 4) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (by simpa only [one_div] using hdelta_tiny)
    have h53 : (125 : ℝ) ≤ (n : ℝ) ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hn5 3)
    have hbound : 10 * (n : ℝ) * delta * (1024 * (n : ℝ) ^ 4) <
        (1 / 2) * (1024 * (n : ℝ) ^ 4) := by
      calc 10 * (n : ℝ) * delta * (1024 * (n : ℝ) ^ 4)
          = 10 * (n : ℝ) * (delta * (1024 * (n : ℝ) ^ 4)) := by ring
        _ < 10 * (n : ℝ) * 1 := mul_lt_mul_of_pos_left hmul (by positivity)
        _ < 512 * (n : ℝ) * 125 := by linarith only [hn5]
        _ ≤ 512 * (n : ℝ) * (n : ℝ) ^ 3 := by gcongr
        _ = (1 / 2) * (1024 * (n : ℝ) ^ 4) := by ring
    exact lt_of_mul_lt_mul_right hbound (by positivity)
  have hm1a := abs_lt.mp hm1_diff; have hm2a := abs_lt.mp hm2_diff
  have hm_gap : 1 < planarSlope z w - planarSlope x y := by
    linarith only [hm1a.2, hm2a.1, h10n_delta]
  have hm1_abs : |planarSlope x y| ≤ 3 * n := by
    rw [abs_le]; constructor <;>
      linarith only [hm1a.1, hm1a.2, hsum1.1, hsum1.2, h10n_delta, hn5]
  have hm2_abs : |planarSlope z w| ≤ 3 * n := by
    rw [abs_le]; constructor <;>
      linarith only [hm2a.1, hm2a.2, hsum2.1, hsum2.2, h10n_delta, hn5]
  have hy0c : |((i : ℝ) + 2) - y 0| < delta := by simpa [abs_sub_comm] using hy_s.1
  have hz0c : |((i : ℝ) + 2) - z 0| < delta := by simpa [abs_sub_comm] using hz_s.1
  have hsum_lt := gonConfig_inter_dist_real hn5 heps_pos hdelta_pos hdelta_eq h10n_delta hm_gap
    hm1_abs hm2_abs hy0c hz0c hy_s.2 hz_s.2 hu1_eq1 hu1_eq2
  have hle_sum := dist_le_abs_sub_add u (gonCenter (n := n) ⟨i + 1, by omega⟩)
  rw [gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one] at hle_sum
  push_cast at hle_sum
  rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring] at hle_sum
  exact lt_of_le_of_lt hle_sum hsum_lt

private lemma isCapSeq_planarVertShear_comp {m : ℕ} (s : ℝ)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : IsCapSeq p) :
    IsCapSeq (planarVertShear s ∘ p) := by
  refine ⟨fun i j hij ↦ by simpa [planarVertShear_apply_zero] using hp.1 hij, fun i hi ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [planarSlope_planarVertShear s (hp.1 (Fin.mk_lt_mk.mpr (by omega) :
      (⟨i + 1, by omega⟩ : Fin m) < ⟨i + 2, hi⟩)).ne,
    planarSlope_planarVertShear s (hp.1 (Fin.mk_lt_mk.mpr (by omega) :
      (⟨i, by omega⟩ : Fin m) < ⟨i + 1, by omega⟩)).ne]
  linarith only [hp.2 i hi]

private lemma isCupSeq_planarVertShear_comp {m : ℕ} (s : ℝ)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p) :
    IsCupSeq (planarVertShear s ∘ p) := by
  refine ⟨fun i j hij ↦ by simpa [planarVertShear_apply_zero] using hp.1 hij, fun i hi ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [planarSlope_planarVertShear s (hp.1 (Fin.mk_lt_mk.mpr (by omega) :
      (⟨i, by omega⟩ : Fin m) < ⟨i + 1, by omega⟩)).ne,
    planarSlope_planarVertShear s (hp.1 (Fin.mk_lt_mk.mpr (by omega) :
      (⟨i + 1, by omega⟩ : Fin m) < ⟨i + 2, hi⟩)).ne]
  linarith only [hp.2 i hi]

private lemma exists_shear_cap_open_down {m : ℕ} (hm : 3 ≤ m)
    {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : IsVeryGeneric (P₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hsat : IsCupCapSaturated 3 (m + 1) P₀) :
    ∃ P₁ : Finset (EuclideanSpace ℝ (Fin 2)),
      P₁.card = P₀.card ∧
      IsVeryGeneric (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapSaturated 3 (m + 1) P₁ ∧
      ∃ p : Fin m → EuclideanSpace ℝ (Fin 2),
        Set.range p = (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCapSeq p ∧
        0 < planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ∧
        planarSlope (p ⟨m - 2, by omega⟩) (p ⟨m - 1, by omega⟩) < 0 := by
  classical
  have hcapP₀ : IsCap P₀ :=
    (not_hasCup_three_iff_isCap hsat.isPlanarGeneric).mp hsat.isCupCapFree.1
  have hle_m : P₀.card ≤ m := by
    by_contra hgt
    have hm1 : m + 1 ≤ P₀.card := by omega
    exact hsat.isCupCapFree.2 (HasCap.anti_length ⟨P₀, Subset.rfl, rfl, hcapP₀⟩ hm1)
  have hge_m : m ≤ P₀.card := by
    have hs := hsat.satCupCap_le_card
    have hsmall : satCupCap 3 (m + 1) = ramCupCap 3 (m + 1) :=
      satCupCap_eq_ramCupCap_small (by omega) (by omega) (Or.inl le_rfl)
    have hram : ramCupCap 3 (m + 1) = m := by
      rw [ramCupCap_eq (by omega) (by omega), show 3 + (m + 1) - 4 = m by omega,
        show 3 - 2 = 1 by omega, Nat.choose_one_right]
    linarith [hs, hsmall, hram]
  have hcard : P₀.card = m := by omega
  obtain ⟨p₀, hp₀_range, hp₀_cap⟩ := isCap_iff.mp hcapP₀
  let q₀ : Fin m → EuclideanSpace ℝ (Fin 2) := p₀ ∘ Fin.cast hcard.symm
  have hq₀_range : Set.range q₀ = (P₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hrc : Set.range (Fin.cast hcard.symm) = Set.univ :=
      Set.eq_univ_of_forall fun i ↦ ⟨Fin.cast hcard i, by simp⟩
    rw [Set.range_comp, hrc, Set.image_univ, hp₀_range]
  have hq₀_cap : IsCapSeq q₀ :=
    hp₀_cap.comp_orderEmbedding (Fin.castOrderIso hcard.symm).toOrderEmbedding
  let sL := planarSlope (q₀ ⟨0, by omega⟩) (q₀ ⟨1, by omega⟩)
  let sR := planarSlope (q₀ ⟨m - 2, by omega⟩) (q₀ ⟨m - 1, by omega⟩)
  have hlt_slp : sR < sL := hq₀_cap.planarSlope_lt_of_le
    (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega) : (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩)
    (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
    (fun h ↦ by have := congrArg (fun x ↦ x.2.1) h; simp at this; omega)
  let shift : ℝ := -(sL + sR) / 2
  let P₁ := P₀.image (planarVertShear shift)
  refine ⟨P₁, Finset.card_image_of_injective _ (planarVertShear_injective shift), ?_, ?_,
    planarVertShear shift ∘ q₀, ?_, isCapSeq_planarVertShear_comp shift hq₀_cap, ?_, ?_⟩
  · rw [Finset.coe_image, isVeryGeneric_image_planarVertShear_iff]; exact hvery
  · exact (isCupCapSaturated_image_planarVertShear_iff shift P₀).mpr hsat
  · rw [Set.range_comp, hq₀_range, Finset.coe_image]
  · simp only [Function.comp_apply]
    rw [planarSlope_planarVertShear shift (hq₀_cap.1 (Fin.mk_lt_mk.mpr (by omega) :
        (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩)).ne]
    dsimp [shift]; linarith only [hlt_slp]
  · simp only [Function.comp_apply]
    rw [planarSlope_planarVertShear shift (hq₀_cap.1 (Fin.mk_lt_mk.mpr (by omega) :
        (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩)).ne]
    dsimp [shift]; linarith only [hlt_slp]

private lemma exists_shear_cup_open_up {m : ℕ} (hm : 3 ≤ m)
    {P₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : IsVeryGeneric (P₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (hsat : IsCupCapSaturated (m + 1) 3 P₀) :
    ∃ P₁ : Finset (EuclideanSpace ℝ (Fin 2)),
      P₁.card = P₀.card ∧
      IsVeryGeneric (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCupCapSaturated (m + 1) 3 P₁ ∧
      ∃ q : Fin m → EuclideanSpace ℝ (Fin 2),
        Set.range q = (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupSeq q ∧
        planarSlope (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) < 0 ∧
        0 < planarSlope (q ⟨m - 2, by omega⟩) (q ⟨m - 1, by omega⟩) := by
  classical
  have hrefl_eq : (planarReflectY : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      planarAnisoScale 1 (-1) := by
    ext z k; fin_cases k <;> simp [planarReflectY_def, planarAnisoScale_def]
  have hvery_r : IsVeryGeneric ((P₀.image planarReflectY : Finset _) : Set _) := by
    rw [Finset.coe_image, hrefl_eq, isVeryGeneric_image_planarAnisoScale_iff one_ne_zero
      (by norm_num)]
    exact hvery
  have hsat_r : IsCupCapSaturated 3 (m + 1) (P₀.image planarReflectY) :=
    (isCupCapSaturated_image_planarReflectY_iff P₀).mpr hsat
  obtain ⟨Q₁, hQcard, hQvery, hQsat, p, hp_range, hp_cap, hL, hR⟩ :=
    exists_shear_cap_open_down hm hvery_r hsat_r
  refine ⟨Q₁.image planarReflectY, ?_, ?_, ?_, planarReflectY ∘ p, ?_,
    (isCupSeq_planarReflectY_comp_iff p).mpr hp_cap, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ planarReflectY_injective, hQcard,
      Finset.card_image_of_injective _ planarReflectY_injective]
  · rw [Finset.coe_image, hrefl_eq, isVeryGeneric_image_planarAnisoScale_iff one_ne_zero
      (by norm_num)]
    exact hQvery
  · exact (isCupCapSaturated_image_planarReflectY_iff Q₁).mpr hQsat
  · rw [Set.range_comp, hp_range, Finset.coe_image]
  · simpa [planarSlope_planarReflectY] using hL
  · simpa [planarSlope_planarReflectY] using hR

private lemma isCapSeq_affine_scale_add {m : ℕ} {δ₁ α : ℝ} (hδ₁ : 0 < δ₁) (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin 2)) {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : IsCapSeq p) :
    IsCapSeq ((fun z ↦ planarAnisoScale α α (planarAnisoScale 1 δ₁ z) + c) ∘ p) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ planarAnisoScale α α (planarAnisoScale 1 δ₁ z) + c
  have hslp : ∀ u v, planarSlope (f u) (f v) = δ₁ * planarSlope u v := fun u v ↦ by
    dsimp [f]; rw [planarSlope_add_right, planarSlope_planarAnisoScale, div_self hα.ne',
      one_mul, planarSlope_planarAnisoScale, div_one]
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · change f (p i) 0 < f (p j) 0
    simp only [f, PiLp.add_apply, planarAnisoScale_apply_zero, one_mul]
    linarith only [mul_lt_mul_of_pos_left (hp.1 hij) hα]
  · change planarSlope (f (p ⟨i + 1, by omega⟩)) (f (p ⟨i + 2, hi⟩)) <
      planarSlope (f (p ⟨i, by omega⟩)) (f (p ⟨i + 1, by omega⟩))
    rw [hslp, hslp]
    exact mul_lt_mul_of_pos_left (hp.2 i hi) hδ₁

private lemma isCupSeq_affine_scale_add {m : ℕ} {δ₁ α : ℝ} (hδ₁ : 0 < δ₁) (hα : 0 < α)
    (c : EuclideanSpace ℝ (Fin 2)) {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : IsCupSeq p) :
    IsCupSeq ((fun z ↦ planarAnisoScale α α (planarAnisoScale 1 δ₁ z) + c) ∘ p) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ planarAnisoScale α α (planarAnisoScale 1 δ₁ z) + c
  have hslp : ∀ u v, planarSlope (f u) (f v) = δ₁ * planarSlope u v := fun u v ↦ by
    dsimp [f]; rw [planarSlope_add_right, planarSlope_planarAnisoScale, div_self hα.ne',
      one_mul, planarSlope_planarAnisoScale, div_one]
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · change f (p i) 0 < f (p j) 0
    simp only [f, PiLp.add_apply, planarAnisoScale_apply_zero, one_mul]
    linarith only [mul_lt_mul_of_pos_left (hp.1 hij) hα]
  · change planarSlope (f (p ⟨i, by omega⟩)) (f (p ⟨i + 1, by omega⟩)) <
      planarSlope (f (p ⟨i + 1, by omega⟩)) (f (p ⟨i + 2, hi⟩))
    rw [hslp, hslp]
    exact mul_lt_mul_of_pos_left (hp.2 i hi) hδ₁

/-- **Existence of the `GonConfig` construction package (`main.tex:806-821`)**: given `n ≥ 5`,
very generic `(i + 2, n - i)`-cup-cap-saturated sets `P₀ i` for `i : Fin (n - 1)`, and any
target precision `eps_bound > 0`, there exists a `GonConfig n` with `cfg.eps < eps_bound` and
`(cfg.blocks i).card = (P₀ i).card` for every `i`. -/
theorem exists_gonConfig {n : ℕ} (hn : 5 ≤ n)
    {P₀ : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : ∀ i : Fin (n - 1), IsVeryGeneric (P₀ i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsat : ∀ i : Fin (n - 1), IsCupCapSaturated (i.1 + 2) (n - i.1) (P₀ i))
    {eps_bound : ℝ} (heps_bound : 0 < eps_bound) :
    ∃ cfg : GonConfig n, cfg.eps < eps_bound ∧
      ∀ i : Fin (n - 1), (cfg.blocks i).card = (P₀ i).card := by
  classical
  let eps : ℝ := min (eps_bound / 2) (1 / (32 * (n : ℝ) ^ 2))
  have heps_pos : 0 < eps := lt_min (half_pos heps_bound) (by positivity)
  have heps_lt_bound : eps < eps_bound :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self heps_bound)
  have heps_small : eps < 1 / (16 * (n : ℝ) ^ 2) := by
    have h1 : eps ≤ 1 / (32 * (n : ℝ) ^ 2) := min_le_right _ _
    have h2 : (1 : ℝ) / (32 * (n : ℝ) ^ 2) < 1 / (16 * (n : ℝ) ^ 2) := by gcongr; norm_num
    exact lt_of_le_of_lt h1 h2
  let delta : ℝ := eps / (64 * (n : ℝ) ^ 2)
  have hdelta_pos : 0 < delta := by positivity
  have hdelta_lt : delta < eps := by
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_lt_self heps_pos (by nlinarith only [hn5])
  have hdelta_small : 64 * (n : ℝ) ^ 2 * delta ≤ eps := by
    dsimp [delta]; rw [mul_div_cancel₀ _ (by positivity)]
  have hblock_exists : ∀ i : Fin (n - 1),
      ∃ B : Finset (EuclideanSpace ℝ (Fin 2)),
        B.card = (P₀ i).card ∧
        IsAngleCupCapSaturated (i.1 + 2) (n - i.1) (Real.pi / 3) B ∧
        (∀ x ∈ B, dist x (gonCenter i) < delta) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y → |planarSlope x y| < eps) ∧
        (∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
          (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B : Set _) → 3 ≤ C.card →
          (IsCup C ∨ IsCap C) → ∀ q : EuclideanSpace ℝ (Fin 2),
            (∃ a ∈ C, a 0 < q 0) → (∃ b ∈ C, q 0 < b 0) →
            (IsCup (insert q C) ∨ IsCap (insert q C)) → dist q (gonCenter i) < delta) ∧
        (i.1 = 0 → B = {gonCenter i}) ∧ (i.1 = n - 2 → B = {gonCenter i}) ∧
        (i.1 = 1 → ∃ p : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
          Set.range p = (B : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCapSeq p ∧
          0 < planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ∧
          planarSlope (p ⟨n - 4, by omega⟩) (p ⟨n - 3, by omega⟩) < 0) ∧
        (i.1 = n - 3 → ∃ q : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
          Set.range q = (B : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq q ∧
          planarSlope (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) < 0 ∧
          0 < planarSlope (q ⟨n - 4, by omega⟩) (q ⟨n - 3, by omega⟩)) := by
    intro i
    have hsing : ∀ (c : EuclideanSpace ℝ (Fin 2)),
        let S : Finset (EuclideanSpace ℝ (Fin 2)) := {c}
        (∀ x ∈ S, dist x c < delta) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → |planarSlope x y| < eps) ∧
        (∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
          (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (S : Set _) → 3 ≤ C.card →
          (IsCup C ∨ IsCap C) → ∀ q : EuclideanSpace ℝ (Fin 2),
            (∃ a ∈ C, a 0 < q 0) → (∃ b ∈ C, q 0 < b 0) →
            (IsCup (insert q C) ∨ IsCap (insert q C)) → dist q c < delta) := fun c ↦
      ⟨fun x hx ↦ by rw [Finset.mem_singleton] at hx; subst hx; simpa using hdelta_pos,
       fun x hx y hy hxy ↦ by
         rw [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy,
       fun C hCB hC3 ↦ by
         have := Finset.card_le_card (Finset.coe_subset.mp hCB); simp at this; omega⟩
    by_cases hi0 : i.1 = 0
    · have hcard1 := card_eq_one_of_isCupCapSaturated_two_left (l := n - i.1) (by omega)
        (by simpa [hi0] using hsat i)
      have hang : IsAngleCupCapSaturated (i.1 + 2) (n - i.1) (Real.pi / 3) {gonCenter i} := by
        rw [hi0, Nat.zero_add, Nat.sub_zero]
        exact isAngleCupCapSaturated_singleton_two_left (by omega) (Real.pi / 3) (gonCenter i)
      have hs := hsing (gonCenter i)
      exact ⟨{gonCenter i}, by simp [hcard1], hang, hs.1, hs.2.1, hs.2.2,
        fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · by_cases hil : i.1 = n - 2
      · have heq1 : n - i.1 = 2 := by omega
        have hcard1 := card_eq_one_of_isCupCapSaturated_two_right (k := i.1 + 2) (by omega)
          (by simpa [heq1] using hsat i)
        have hang : IsAngleCupCapSaturated (i.1 + 2) (n - i.1) (Real.pi / 3) {gonCenter i} := by
          rw [heq1]
          exact isAngleCupCapSaturated_singleton_two_right (by omega) (Real.pi / 3) (gonCenter i)
        have hs := hsing (gonCenter i)
        exact ⟨{gonCenter i}, by simp [hcard1], hang, hs.1, hs.2.1, hs.2.2,
          fun h ↦ absurd h hi0, fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
      · have hP₁_ex : ∃ P₁ : Finset (EuclideanSpace ℝ (Fin 2)),
            P₁.card = (P₀ i).card ∧
            IsVeryGeneric (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
            IsCupCapSaturated (i.1 + 2) (n - i.1) P₁ ∧
            (i.1 = 1 → ∃ p : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
              Set.range p = (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCapSeq p ∧
              0 < planarSlope (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) ∧
              planarSlope (p ⟨n - 4, by omega⟩) (p ⟨n - 3, by omega⟩) < 0) ∧
            (i.1 = n - 3 → ∃ q : Fin (n - 2) → EuclideanSpace ℝ (Fin 2),
              Set.range q = (P₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsCupSeq q ∧
              planarSlope (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) < 0 ∧
              0 < planarSlope (q ⟨n - 4, by omega⟩) (q ⟨n - 3, by omega⟩)) := by
          by_cases hi1 : i.1 = 1
          · have hsat' : IsCupCapSaturated 3 ((n - 2) + 1) (P₀ i) := by
              rw [show (3 : ℕ) = i.1 + 2 by omega, show (n - 2) + 1 = n - i.1 by omega]
              exact hsat i
            obtain ⟨P₁, hP₁c, hP₁v, hP₁s, p, hpr, hpc, hsl, hsr⟩ :=
              exists_shear_cap_open_down (m := n - 2) (by omega) (hvery i) hsat'
            have hP₁s' : IsCupCapSaturated (i.1 + 2) (n - i.1) P₁ := by
              rw [show i.1 + 2 = 3 by omega, show n - i.1 = (n - 2) + 1 by omega]
              exact hP₁s
            refine ⟨P₁, hP₁c, hP₁v, hP₁s', fun _ ↦ ⟨p, hpr, hpc, hsl, ?_⟩, fun h ↦ by omega⟩
            simpa only [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] using hsr
          · by_cases hin3 : i.1 = n - 3
            · have hsat' : IsCupCapSaturated ((n - 2) + 1) 3 (P₀ i) := by
                rw [show (n - 2) + 1 = i.1 + 2 by omega, show (3 : ℕ) = n - i.1 by omega]
                exact hsat i
              obtain ⟨P₁, hP₁c, hP₁v, hP₁s, q, hqr, hqc, hsl, hsr⟩ :=
                exists_shear_cup_open_up (m := n - 2) (by omega) (hvery i) hsat'
              have hP₁s' : IsCupCapSaturated (i.1 + 2) (n - i.1) P₁ := by
                rw [show i.1 + 2 = (n - 2) + 1 by omega, show n - i.1 = 3 by omega]
                exact hP₁s
              refine ⟨P₁, hP₁c, hP₁v, hP₁s', fun h ↦ absurd h hi1,
                fun _ ↦ ⟨q, hqr, hqc, hsl, ?_⟩⟩
              simpa only [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega]
                using hsr
            · exact ⟨P₀ i, rfl, hvery i, hsat i, fun h ↦ absurd h hi1, fun h ↦ absurd h hin3⟩
        obtain ⟨P₁, hP₁card, hP₁very, hP₁sat, hP₁cap, hP₁cup⟩ := hP₁_ex
        obtain ⟨δ₀, hδ₀_pos, hflat⟩ := exists_flatten_isAngleCupCapSaturated hP₁very hP₁sat
          (by positivity : (0 : ℝ) < Real.pi / 3) (by linarith only [Real.pi_pos])
        let M_slp : ℝ := ∑ u ∈ P₁, ∑ v ∈ P₁, |planarSlope u v|
        have hMslp_ge : 0 ≤ M_slp :=
          Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ abs_nonneg _
        let δ₁ : ℝ := min (δ₀ / 2) (eps / (M_slp + 1))
        have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀_pos) (by positivity)
        obtain ⟨hQcard, _, hQsat⟩ :=
          hflat δ₁ ⟨hδ₁_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)⟩
        let Q := P₁.image (planarAnisoScale 1 δ₁)
        obtain ⟨R, hR1, hQ_dist, hQ_ext⟩ := exists_cupCap_interior_ext_bound Q
        let α : ℝ := delta / (R + 1)
        have hα_pos : 0 < α := by positivity
        let B := (Q.image (planarAnisoScale α α)).image (· + gonCenter i)
        have hBcard : B.card = (P₀ i).card := by
          dsimp [B]; rw [Finset.card_image_of_injective _ (add_left_injective _),
            Finset.card_image_of_injective _ (planarAnisoScale_injective hα_pos.ne' hα_pos.ne'),
            hQcard, hP₁card]
        have hBsat : IsAngleCupCapSaturated (i.1 + 2) (n - i.1) (Real.pi / 3) B := by
          dsimp [B]; rwa [isAngleCupCapSaturated_image_add_right_iff,
            isAngleCupCapSaturated_image_uniformScale_iff hα_pos]
        have hdist_scale : ∀ z : EuclideanSpace ℝ (Fin 2),
            dist (planarAnisoScale α α z + gonCenter i) (gonCenter i) = α * dist z 0 := fun z ↦ by
          have hsq : dist (planarAnisoScale α α z + gonCenter i) (gonCenter i) ^ 2 =
              (α * dist z 0) ^ 2 := by
            rw [mul_pow, dist_sq_eq, dist_sq_eq]
            simp only [PiLp.add_apply, PiLp.zero_apply, add_sub_cancel_right, sub_zero,
              planarAnisoScale_apply_zero, planarAnisoScale_apply_one]; ring
          rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (mul_nonneg hα_pos.le dist_nonneg)]
        have hαR : α * R < delta := by
          dsimp [α]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hR1])]
          nlinarith only [hdelta_pos, hR1]
        have hBin : ∀ x ∈ B, dist x (gonCenter i) < delta := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨_, h1, rfl⟩
          rcases Finset.mem_image.mp h1 with ⟨z, hz, rfl⟩
          rw [hdist_scale z]; exact lt_trans (mul_lt_mul_of_pos_left (hQ_dist z hz) hα_pos) hαR
        have hBslope : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → |planarSlope x y| < eps := fun x hx y hy _ ↦ by
          rcases Finset.mem_image.mp hx with ⟨_, hx1, rfl⟩
          rcases Finset.mem_image.mp hx1 with ⟨_, hx2, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨_, hy1, rfl⟩
          rcases Finset.mem_image.mp hy1 with ⟨_, hy2, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨v, hv, rfl⟩
          rw [planarSlope_add_right, planarSlope_planarAnisoScale, div_self hα_pos.ne', one_mul,
            planarSlope_planarAnisoScale, div_one, abs_mul, abs_of_pos hδ₁_pos]
          have hle_slp : |planarSlope u v| ≤ M_slp :=
            (Finset.single_le_sum (fun x _ ↦ abs_nonneg (planarSlope u x)) hv).trans
              (Finset.single_le_sum
                (fun w _ ↦ Finset.sum_nonneg fun x _ ↦ abs_nonneg (planarSlope w x)) hu)
          calc δ₁ * |planarSlope u v| ≤ (eps / (M_slp + 1)) * M_slp :=
                mul_le_mul (min_le_right _ _) hle_slp (abs_nonneg _) (by positivity)
            _ < eps := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hMslp_ge])]
              nlinarith only [heps_pos, hMslp_ge]
        have hBext : ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
            (C : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B : Set _) → 3 ≤ C.card →
            (IsCup C ∨ IsCap C) → ∀ q : EuclideanSpace ℝ (Fin 2),
              (∃ a ∈ C, a 0 < q 0) → (∃ b ∈ C, q 0 < b 0) →
              (IsCup (insert q C) ∨ IsCap (insert q C)) → dist q (gonCenter i) < delta := by
          intro C hCB _ hCC q ha hb hins
          let invF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
            fun p ↦ planarAnisoScale α⁻¹ α⁻¹ (p - gonCenter i)
          have hinv_eq : ∀ z, invF (planarAnisoScale α α z + gonCenter i) = z := fun z ↦
            ext_fin_two.mpr ⟨by simp [invF, hα_pos.ne'], by simp [invF, hα_pos.ne']⟩
          have hfwd_eq : ∀ p, planarAnisoScale α α (invF p) + gonCenter i = p := fun p ↦
            ext_fin_two.mpr ⟨by simp [invF, hα_pos.ne'], by simp [invF, hα_pos.ne']⟩
          have hinj : Function.Injective invF := fun x y hxy ↦ by
            simpa [hfwd_eq] using congrArg (fun z ↦ planarAnisoScale α α z + gonCenter i) hxy
          have himg_cc : ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), (IsCup S ∨ IsCap S) →
              IsCup (S.image invF) ∨ IsCap (S.image invF) := fun S hS ↦ by
            have himgS : S.image invF =
                (S.image (· + (-gonCenter i))).image (planarAnisoScale α⁻¹ α⁻¹) := by
              ext z; simp only [Finset.mem_image, invF, sub_eq_add_neg]
              exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a + -gonCenter i, ⟨a, ha, rfl⟩, h⟩,
                fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
            rw [himgS]
            rcases hS with hcup | hcap
            · left; rwa [isCup_image_planarAnisoScale_iff (inv_pos.mpr hα_pos)
                (inv_pos.mpr hα_pos), isCup_image_add_right_iff]
            · right; rwa [isCap_image_planarAnisoScale_iff (inv_pos.mpr hα_pos)
                (inv_pos.mpr hα_pos), isCap_image_add_right_iff]
          let C₀ := C.image invF; let q₀ := invF q
          have hC₀Q : (C₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (Q : Set _) := fun w hw ↦ by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨p, hpC, rfl⟩
            rcases Finset.mem_image.mp (hCB hpC) with ⟨_, h1, rfl⟩
            rcases Finset.mem_image.mp h1 with ⟨z, hzQ, rfl⟩
            exact Finset.mem_coe.mpr (by rwa [hinv_eq])
          have hinv_lt : ∀ x y, x 0 < y 0 → invF x 0 < invF y 0 := fun x y hxy ↦ by
            simp only [invF, planarAnisoScale_apply_zero, PiLp.sub_apply]
            exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) (inv_pos.mpr hα_pos)
          have hq₀R := hQ_ext C₀ hC₀Q (by rwa [Finset.card_image_of_injective C hinj])
            (himg_cc C hCC) q₀
            ⟨invF ha.choose, Finset.mem_image_of_mem _ ha.choose_spec.1,
              hinv_lt _ _ ha.choose_spec.2⟩
            ⟨invF hb.choose, Finset.mem_image_of_mem _ hb.choose_spec.1,
              hinv_lt _ _ hb.choose_spec.2⟩
            (by simpa only [Finset.image_insert] using himg_cc (insert q C) hins)
          rw [← hfwd_eq q, hdist_scale q₀]
          exact lt_trans (mul_lt_mul_of_pos_left hq₀R hα_pos) hαR
        let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun z ↦ planarAnisoScale α α (planarAnisoScale 1 δ₁ z) + gonCenter i
        have hf_img : (B : Set (EuclideanSpace ℝ (Fin 2))) = f '' (P₁ : Set _) := by
          ext w
          simp only [B, Q, f, Finset.mem_coe, Finset.mem_image, Set.mem_image]
          exact ⟨fun ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩,
            fun ⟨a, ha, h⟩ ↦ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, h⟩⟩
        have hf_slp : ∀ u v, planarSlope (f u) (f v) = δ₁ * planarSlope u v := fun u v ↦ by
          dsimp [f]; rw [planarSlope_add_right, planarSlope_planarAnisoScale, div_self hα_pos.ne',
            one_mul, planarSlope_planarAnisoScale, div_one]
        refine ⟨B, hBcard, hBsat, hBin, hBslope, hBext, fun h ↦ absurd h hi0, fun h ↦ absurd h hil,
          fun hi1 ↦ ?_, fun hin3 ↦ ?_⟩
        · obtain ⟨p, hpr, hpc, hsl, hsr⟩ := hP₁cap hi1
          refine ⟨f ∘ p, by rw [hf_img, Set.range_comp, hpr],
            isCapSeq_affine_scale_add hδ₁_pos hα_pos (gonCenter i) hpc, ?_, ?_⟩
          · simp only [Function.comp_apply, hf_slp]; exact mul_pos hδ₁_pos hsl
          · simp only [Function.comp_apply, hf_slp]
            exact mul_neg_of_pos_of_neg hδ₁_pos hsr
        · obtain ⟨q, hqr, hqc, hsl, hsr⟩ := hP₁cup hin3
          refine ⟨f ∘ q, by rw [hf_img, Set.range_comp, hqr],
            isCupSeq_affine_scale_add hδ₁_pos hα_pos (gonCenter i) hqc, ?_, ?_⟩
          · simp only [Function.comp_apply, hf_slp]
            exact mul_neg_of_pos_of_neg hδ₁_pos hsl
          · simp only [Function.comp_apply, hf_slp]; exact mul_pos hδ₁_pos hsr
  choose blocks hcard_b hsat_b hin_b hslope_b hext_b hsleft_b hsright_b hcap_b hcup_b
    using hblock_exists
  obtain ⟨hheight_above, hheight_below⟩ := gonConfig_height_bounds hn hdelta_lt
    heps_small (fun i ↦ ((hsat_b i).isCupCapSaturated (by positivity)).isPlanarGeneric)
    hin_b hslope_b
  have hinter_in_ball := gonConfig_inter_in_ball hn heps_pos hdelta_pos heps_small rfl hin_b
  have hcap_od := hcap_b ⟨1, by omega⟩ rfl
  have hcup_ou := hcup_b ⟨n - 3, by omega⟩ rfl
  exact ⟨⟨blocks, eps, delta, hn, heps_pos, hdelta_pos, hdelta_lt, heps_small, hdelta_small,
    hsat_b, hin_b, hslope_b, hheight_above, hheight_below, hinter_in_ball, hext_b,
    hsleft_b, hsright_b, hcap_od, hcup_ou⟩, heps_lt_bound, hcard_b⟩

/-- Union of all blocks $P = \bigcup_{i=0}^{n-2} P_i$ in a `GonConfig n` (`main.tex:821`). -/
noncomputable def GonConfig.blocksUnion {n : ℕ} (cfg : GonConfig n) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.biUnion cfg.blocks

theorem GonConfig.blocksUnion_def {n : ℕ} (cfg : GonConfig n) :
    cfg.blocksUnion = Finset.univ.biUnion cfg.blocks := by
  rfl

theorem GonConfig.coe_blocksUnion {n : ℕ} (cfg : GonConfig n) :
    (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) =
      ⋃ i : Fin (n - 1), (cfg.blocks i : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p; simp [GonConfig.blocksUnion]

/-- Parabolic height hierarchy (`hsepX`, `habove`, `hbelow`, `hparab`) for `cfg.blocks`. -/
theorem GonConfig.height_hierarchy {n : ℕ} (cfg : GonConfig n) :
    (∀ {i j : Fin (n - 1)}, i < j → ∀ a ∈ cfg.blocks i, ∀ b ∈ cfg.blocks j, a 0 < b 0) ∧
    (∀ {i j : Fin (n - 1)}, i < j →
      ∀ a₁ ∈ cfg.blocks i, ∀ a₂ ∈ cfg.blocks i, a₁ ≠ a₂ →
        ∀ b ∈ cfg.blocks j, StrictAboveLine a₁ a₂ b) ∧
    (∀ {i j : Fin (n - 1)}, i < j →
      ∀ b₁ ∈ cfg.blocks j, ∀ b₂ ∈ cfg.blocks j, b₁ ≠ b₂ →
        ∀ a ∈ cfg.blocks i, StrictBelowLine b₁ b₂ a) ∧
    (∀ {i j k : Fin (n - 1)}, i < j → j < k →
      ∀ a ∈ cfg.blocks i, ∀ b ∈ cfg.blocks j, ∀ c ∈ cfg.blocks k, StrictBelowLine a c b) := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast cfg.hn
  have hdx : 2 * cfg.delta < 1 := by
    have h1 : cfg.eps < 1 / (16 * 25) :=
      lt_of_lt_of_le cfg.heps_small
        (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hn5]))
    linarith only [cfg.hdelta_lt, h1]
  have hheight : 2 * cfg.delta + cfg.eps * (n : ℝ) < 3 := by
    have h1 : ((n : ℝ) + 2) * cfg.eps < ((n : ℝ) + 2) / (16 * (n : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left cfg.heps_small (by linarith only [hn5]) |>.trans_eq (by ring)
    have h2 : (n : ℝ) + 2 < 48 * (n : ℝ) ^ 2 := by nlinarith only [hn5]
    have h3 : ((n : ℝ) + 2) / (16 * (n : ℝ) ^ 2) < 3 :=
      (div_lt_iff₀ (by nlinarith only [hn5])).mpr (by linarith only [h2])
    linarith only [cfg.hdelta_lt, h1, h3]
  have hparab : 6 * cfg.delta * (n : ℝ) ^ 2 + 2 * cfg.delta * (n : ℝ) < 2 := by
    have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn5]
    have h1 : 8 * cfg.eps * (n : ℝ) ^ 2 < 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_left cfg.heps_small (by positivity : 0 < 8 * (n : ℝ) ^ 2)
      have heq : 8 * (n : ℝ) ^ 2 * (1 / (16 * (n : ℝ) ^ 2)) = 1 / 2 := by
        field_simp [(by linarith only [hn5] : (n : ℝ) ≠ 0)]; ring
      linarith only [hmul, heq]
    have h2 : 6 * cfg.delta * (n : ℝ) ^ 2 + 2 * cfg.delta * (n : ℝ) ≤
        8 * cfg.eps * (n : ℝ) ^ 2 := by
      have ha : 0 ≤ cfg.delta := cfg.hdelta_pos.le
      nlinarith only [cfg.hdelta_lt, ha, hsq, hn5]
    linarith only [h1, h2]
  have hball : ∀ i : Fin (n - 1), ∀ p ∈ cfg.blocks i,
      |p 0 - ((i.1 : ℝ) + 1)| ≤ cfg.delta ∧ |p 1 - ((i.1 : ℝ) + 1) ^ 2| ≤ cfg.delta :=
    fun i p hp ↦ by
      have hs := abs_coord_sub_lt_of_dist_lt (cfg.in_ball i p hp)
      rw [gonCenter_apply_zero, gonCenter_apply_one, Nat.cast_add, Nat.cast_one] at hs
      exact ⟨hs.1.le, hs.2.le⟩
  exact height_hierarchy_of_parabolic_balls (by have := cfg.hn; omega : 2 ≤ n)
    cfg.isPlanarGeneric_block cfg.hdelta_pos.le cfg.hdelta_pos.le cfg.heps_pos.le hdx hheight
    hparab hball (fun i a ha b hb hab ↦ (cfg.slope_bound i a ha b hb hab).le)

theorem GonConfig.pairwise_disjoint_blocks {n : ℕ} (cfg : GonConfig n) :
    ((Finset.univ : Finset (Fin (n - 1))) : Set (Fin (n - 1))).PairwiseDisjoint cfg.blocks := by
  have hsepX := cfg.height_hierarchy
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hsepX.1 h p hpi p hpj).false
  · exact (hsepX.1 h p hpj p hpi).false

theorem GonConfig.card_blocksUnion {n : ℕ} (cfg : GonConfig n) :
    cfg.blocksUnion.card = ∑ i : Fin (n - 1), (cfg.blocks i).card := by
  classical
  exact Finset.card_biUnion cfg.pairwise_disjoint_blocks

/-- The union `cfg.blocksUnion` is planar generic. -/
theorem GonConfig.isPlanarGeneric_blocksUnion {n : ℕ} (cfg : GonConfig n) :
    IsPlanarGeneric (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hh := cfg.height_hierarchy
  rw [cfg.coe_blocksUnion]
  exact isPlanarGeneric_iUnion_of_parabolic_hierarchy cfg.isPlanarGeneric_block
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

/-- The union `cfg.blocksUnion` avoids convex $n$-gons (`main.tex:1125-1128`). -/
theorem GonConfig.isPolygonFree_blocksUnion {n : ℕ} (cfg : GonConfig n) :
    IsPolygonFree (cfg.blocksUnion : Set (EuclideanSpace ℝ (Fin 2))) n := by
  have hh := cfg.height_hierarchy
  rw [cfg.coe_blocksUnion]
  exact isPolygonFree_of_parabolic_hierarchy (by have := cfg.hn; omega : 2 ≤ n)
    cfg.isPlanarGeneric_block
    (fun i ↦ ((cfg.sat_angle i).isCupCapSaturated (by positivity)).isCupCapFree)
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

end GonConfigPackage

end Papers.arxiv_2312_01223
