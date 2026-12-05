module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.BootstrapUpper

/-!
# Bootstrap Percolation Lower-Bound Comparison Dynamics and Exponent Algebra

Deterministic comparison dynamics on $B_n$ with periodic boundary, $m$-clumps of blue lines,
decreasing-slice FKG invariance, and algebraic exponent inequalities for `\label{sec-bp-lower}`:

1. **Periodic torus distance and cross neighborhoods**: `periodicDist`, triangle inequality,
   periodic ball cardinality, and periodic cross-neighborhood decomposition on $B_n$.
2. **Color-coded comparison dynamics on $B_n$ (`bpCompState`, `bpCompHistory`)**: round-based
   sequential scanning over a fixed vertex ordering of $B_n$ marking triggered uncolored vertices
   and their entire rows and columns red, then switching red to blue at the end of each round.
   Proves domination over `crossGrowthPeriodic (bootstrapZeroSet r) ρ n ξ₀`, stabilization when
   no new lines are added, measurability, and the decreasing lower-slice property off the colored
   lines (`bpCompHistory_eq_of_eq_on_blue_of_subset_compl`).
   *(Note: inspecting all non-blue, non-red vertices with at least $r$ black or blue neighbors in
   $\mathcal{N}_x^{\mathrm{per}} \setminus \{x\}$ preserves upper-bound domination over periodic
   bootstrap percolation while making the complement-slice decreasing property hold unconditionally,
   avoiding a black-vertex exclusion edge case.)*
3. **Clumps, counts $L_m^{(\ell)}$ and $\Delta L_m^{(\ell)}$, and exponent inequalities**:
   general-diameter $D$-clumps (`bpCompClumpCountD`, `bpCompDeltaClumpCountD`), the $3\rho$
   specializations (`bpCompClumpCount`, `bpCompDeltaClumpCount`), the deterministic bound
   $\Delta L_m^{(\ell)}(D) \le (2 D + 1)^m \Delta L_1^{(\ell)}(D)$, and component exponent bounds
   for `bootstrapBeta`.

## Main declarations

- `Papers.arxiv_2305_04378.periodicDist`, `Papers.arxiv_2305_04378.crossPeriodicNhd`.
- `Papers.arxiv_2305_04378.bpCompBlueSet`, `Papers.arxiv_2305_04378.bpCompState`,
  `Papers.arxiv_2305_04378.bpCompTriggers`, `Papers.arxiv_2305_04378.bpCompHistory`,
  `Papers.arxiv_2305_04378.crossGrowthPeriodic_subset_bpComp`,
  `Papers.arxiv_2305_04378.crossGrowthPeriodicInf_subset_bpComp_of_eq`,
  `Papers.arxiv_2305_04378.bpCompHistory_eq_of_eq_on_blue_of_subset_compl`.
- `Papers.arxiv_2305_04378.IsPeriodicClump`, `Papers.arxiv_2305_04378.bpCompClumpCountD`,
  `Papers.arxiv_2305_04378.bpCompDeltaClumpCountD`, `Papers.arxiv_2305_04378.bpCompClumpCount`,
  `Papers.arxiv_2305_04378.bpCompDeltaClumpCount`.
- `Papers.arxiv_2305_04378.component_exponent_le_step`,
  `Papers.arxiv_2305_04378.component_exponent_le_delta`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-bp-lower}` (lines 1234–1294): color-coded comparison dynamics on $B_n$, $m$-clumps,
  $L_m^{(\ell)}$, $\Delta L_m^{(\ell)}$, and FKG decreasing-slice property.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Set
open scoped Finset

/-! ### 1. Periodic distance and cross neighborhoods on $B_n$ -/

section PeriodicGeometry

private lemma emod_eq_emod_iff_dvd (a b n : ℤ) : a.emod n = b.emod n ↔ n ∣ a - b := by
  change a % n = b % n ↔ n ∣ a - b
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

private lemma emod_le_self_of_nonneg {a n : ℤ} (ha : 0 ≤ a) (hn : 0 < n) : a.emod n ≤ a := by
  change a % n ≤ a
  nlinarith [Int.mul_ediv_add_emod a n, Int.ediv_nonneg ha hn.le]

private lemma emod_eq_self_of_Ico {a n : ℤ} (h0 : 0 ≤ a) (h1 : a < n) : a.emod n = a := by
  change a % n = a
  exact Int.emod_eq_of_lt h0 h1

/-- Periodic distance between two integer coordinates modulo $n$. -/
def periodicDist (n : ℕ) (i j : ℤ) : ℕ :=
  min ((i - j).emod n).toNat ((j - i).emod n).toNat

theorem periodicDist_def (n : ℕ) (i j : ℤ) :
    periodicDist n i j = min ((i - j).emod n).toNat ((j - i).emod n).toNat := by rfl

@[simp] theorem periodicDist_self (n : ℕ) (i : ℤ) : periodicDist n i i = 0 := by
  rw [periodicDist_def, sub_self]
  change min ((0 : ℤ) % (n : ℤ)).toNat ((0 : ℤ) % (n : ℤ)).toNat = 0
  simp

theorem periodicDist_symm (n : ℕ) (i j : ℤ) : periodicDist n i j = periodicDist n j i := by
  rw [periodicDist_def, periodicDist_def, min_comm]

theorem periodicDist_le_iff_exists_shift {n D : ℕ} (hn : 1 ≤ n) {i j : ℤ} :
    periodicDist n i j ≤ D ↔ ∃ δ : ℤ, |δ| ≤ (D : ℤ) ∧ (i - j).emod n = δ.emod n := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  constructor
  · intro h
    rw [periodicDist_def, min_le_iff] at h
    rcases h with h1 | h2
    · refine ⟨(i - j).emod n, ?_, (Int.emod_emod (i - j) n).symm⟩
      have hnn : 0 ≤ (i - j).emod n := Int.emod_nonneg _ hn0.ne'
      rw [abs_of_nonneg hnn]
      omega
    · refine ⟨-((j - i).emod n), ?_, ?_⟩
      · have hnn : 0 ≤ (j - i).emod n := Int.emod_nonneg _ hn0.ne'
        rw [abs_neg, abs_of_nonneg hnn]
        omega
      · rw [emod_eq_emod_iff_dvd]
        have hsub : (i - j) - -((j - i).emod n) = (j - i).emod n - (j - i) := by ring
        rw [hsub, ← emod_eq_emod_iff_dvd]
        exact Int.emod_emod (j - i) n
  · rintro ⟨δ, hδ, heq⟩
    rw [periodicDist_def, min_le_iff]
    rcases le_or_gt 0 δ with hδ0 | hδ0
    · refine Or.inl ?_
      rw [heq]
      have hmod_le : δ.emod n ≤ δ := emod_le_self_of_nonneg hδ0 hn0
      rw [abs_of_nonneg hδ0] at hδ
      omega
    · refine Or.inr ?_
      have hji : (j - i).emod n = (-δ).emod n := by
        rw [emod_eq_emod_iff_dvd] at heq ⊢
        have h2 : (j - i) - (-δ) = -((i - j) - δ) := by ring
        rw [h2]
        exact dvd_neg.mpr heq
      rw [hji]
      have hneg0 : 0 ≤ -δ := by omega
      have hmod_le : (-δ).emod n ≤ -δ := emod_le_self_of_nonneg hneg0 hn0
      rw [abs_of_neg hδ0] at hδ
      omega

theorem periodicDist_triangle {n : ℕ} (hn : 1 ≤ n) (i j k : ℤ) :
    periodicDist n i k ≤ periodicDist n i j + periodicDist n j k := by
  obtain ⟨δ₁, hδ₁, heq₁⟩ :=
    (periodicDist_le_iff_exists_shift hn (i := i) (j := j)).mp le_rfl
  obtain ⟨δ₂, hδ₂, heq₂⟩ :=
    (periodicDist_le_iff_exists_shift hn (i := j) (j := k)).mp le_rfl
  refine (periodicDist_le_iff_exists_shift hn).mpr ⟨δ₁ + δ₂, ?_, ?_⟩
  · push_cast
    exact (abs_add_le δ₁ δ₂).trans (add_le_add hδ₁ hδ₂)
  · rw [emod_eq_emod_iff_dvd] at heq₁ heq₂ ⊢
    have hsum : (i - k) - (δ₁ + δ₂) = ((i - j) - δ₁) + ((j - k) - δ₂) := by ring
    rw [hsum]
    exact dvd_add heq₁ heq₂

/-- Periodic ball of radius $D$ around $i_0$ in $[0, n - 1]$. -/
def periodicBall (n D : ℕ) (i₀ : ℤ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) n).filter fun j ↦ periodicDist n j i₀ ≤ D

theorem periodicBall_def (n D : ℕ) (i₀ : ℤ) :
    periodicBall n D i₀ = (Finset.Ico (0 : ℤ) n).filter fun j ↦ periodicDist n j i₀ ≤ D := by rfl

@[simp] theorem mem_periodicBall {n D : ℕ} {i₀ j : ℤ} :
    j ∈ periodicBall n D i₀ ↔ (0 ≤ j ∧ j < (n : ℤ)) ∧ periodicDist n j i₀ ≤ D := by
  simp [periodicBall_def]

theorem card_periodicBall_le (n D : ℕ) (i₀ : ℤ) : #(periodicBall n D i₀) ≤ 2 * D + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [periodicBall_def]
  · have hsub : periodicBall n D i₀ ⊆
        (Finset.Icc (-(D : ℤ)) (D : ℤ)).image fun δ ↦ (i₀ + δ).emod n := by
      intro j hj
      rw [mem_periodicBall] at hj
      obtain ⟨δ, hδ, heq⟩ := (periodicDist_le_iff_exists_shift hn).mp hj.2
      rw [Finset.mem_image]
      refine ⟨δ, Finset.mem_Icc.mpr (abs_le.mp hδ), ?_⟩
      have h1 : (n : ℤ) ∣ (j - i₀) - δ := (emod_eq_emod_iff_dvd _ _ _).mp heq
      have h2 : (i₀ + δ) - j = -((j - i₀) - δ) := by ring
      have hmod : (i₀ + δ).emod n = j.emod n := by
        rw [emod_eq_emod_iff_dvd, h2]
        exact dvd_neg.mpr h1
      rw [hmod, emod_eq_self_of_Ico hj.1.1 hj.1.2]
    calc
      #(periodicBall n D i₀) ≤ #((Finset.Icc (-(D : ℤ)) (D : ℤ)).image fun δ ↦ (i₀ + δ).emod n) :=
        Finset.card_le_card hsub
      _ ≤ #(Finset.Icc (-(D : ℤ)) (D : ℤ)) := Finset.card_image_le
      _ = 2 * D + 1 := by rw [Int.card_Icc]; omega

/-- Full periodic cross neighborhood on $B_n$. -/
def crossPeriodicNhd (ρ n : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  crossPeriodicHorizNhd ρ n x ∪ crossPeriodicVertNhd ρ n x

theorem crossPeriodicNhd_def (ρ n : ℕ) (x : ℤ × ℤ) :
    crossPeriodicNhd ρ n x = crossPeriodicHorizNhd ρ n x ∪ crossPeriodicVertNhd ρ n x := by rfl

theorem mem_crossPeriodicHorizNhd_iff {ρ n : ℕ} (hn : 1 ≤ n) {x y : ℤ × ℤ}
    (hx : x ∈ latticeBox2D n) :
    y ∈ crossPeriodicHorizNhd ρ n x ↔
      y ∈ latticeBox2D n ∧ y.2 = x.2 ∧ periodicDist n y.1 x.1 ≤ ρ := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  rw [mem_latticeBox2D] at hx
  rw [crossPeriodicHorizNhd_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi
    have hmod2 : x.2.emod n = x.2 := emod_eq_self_of_Ico hx.2.1 hx.2.2
    refine ⟨?_, hmod2, (periodicDist_le_iff_exists_shift hn).mpr ⟨i, abs_le.mpr hi, ?_⟩⟩
    · rw [mem_latticeBox2D]
      exact ⟨⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩,
        by dsimp; rw [hmod2]; exact hx.2⟩
    · dsimp
      rw [emod_eq_emod_iff_dvd]
      have h1 : (n : ℤ) ∣ (x.1 + i).emod n - (x.1 + i) :=
        (emod_eq_emod_iff_dvd _ _ _).mp (Int.emod_emod _ _)
      have h2 : ((x.1 + i).emod n - x.1) - i = (x.1 + i).emod n - (x.1 + i) := by ring
      rw [h2]; exact h1
  · rintro ⟨hyB, hy2, hdist⟩
    rw [mem_latticeBox2D] at hyB
    obtain ⟨δ, hδ, heq⟩ := (periodicDist_le_iff_exists_shift hn).mp hdist
    refine ⟨δ, Finset.mem_Icc.mpr (abs_le.mp hδ), ?_⟩
    ext
    · dsimp
      have h1 : (n : ℤ) ∣ (y.1 - x.1) - δ := (emod_eq_emod_iff_dvd _ _ _).mp heq
      have h2 : (x.1 + δ) - y.1 = -((y.1 - x.1) - δ) := by ring
      have hmod : (x.1 + δ).emod n = y.1.emod n := by
        rw [emod_eq_emod_iff_dvd, h2]; exact dvd_neg.mpr h1
      rw [hmod, emod_eq_self_of_Ico hyB.1.1 hyB.1.2]
    · dsimp; rw [emod_eq_self_of_Ico hx.2.1 hx.2.2, hy2]

theorem mem_crossPeriodicVertNhd_iff {ρ n : ℕ} (hn : 1 ≤ n) {x y : ℤ × ℤ}
    (hx : x ∈ latticeBox2D n) :
    y ∈ crossPeriodicVertNhd ρ n x ↔
      y ∈ latticeBox2D n ∧ y.1 = x.1 ∧ periodicDist n y.2 x.2 ≤ ρ := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  rw [mem_latticeBox2D] at hx
  rw [crossPeriodicVertNhd_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    have hmod1 : x.1.emod n = x.1 := emod_eq_self_of_Ico hx.1.1 hx.1.2
    refine ⟨?_, hmod1, (periodicDist_le_iff_exists_shift hn).mpr ⟨j, abs_le.mpr hj, ?_⟩⟩
    · rw [mem_latticeBox2D]
      exact ⟨by dsimp; rw [hmod1]; exact hx.1,
        ⟨Int.emod_nonneg _ hn0.ne', Int.emod_lt_of_pos _ hn0⟩⟩
    · dsimp
      rw [emod_eq_emod_iff_dvd]
      have h1 : (n : ℤ) ∣ (x.2 + j).emod n - (x.2 + j) :=
        (emod_eq_emod_iff_dvd _ _ _).mp (Int.emod_emod _ _)
      have h2 : ((x.2 + j).emod n - x.2) - j = (x.2 + j).emod n - (x.2 + j) := by ring
      rw [h2]; exact h1
  · rintro ⟨hyB, hy1, hdist⟩
    rw [mem_latticeBox2D] at hyB
    obtain ⟨δ, hδ, heq⟩ := (periodicDist_le_iff_exists_shift hn).mp hdist
    refine ⟨δ, Finset.mem_Icc.mpr (abs_le.mp hδ), ?_⟩
    ext
    · dsimp; rw [emod_eq_self_of_Ico hx.1.1 hx.1.2, hy1]
    · dsimp
      have h1 : (n : ℤ) ∣ (y.2 - x.2) - δ := (emod_eq_emod_iff_dvd _ _ _).mp heq
      have h2 : (x.2 + δ) - y.2 = -((y.2 - x.2) - δ) := by ring
      have hmod : (x.2 + δ).emod n = y.2.emod n := by
        rw [emod_eq_emod_iff_dvd, h2]; exact dvd_neg.mpr h1
      rw [hmod, emod_eq_self_of_Ico hyB.2.1 hyB.2.2]

theorem crossPeriodicNhd_subset_box {ρ n : ℕ} (hn : 1 ≤ n) {x : ℤ × ℤ} (hx : x ∈ latticeBox2D n) :
    crossPeriodicNhd ρ n x ⊆ latticeBox2D n := by
  intro y hy
  rw [crossPeriodicNhd_def, Finset.mem_union] at hy
  rcases hy with hyh | hyv
  · exact ((mem_crossPeriodicHorizNhd_iff hn hx).mp hyh).1
  · exact ((mem_crossPeriodicVertNhd_iff hn hx).mp hyv).1

theorem card_crossPeriodicNhd_erase_le (ρ n : ℕ) (x : ℤ × ℤ) :
    #((crossPeriodicNhd ρ n x).erase x) ≤ 4 * ρ + 2 := by
  have h1 : #(crossPeriodicHorizNhd ρ n x) ≤ 2 * ρ + 1 := by
    rw [crossPeriodicHorizNhd_def]
    exact Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  have h2 : #(crossPeriodicVertNhd ρ n x) ≤ 2 * ρ + 1 := by
    rw [crossPeriodicVertNhd_def]
    exact Finset.card_image_le.trans (by rw [Int.card_Icc]; omega)
  calc
    #((crossPeriodicNhd ρ n x).erase x) ≤ #(crossPeriodicNhd ρ n x) := Finset.card_erase_le
    _ ≤ #(crossPeriodicHorizNhd ρ n x) + #(crossPeriodicVertNhd ρ n x) := Finset.card_union_le _ _
    _ ≤ 4 * ρ + 2 := by omega

theorem crossPeriodicHorizNhd_inter_vertNhd {ρ n : ℕ} (hn : 1 ≤ n) {x : ℤ × ℤ}
    (hx : x ∈ latticeBox2D n) :
    crossPeriodicHorizNhd ρ n x ∩ crossPeriodicVertNhd ρ n x = {x} := by
  ext y
  rw [Finset.mem_inter, mem_crossPeriodicHorizNhd_iff hn hx, mem_crossPeriodicVertNhd_iff hn hx,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hy2, _⟩, ⟨_, hy1, _⟩⟩
    exact Prod.ext hy1 hy2
  · rintro rfl
    exact ⟨⟨hx, rfl, by simp⟩, ⟨hx, rfl, by simp⟩⟩

theorem notMem_bootstrapZeroSet_periodic_iff {ρ n r : ℕ} (hn : 1 ≤ n) {x : ℤ × ℤ}
    {A : Set (ℤ × ℤ)} (hxB : x ∈ latticeBox2D n) (hxA : x ∉ A) :
    (crossPeriodicHorizCount ρ n x A, crossPeriodicVertCount ρ n x A) ∉ bootstrapZeroSet r ↔
      r ≤ ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ A).ncard := by
  have hunion : ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ A) =
      ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ A) ∪
        ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ A) := by
    ext y
    simp only [Finset.coe_erase, Set.mem_inter_iff, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff, crossPeriodicNhd_def, Finset.mem_union, Set.mem_union]
    constructor
    · rintro ⟨⟨hy | hy, _⟩, hyA⟩
      · exact Or.inl ⟨hy, hyA⟩
      · exact Or.inr ⟨hy, hyA⟩
    · rintro (⟨hy, hyA⟩ | ⟨hy, hyA⟩)
      · exact ⟨⟨Or.inl hy, fun h ↦ hxA (h ▸ hyA)⟩, hyA⟩
      · exact ⟨⟨Or.inr hy, fun h ↦ hxA (h ▸ hyA)⟩, hyA⟩
  have hdisj : Disjoint ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ A)
      ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ A) := by
    rw [Set.disjoint_left]
    rintro y ⟨hyh, hyA⟩ ⟨hyv, _⟩
    have hyx : y ∈ crossPeriodicHorizNhd ρ n x ∩ crossPeriodicVertNhd ρ n x :=
      Finset.mem_inter.mpr ⟨hyh, hyv⟩
    rw [crossPeriodicHorizNhd_inter_vertNhd hn hxB, Finset.mem_singleton] at hyx
    exact hxA (hyx ▸ hyA)
  rw [hunion, Set.ncard_union_eq hdisj ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left A)
    ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left A),
    ← crossPeriodicHorizCount_def, ← crossPeriodicVertCount_def, mem_bootstrapZeroSet, not_lt]

end PeriodicGeometry

/-! ### 2. Color-coded comparison dynamics on $B_n$ with periodic boundary -/

section ComparisonDynamics

/-- Fixed deterministic ordering of all vertices in $B_n$. -/
def boxVertexOrder (n : ℕ) : List (ℤ × ℤ) :=
  ((List.range n).flatMap fun i : ℕ ↦ (List.range n).map fun j : ℕ ↦ ((i : ℤ), (j : ℤ)))

theorem mem_boxVertexOrder_iff {n : ℕ} {x : ℤ × ℤ} :
    x ∈ boxVertexOrder n ↔ x ∈ latticeBox2D n := by
  simp only [boxVertexOrder, List.mem_flatMap, List.mem_map, mem_latticeBox2D]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    exact ⟨⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr hi⟩,
      ⟨Int.natCast_nonneg j, Int.ofNat_lt.mpr hj⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨x.1.toNat, List.mem_range.mpr (by omega), x.2.toNat,
      List.mem_range.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega

/-- Set of blue vertices in $B_n$ covered by row set $R$ and column set $C$. -/
def bpCompBlueSet (n : ℕ) (R C : Finset ℤ) : Set (ℤ × ℤ) :=
  {x ∈ (latticeBox2D n : Set (ℤ × ℤ)) | x.2 ∈ R ∨ x.1 ∈ C}

theorem bpCompBlueSet_def (n : ℕ) (R C : Finset ℤ) :
    bpCompBlueSet n R C = {x ∈ (latticeBox2D n : Set (ℤ × ℤ)) | x.2 ∈ R ∨ x.1 ∈ C} := by rfl

@[simp] theorem mem_bpCompBlueSet {n : ℕ} {R C : Finset ℤ} {x : ℤ × ℤ} :
    x ∈ bpCompBlueSet n R C ↔ x ∈ latticeBox2D n ∧ (x.2 ∈ R ∨ x.1 ∈ C) := by
  simp [bpCompBlueSet_def]

theorem bpCompBlueSet_mono {n : ℕ} {R₁ R₂ C₁ C₂ : Finset ℤ} (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) :
    bpCompBlueSet n R₁ C₁ ⊆ bpCompBlueSet n R₂ C₂ := fun _ hx ↦
  ⟨hx.1, hx.2.elim (fun h ↦ Or.inl (hR h)) (fun h ↦ Or.inr (hC h))⟩

theorem card_bpCompBlueSet_le (n : ℕ) (R C : Finset ℤ) :
    (bpCompBlueSet n R C).ncard ≤ n * (#R + #C) := by
  let U : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) n ×ˢ R) ∪ (C ×ˢ Finset.Ico (0 : ℤ) n)
  have hsub : bpCompBlueSet n R C ⊆ (U : Set (ℤ × ℤ)) := by
    intro x hx
    rw [mem_bpCompBlueSet, mem_latticeBox2D] at hx
    simp only [U, Finset.mem_coe, Finset.mem_union, Finset.mem_product, Finset.mem_Ico]
    rcases hx.2 with hR | hC
    · exact Or.inl ⟨hx.1.1, hR⟩
    · exact Or.inr ⟨hC, hx.1.2⟩
  calc
    (bpCompBlueSet n R C).ncard
      ≤ #U := by
          rw [← Set.ncard_coe_finset U]
          exact Set.ncard_le_ncard hsub U.finite_toSet
    _ ≤ #(Finset.Ico (0 : ℤ) n ×ˢ R) + #(C ×ˢ Finset.Ico (0 : ℤ) n) := Finset.card_union_le _ _
    _ = n * #R + #C * n := by simp [Finset.card_product]
    _ = n * (#R + #C) := by ring

/-- Trigger condition for a vertex $x \in B_n$ during a comparison-dynamics round with blue lines
$(R_{\mathrm{blue}}, C_{\mathrm{blue}})$: $x$ has at least $r$ black or blue periodic neighbors
in $\mathcal{N}_x^{\mathrm{per}} \setminus \{x\}$. -/
def bpCompHasEnoughNb (r ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) (x : ℤ × ℤ) : Prop :=
  r ≤ ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
    ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R C)).ncard

theorem bpCompHasEnoughNb_def (r ρ n : ℕ) (R C : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) (x : ℤ × ℤ) :
    bpCompHasEnoughNb r ρ n R C ξ₀ x ↔
      r ≤ ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
        ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R C)).ncard := by
  exact Iff.rfl

/-- Sequential scan over a vertex list during one round of the comparison dynamics, returning
`(R_red, C_red, T)` where `T` is the set of triggered vertices. -/
noncomputable def bpCompScan (r ρ n : ℕ) (R_blue C_blue : Finset ℤ) (ξ₀ : Set (ℤ × ℤ)) :
    List (ℤ × ℤ) → Finset ℤ × Finset ℤ × Finset (ℤ × ℤ)
  | [] => (∅, ∅, ∅)
  | x :: xs =>
    let res := bpCompScan r ρ n R_blue C_blue ξ₀ xs
    let R_red := res.1
    let C_red := res.2.1
    let T := res.2.2
    @ite _ (x ∈ latticeBox2D n ∧ x.2 ∉ R_blue ∧ x.1 ∉ C_blue ∧ x.2 ∉ R_red ∧ x.1 ∉ C_red ∧
        bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ x) (Classical.propDecidable _)
      (insert x.2 R_red, insert x.1 C_red, insert x T)
      (R_red, C_red, T)

/-- State `(R^(ℓ), C^(ℓ))` of blue rows and blue columns after round $\ell$ of the comparison
dynamics on $B_n$. -/
noncomputable def bpCompState (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → Finset ℤ × Finset ℤ
  | 0 => (∅, ∅)
  | ℓ + 1 =>
    ((bpCompState r ρ n ξ₀ ℓ).1 ∪
        (bpCompScan r ρ n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 ξ₀
          (boxVertexOrder n)).1,
      (bpCompState r ρ n ξ₀ ℓ).2 ∪
        (bpCompScan r ρ n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 ξ₀
          (boxVertexOrder n)).2.1)

/-- Trigger vertices activated during step $\ell + 1$ (from round $\ell$ to round $\ell + 1$). -/
noncomputable def bpCompTriggers (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) : Finset (ℤ × ℤ) :=
  let st := bpCompState r ρ n ξ₀ ℓ
  (bpCompScan r ρ n st.1 st.2 ξ₀ (boxVertexOrder n)).2.2

/-- Full round-by-round history of blue line pairs up to round $\ell$. -/
noncomputable def bpCompHistory (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    Fin (ℓ + 1) → Finset ℤ × Finset ℤ :=
  fun j ↦ bpCompState r ρ n ξ₀ j.1

/-- Evaluation of `bpCompHistory` at index `j`. -/
@[simp] theorem bpCompHistory_apply (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) (j : Fin (ℓ + 1)) :
    bpCompHistory r ρ n ξ₀ ℓ j = bpCompState r ρ n ξ₀ j.1 := by rfl

@[simp] theorem bpCompState_zero (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    bpCompState r ρ n ξ₀ 0 = (∅, ∅) := by rfl

theorem bpCompState_succ (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompState r ρ n ξ₀ (ℓ + 1) =
      ((bpCompState r ρ n ξ₀ ℓ).1 ∪
          (bpCompScan r ρ n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 ξ₀
            (boxVertexOrder n)).1,
        (bpCompState r ρ n ξ₀ ℓ).2 ∪
          (bpCompScan r ρ n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 ξ₀
            (boxVertexOrder n)).2.1) := by rfl

theorem bpCompState_mono_rows (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun ℓ ↦ (bpCompState r ρ n ξ₀ ℓ).1) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

theorem bpCompState_mono_cols (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (fun ℓ ↦ (bpCompState r ρ n ξ₀ ℓ).2) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

private lemma bpCompScan_invariants (r ρ n : ℕ) (R_blue C_blue : Finset ℤ) (ξ₀ : Set (ℤ × ℤ))
    (L : List (ℤ × ℤ)) :
    let sc := bpCompScan r ρ n R_blue C_blue ξ₀ L
    (sc.1 = sc.2.2.image Prod.snd) ∧
    (sc.2.1 = sc.2.2.image Prod.fst) ∧
    (∀ v ∈ sc.2.2, v ∈ latticeBox2D n ∧ v.2 ∉ R_blue ∧ v.1 ∉ C_blue ∧
      bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ v) ∧
    (∀ v ∈ sc.2.2, ∀ w ∈ sc.2.2, v.1 = w.1 → v = w) ∧
    (∀ v ∈ sc.2.2, ∀ w ∈ sc.2.2, v.2 = w.2 → v = w) ∧
    (∀ x ∈ L, x ∈ latticeBox2D n → bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ x →
      x.2 ∈ R_blue ∪ sc.1 ∨ x.1 ∈ C_blue ∪ sc.2.1) := by
  induction L with
  | nil => simp [bpCompScan]
  | cons x xs ih =>
    rcases ih with ⟨hR_img, hC_img, hmem, hinj1, hinj2, hcov⟩
    dsimp only [bpCompScan]
    split_ifs with hcond
    · rcases hcond with ⟨hxB, hxRb, hxCb, hxRr, hxCr, hxNb⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hR_img]
      · simp [hC_img]
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact ⟨hxB, hxRb, hxCb, hxNb⟩
        · exact hmem v hv'
      · intro v hv w hw hvw
        rcases Finset.mem_insert.mp hv with rfl | hv' <;>
          rcases Finset.mem_insert.mp hw with rfl | hw'
        · rfl
        · exfalso; apply hxCr; rw [hC_img, Finset.mem_image]; exact ⟨w, hw', hvw.symm⟩
        · exfalso; apply hxCr; rw [hC_img, Finset.mem_image]; exact ⟨v, hv', hvw⟩
        · exact hinj1 v hv' w hw' hvw
      · intro v hv w hw hvw
        rcases Finset.mem_insert.mp hv with rfl | hv' <;>
          rcases Finset.mem_insert.mp hw with rfl | hw'
        · rfl
        · exfalso; apply hxRr; rw [hR_img, Finset.mem_image]; exact ⟨w, hw', hvw.symm⟩
        · exfalso; apply hxRr; rw [hR_img, Finset.mem_image]; exact ⟨v, hv', hvw⟩
        · exact hinj2 v hv' w hw' hvw
      · intro y hy hyB hyNb
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        · rcases hcov y hy' hyB hyNb with h | h
          · rcases Finset.mem_union.mp h with h1 | h2
            · exact Or.inl (Finset.mem_union_left _ h1)
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
          · rcases Finset.mem_union.mp h with h1 | h2
            · exact Or.inr (Finset.mem_union_left _ h1)
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_insert_of_mem h2))
    · refine ⟨hR_img, hC_img, hmem, hinj1, hinj2, ?_⟩
      intro y hy hyB hyNb
      rcases List.mem_cons.mp hy with rfl | hy'
      · by_contra hnot
        push Not at hnot
        simp only [Finset.mem_union, not_or] at hnot
        exact hcond ⟨hyB, hnot.1.1, hnot.2.1, hnot.1.2, hnot.2.2, hyNb⟩
      · exact hcov y hy' hyB hyNb

theorem bpCompState_subset_Ico (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    (bpCompState r ρ n ξ₀ ℓ).1 ⊆ Finset.Ico (0 : ℤ) n ∧
      (bpCompState r ρ n ξ₀ ℓ).2 ⊆ Finset.Ico (0 : ℤ) n := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hinv := bpCompScan_invariants r ρ n (bpCompState r ρ n ξ₀ ℓ).1
      (bpCompState r ρ n ξ₀ ℓ).2 ξ₀ (boxVertexOrder n)
    rw [bpCompState_succ]
    refine ⟨Finset.union_subset ih.1 ?_, Finset.union_subset ih.2 ?_⟩
    · rw [hinv.1]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Ico.mpr ((mem_latticeBox2D.mp (hinv.2.2.1 v hv).1).2)
    · rw [hinv.2.1]
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ((mem_latticeBox2D.mp (hinv.2.2.1 v hv).1).1)

theorem bpCompTriggers_spec (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    let st := bpCompState r ρ n ξ₀ ℓ
    let st' := bpCompState r ρ n ξ₀ (ℓ + 1)
    let T := bpCompTriggers r ρ n ξ₀ ℓ
    (st'.1 \ st.1 = T.image Prod.snd) ∧
    (st'.2 \ st.2 = T.image Prod.fst) ∧
    (∀ v ∈ T, v ∈ latticeBox2D n ∧ v.2 ∉ st.1 ∧ v.1 ∉ st.2 ∧
      bpCompHasEnoughNb r ρ n st.1 st.2 ξ₀ v) ∧
    (∀ v ∈ T, ∀ w ∈ T, v.1 = w.1 → v = w) ∧
    (∀ v ∈ T, ∀ w ∈ T, v.2 = w.2 → v = w) := by
  have hinv := bpCompScan_invariants r ρ n (bpCompState r ρ n ξ₀ ℓ).1
    (bpCompState r ρ n ξ₀ ℓ).2 ξ₀ (boxVertexOrder n)
  rcases hinv with ⟨hR_img, hC_img, hmem, hinj1, hinj2, _⟩
  refine ⟨?_, ?_, hmem, hinj1, hinj2⟩
  · ext y
    simp only [bpCompState_succ, Finset.mem_sdiff, Finset.mem_union, hR_img, Finset.mem_image]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact (hnot h1).elim
      · exact h2
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Or.inr ⟨v, hv, rfl⟩, (hmem v hv).2.1⟩
  · ext x
    simp only [bpCompState_succ, Finset.mem_sdiff, Finset.mem_union, hC_img, Finset.mem_image]
    constructor
    · rintro ⟨h1 | h2, hnot⟩
      · exact (hnot h1).elim
      · exact h2
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Or.inr ⟨v, hv, rfl⟩, (hmem v hv).2.2.1⟩

/-- If $v$ triggers at step $\ell + 1$ with $\ell \ge 1$, then $v$ did not have enough black+blue
neighbors at step $\ell$. -/
theorem not_bpCompHasEnoughNb_prev_of_mem_triggers {r ρ n : ℕ} {ξ₀ : Set (ℤ × ℤ)} {ℓ : ℕ}
    {v : ℤ × ℤ} (hv : v ∈ bpCompTriggers r ρ n ξ₀ (ℓ + 1)) :
    ¬ bpCompHasEnoughNb r ρ n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 ξ₀ v := by
  have hspec := bpCompTriggers_spec r ρ n ξ₀ (ℓ + 1)
  have hv_prop := hspec.2.2.1 v hv
  have hinv := bpCompScan_invariants r ρ n (bpCompState r ρ n ξ₀ ℓ).1
    (bpCompState r ρ n ξ₀ ℓ).2 ξ₀ (boxVertexOrder n)
  intro hprev
  have hcov := hinv.2.2.2.2.2 v (mem_boxVertexOrder_iff.mpr hv_prop.1) hv_prop.1 hprev
  rcases hcov with hR | hC
  · exact hv_prop.2.1 hR
  · exact hv_prop.2.2.1 hC

/-- **Domination over periodic bootstrap percolation**: for every $t \in \mathbb{N}$, the periodic
bootstrap occupied set at time $t$ is contained in black vertices plus round-$t$ blue lines. -/
theorem crossGrowthPeriodic_subset_bpComp (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthPeriodic (bootstrapZeroSet r) ρ n ξ₀ t ⊆
      (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪
        bpCompBlueSet n (bpCompState r ρ n ξ₀ t).1 (bpCompState r ρ n ξ₀ t).2 := by
  induction t with
  | zero =>
    rw [crossGrowthPeriodic_zero]
    exact Set.subset_union_left
  | succ t ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsub := crossGrowthPeriodic_subset (bootstrapZeroSet r) ρ 0 ξ₀ (t + 1) hx
      rw [Finset.mem_coe, mem_latticeBox2D] at hsub
      omega
    · rw [crossGrowthPeriodic_succ, crossPeriodicStep_def] at hx
      rcases hx with ⟨hxt, _⟩ | ⟨hxB, hxRule⟩
      · refine (ih hxt).elim Or.inl fun hblue ↦ Or.inr ?_
        exact bpCompBlueSet_mono (bpCompState_mono_rows r ρ n ξ₀ (Nat.le_succ t))
          (bpCompState_mono_cols r ρ n ξ₀ (Nat.le_succ t)) hblue
      · let A := (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪
          bpCompBlueSet n (bpCompState r ρ n ξ₀ t).1 (bpCompState r ρ n ξ₀ t).2
        by_cases hxA : x ∈ A
        · exact hxA.elim Or.inl fun hblue ↦ Or.inr (bpCompBlueSet_mono
            (bpCompState_mono_rows r ρ n ξ₀ (Nat.le_succ t))
            (bpCompState_mono_cols r ρ n ξ₀ (Nat.le_succ t)) hblue)
        · have hxRuleA : (crossPeriodicHorizCount ρ n x A, crossPeriodicVertCount ρ n x A) ∉
              bootstrapZeroSet r := by
            intro hmem
            apply hxRule
            refine isLowerSet_bootstrapZeroSet r (Prod.mk_le_mk.mpr ⟨?_, ?_⟩) hmem
            · rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
              exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
                ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left _)
            · rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
              exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
                ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left _)
          have hnb : bpCompHasEnoughNb r ρ n
              (bpCompState r ρ n ξ₀ t).1 (bpCompState r ρ n ξ₀ t).2 ξ₀ x :=
            (notMem_bootstrapZeroSet_periodic_iff hn hxB hxA).mp hxRuleA
          have hinv := bpCompScan_invariants r ρ n (bpCompState r ρ n ξ₀ t).1
            (bpCompState r ρ n ξ₀ t).2 ξ₀ (boxVertexOrder n)
          have hcov := hinv.2.2.2.2.2 x (mem_boxVertexOrder_iff.mpr hxB) hxB hnb
          exact Or.inr (mem_bpCompBlueSet.mpr ⟨hxB, hcov⟩)

/-- **Stabilization of comparison dynamics**: if round $\ell + 1$ adds no new blue lines, then
the comparison dynamics stabilizes at round $\ell$ and dominates `crossGrowthPeriodicInf`. -/
theorem crossGrowthPeriodicInf_subset_bpComp_of_eq {r ρ n ℓ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hstab : bpCompState r ρ n ξ₀ (ℓ + 1) = bpCompState r ρ n ξ₀ ℓ) :
    crossGrowthPeriodicInf (bootstrapZeroSet r) ρ n ξ₀ ⊆
      (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪
        bpCompBlueSet n (bpCompState r ρ n ξ₀ ℓ).1 (bpCompState r ρ n ξ₀ ℓ).2 := by
  have hconst : ∀ k : ℕ, bpCompState r ρ n ξ₀ (ℓ + k) = bpCompState r ρ n ξ₀ ℓ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, bpCompState_succ, ih, ← bpCompState_succ, hstab]
  rw [crossGrowthPeriodicInf_def]
  refine Set.iUnion_subset fun t ↦ (crossGrowthPeriodic_subset_bpComp r ρ n ξ₀ t).trans ?_
  refine Set.union_subset_union_right _ ?_
  by_cases htle : t ≤ ℓ
  · exact bpCompBlueSet_mono (bpCompState_mono_rows r ρ n ξ₀ htle)
      (bpCompState_mono_cols r ρ n ξ₀ htle)
  · have hge : ℓ ≤ t := by omega
    have heq : bpCompState r ρ n ξ₀ t = bpCompState r ρ n ξ₀ ℓ := by
      simpa [Nat.add_sub_of_le hge] using hconst (t - ℓ)
    rw [heq]

private lemma bpCompScan_eq_of_eq_on_blue_of_subset_compl {r ρ n : ℕ} (hn : 1 ≤ n)
    {R_blue C_blue R_all C_all : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (L : List (ℤ × ℤ))
    (hR_red_sub : (bpCompScan r ρ n R_blue C_blue ξ₀' L).1 ⊆ R_all)
    (hC_red_sub : (bpCompScan r ρ n R_blue C_blue ξ₀' L).2.1 ⊆ C_all)
    (heqL : ξ₀ ∩ bpCompBlueSet n R_all C_all = ξ₀' ∩ bpCompBlueSet n R_all C_all)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n R_all C_all)ᶜ ⊆ ξ₀' ∩ (bpCompBlueSet n R_all C_all)ᶜ) :
    bpCompScan r ρ n R_blue C_blue ξ₀ L = bpCompScan r ρ n R_blue C_blue ξ₀' L := by
  have hξ_sub : ξ₀ ⊆ ξ₀' := fun x hx ↦ by
    by_cases hxL : x ∈ bpCompBlueSet n R_all C_all
    · have hmem : x ∈ ξ₀ ∩ bpCompBlueSet n R_all C_all := ⟨hx, hxL⟩
      rw [heqL] at hmem
      exact hmem.1
    · exact (hsubLc ⟨hx, hxL⟩).1
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hR_tail : (bpCompScan r ρ n R_blue C_blue ξ₀' xs).1 ⊆ R_all := by
      dsimp only [bpCompScan] at hR_red_sub
      split_ifs at hR_red_sub
      · exact (Finset.subset_insert _ _).trans hR_red_sub
      · exact hR_red_sub
    have hC_tail : (bpCompScan r ρ n R_blue C_blue ξ₀' xs).2.1 ⊆ C_all := by
      dsimp only [bpCompScan] at hC_red_sub
      split_ifs at hC_red_sub
      · exact (Finset.subset_insert _ _).trans hC_red_sub
      · exact hC_red_sub
    have htail := ih hR_tail hC_tail
    dsimp only [bpCompScan] at hR_red_sub hC_red_sub ⊢
    rw [htail]
    by_cases hcond' : x ∈ latticeBox2D n ∧ x.2 ∉ R_blue ∧ x.1 ∉ C_blue ∧
        x.2 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).1 ∧
        x.1 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).2.1 ∧
        bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀' x
    · simp only [hcond'] at hR_red_sub hC_red_sub ⊢
      have hx2_all : x.2 ∈ R_all := hR_red_sub (Finset.mem_insert_self _ _)
      have hx1_all : x.1 ∈ C_all := hC_red_sub (Finset.mem_insert_self _ _)
      have hnhd_sub : (crossPeriodicNhd ρ n x : Set (ℤ × ℤ)) ⊆ bpCompBlueSet n R_all C_all := by
        intro y hy
        rw [Finset.mem_coe, crossPeriodicNhd_def, Finset.mem_union] at hy
        rcases hy with hyh | hyv
        · have h := (mem_crossPeriodicHorizNhd_iff hn hcond'.1).mp hyh
          exact mem_bpCompBlueSet.mpr ⟨h.1, Or.inl (h.2.1 ▸ hx2_all)⟩
        · have h := (mem_crossPeriodicVertNhd_iff hn hcond'.1).mp hyv
          exact mem_bpCompBlueSet.mpr ⟨h.1, Or.inr (h.2.1 ▸ hx1_all)⟩
      have hnb_eq : bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ x ↔
          bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀' x := by
        rw [bpCompHasEnoughNb_def, bpCompHasEnoughNb_def]
        have hset : ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
            ((ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R_blue C_blue)) =
            ((((crossPeriodicNhd ρ n x).erase x : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩
              ((ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ bpCompBlueSet n R_blue C_blue)) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_union]
          refine and_congr_right fun hyN ↦ or_congr_left (and_congr_left fun _ ↦ ?_)
          have hyL : y ∈ bpCompBlueSet n R_all C_all :=
            hnhd_sub (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hyN))
          refine ⟨fun hy ↦ ?_, fun hy' ↦ ?_⟩
          · have hmem : y ∈ ξ₀ ∩ bpCompBlueSet n R_all C_all := ⟨hy, hyL⟩
            rw [heqL] at hmem; exact hmem.1
          · have hmem : y ∈ ξ₀' ∩ bpCompBlueSet n R_all C_all := ⟨hy', hyL⟩
            rw [← heqL] at hmem; exact hmem.1
        rw [hset]
      have hcond : x ∈ latticeBox2D n ∧ x.2 ∉ R_blue ∧ x.1 ∉ C_blue ∧
          x.2 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).1 ∧
          x.1 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).2.1 ∧
          bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ x :=
        ⟨hcond'.1, hcond'.2.1, hcond'.2.2.1, hcond'.2.2.2.1, hcond'.2.2.2.2.1,
          hnb_eq.mpr hcond'.2.2.2.2.2⟩
      simp only [hcond]
    · simp only [hcond', ↓reduceIte]
      have hcond : ¬ (x ∈ latticeBox2D n ∧ x.2 ∉ R_blue ∧ x.1 ∉ C_blue ∧
          x.2 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).1 ∧
          x.1 ∉ (bpCompScan r ρ n R_blue C_blue ξ₀' xs).2.1 ∧
          bpCompHasEnoughNb r ρ n R_blue C_blue ξ₀ x) := by
        intro hc
        apply hcond'
        refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, ?_⟩
        rw [bpCompHasEnoughNb_def] at hc ⊢
        refine hc.2.2.2.2.2.trans (Set.ncard_le_ncard ?_
          (((crossPeriodicNhd ρ n x).erase x).finite_toSet.inter_of_left _))
        exact Set.inter_subset_inter_right _
          (Set.union_subset_union_left _ (Set.inter_subset_inter_left _ hξ_sub))
      simp only [hcond, ↓reduceIte]

/-- **FKG decreasing-slice property** (`\label{sec-bp-lower}`, `lng2.tex:1286-1293`): fixing $\xi_0$
on the blue lines $L_h$ of a history $h$ up to round $\ell$ and decreasing $\xi_0$ outside $L_h$
preserves the entire history $h$. -/
theorem bpCompHistory_eq_of_eq_on_blue_of_subset_compl {r ρ n ℓ : ℕ}
    {h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heqL : ξ₀ ∩ bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2 =
      ξ₀' ∩ bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)
    (hsubLc : ξ₀ ∩ (bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)ᶜ ⊆
      ξ₀' ∩ (bpCompBlueSet n (h (Fin.last ℓ)).1 (h (Fin.last ℓ)).2)ᶜ)
    (hξ' : bpCompHistory r ρ n ξ₀' ℓ = h) :
    bpCompHistory r ρ n ξ₀ ℓ = h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext j
    have h0 : ∀ (k : ℕ) (S : Set (ℤ × ℤ)), bpCompState r ρ 0 S k = (∅, ∅) := fun k S ↦ by
      induction k with
      | zero => rfl
      | succ k ih => simp [bpCompState_succ, boxVertexOrder, bpCompScan, ih]
    rw [← hξ']
    simp [bpCompHistory, h0]
  · have hst : ∀ k ≤ ℓ, bpCompState r ρ n ξ₀ k = bpCompState r ρ n ξ₀' k := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk_prev := ih (Nat.le_of_succ_le hk)
        rw [bpCompState_succ, bpCompState_succ, hk_prev]
        have hlast_R : (h (Fin.last ℓ)).1 = (bpCompState r ρ n ξ₀' ℓ).1 := by
          rw [← hξ']; rfl
        have hlast_C : (h (Fin.last ℓ)).2 = (bpCompState r ρ n ξ₀' ℓ).2 := by
          rw [← hξ']; rfl
        have hR_red_sub :
            (bpCompScan r ρ n (bpCompState r ρ n ξ₀' k).1 (bpCompState r ρ n ξ₀' k).2 ξ₀'
              (boxVertexOrder n)).1 ⊆ (h (Fin.last ℓ)).1 := by
          rw [hlast_R]
          exact Finset.subset_union_right.trans (bpCompState_mono_rows r ρ n ξ₀' hk)
        have hC_red_sub :
            (bpCompScan r ρ n (bpCompState r ρ n ξ₀' k).1 (bpCompState r ρ n ξ₀' k).2 ξ₀'
              (boxVertexOrder n)).2.1 ⊆ (h (Fin.last ℓ)).2 := by
          rw [hlast_C]
          exact Finset.subset_union_right.trans (bpCompState_mono_cols r ρ n ξ₀' hk)
        rw [bpCompScan_eq_of_eq_on_blue_of_subset_compl hn (boxVertexOrder n)
          hR_red_sub hC_red_sub heqL hsubLc]
    rw [← hξ']
    funext j
    exact hst j.1 (Nat.lt_succ_iff.mp j.2)

private lemma bpCompScan_congr_box {r ρ n : ℕ} {R C : Finset ℤ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (L : List (ℤ × ℤ)) :
    bpCompScan r ρ n R C ξ₀ L = bpCompScan r ρ n R C ξ₀' L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [bpCompScan]
    rw [ih]
    have hnb : bpCompHasEnoughNb r ρ n R C ξ₀ x ↔ bpCompHasEnoughNb r ρ n R C ξ₀' x := by
      simp only [bpCompHasEnoughNb_def, heq]
    by_cases h : x ∈ latticeBox2D n ∧ x.2 ∉ R ∧ x.1 ∉ C ∧
        x.2 ∉ (bpCompScan r ρ n R C ξ₀' xs).1 ∧ x.1 ∉ (bpCompScan r ρ n R C ξ₀' xs).2.1 ∧
        bpCompHasEnoughNb r ρ n R C ξ₀' x
    · have h' : x ∈ latticeBox2D n ∧ x.2 ∉ R ∧ x.1 ∉ C ∧
          x.2 ∉ (bpCompScan r ρ n R C ξ₀' xs).1 ∧ x.1 ∉ (bpCompScan r ρ n R C ξ₀' xs).2.1 ∧
          bpCompHasEnoughNb r ρ n R C ξ₀ x :=
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hnb.mpr h.2.2.2.2.2⟩
      simp only [h, h']
    · have h' : ¬ (x ∈ latticeBox2D n ∧ x.2 ∉ R ∧ x.1 ∉ C ∧
          x.2 ∉ (bpCompScan r ρ n R C ξ₀' xs).1 ∧ x.1 ∉ (bpCompScan r ρ n R C ξ₀' xs).2.1 ∧
          bpCompHasEnoughNb r ρ n R C ξ₀ x) := fun hc ↦
        h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hnb.mp hc.2.2.2.2.2⟩
      simp only [h, h', ↓reduceIte]

theorem bpCompState_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ))) (ℓ : ℕ) :
    bpCompState r ρ n ξ₀ ℓ = bpCompState r ρ n ξ₀' ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [bpCompState_succ, bpCompState_succ, ih, bpCompScan_congr_box heq]

theorem measurableSet_of_congr_box {n : ℕ} {A : Set (Set (ℤ × ℤ))}
    (hdep : ∀ ξ₀ ξ₀' : Set (ℤ × ℤ),
      ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)) →
      (ξ₀ ∈ A ↔ ξ₀' ∈ A)) :
    MeasurableSet A := by
  classical
  let cells : Finset (Finset (ℤ × ℤ)) :=
    (latticeBox2D n).powerset.filter fun K : Finset (ℤ × ℤ) ↦ (K : Set (ℤ × ℤ)) ∈ A
  have heq : A = ⋃ K ∈ cells,
      {ξ₀ : Set (ℤ × ℤ) | ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = (K : Set (ℤ × ℤ))} := by
    ext ξ₀
    simp only [Set.mem_iUnion, cells, Finset.mem_filter, Finset.mem_powerset, Set.mem_ofPred_eq]
    constructor
    · intro hξ
      let K : Finset (ℤ × ℤ) := (latticeBox2D n).filter (fun x ↦ x ∈ ξ₀)
      have hK_sub : K ⊆ latticeBox2D n := Finset.filter_subset _ _
      have hK_eq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = (K : Set (ℤ × ℤ)) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, K]
        exact and_comm
      have hK_self : (K : Set (ℤ × ℤ)) ∩ (latticeBox2D n : Set (ℤ × ℤ)) = (K : Set (ℤ × ℤ)) :=
        Set.inter_eq_left.mpr (Finset.coe_subset.mpr hK_sub)
      exact ⟨K, ⟨hK_sub, (hdep ξ₀ K (hK_eq.trans hK_self.symm)).mp hξ⟩, hK_eq⟩
    · rintro ⟨K, ⟨hK_sub, hKA⟩, hK_eq⟩
      have hK_self : (K : Set (ℤ × ℤ)) ∩ (latticeBox2D n : Set (ℤ × ℤ)) = (K : Set (ℤ × ℤ)) :=
        Set.inter_eq_left.mpr (Finset.coe_subset.mpr hK_sub)
      exact (hdep ξ₀ K (hK_eq.trans hK_self.symm)).mpr hKA
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun K hK ↦ ?_
  have hK_sub : K ⊆ latticeBox2D n := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
  have hcell : {ξ₀ : Set (ℤ × ℤ) | ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = (K : Set (ℤ × ℤ))} =
      (⋂ x ∈ K, {ξ₀ : Set (ℤ × ℤ) | x ∈ ξ₀}) ∩
        (⋂ x ∈ (latticeBox2D n \ K), {ξ₀ : Set (ℤ × ℤ) | x ∉ ξ₀}) := by
    ext ξ₀
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
    constructor
    · intro h
      refine ⟨fun x hx ↦ ?_, fun x hx hmem ↦ ?_⟩
      · have hx' : x ∈ ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) := h.symm ▸ Finset.mem_coe.mpr hx
        exact hx'.1
      · have hx' : x ∈ (K : Set (ℤ × ℤ)) := h ▸ ⟨hmem, Finset.mem_coe.mpr hx.1⟩
        exact hx.2 (Finset.mem_coe.mp hx')
    · rintro ⟨h1, h2⟩
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe]
      constructor
      · rintro ⟨hxξ, hxB⟩
        by_contra hxK
        exact h2 x ⟨hxB, hxK⟩ hxξ
      · intro hxK
        exact ⟨h1 x hxK, hK_sub hxK⟩
  rw [hcell]
  exact (Finset.measurableSet_biInter _ fun x _ ↦ measurableSet_mem x).inter
    (Finset.measurableSet_biInter _ fun x _ ↦ (measurableSet_mem x).compl)

theorem measurableSet_bpCompHistory_eq (r ρ n ℓ : ℕ) (h : Fin (ℓ + 1) → Finset ℤ × Finset ℤ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | bpCompHistory r ρ n ξ₀ ℓ = h} :=
  measurableSet_of_congr_box fun _ _ heq ↦ by
    have hfun : bpCompHistory r ρ n _ ℓ = bpCompHistory r ρ n _ ℓ :=
      funext fun j ↦ bpCompState_congr_box heq j.1
    simp [hfun]

end ComparisonDynamics

/-! ### 3. Periodic $m$-clumps, counts $L_m^{(\ell)}$, and exponent algebra -/

section ClumpsAndExponents

/-- A finset $S \subseteq [0, n - 1]$ is a periodic $D$-clump of size $m$ if `#S = m` and every
pair of elements of $S$ is within periodic distance $D$. -/
def IsPeriodicClump (n D m : ℕ) (S : Finset ℤ) : Prop :=
  S ⊆ Finset.Ico (0 : ℤ) n ∧ #S = m ∧ ∀ i ∈ S, ∀ j ∈ S, periodicDist n i j ≤ D

theorem isPeriodicClump_def (n D m : ℕ) (S : Finset ℤ) :
    IsPeriodicClump n D m S ↔
      S ⊆ Finset.Ico (0 : ℤ) n ∧ #S = m ∧ ∀ i ∈ S, ∀ j ∈ S, periodicDist n i j ≤ D := by
  exact Iff.rfl

/-- Finset of all periodic $D$-clumps of size $m$ contained in a set of line indices $P$. -/
noncomputable def periodicClumpsIn (n D m : ℕ) (P : Finset ℤ) : Finset (Finset ℤ) :=
  let _ := Classical.decPred (IsPeriodicClump n D m)
  (P.powersetCard m).filter (IsPeriodicClump n D m)

theorem mem_periodicClumpsIn {n D m : ℕ} {P S : Finset ℤ} :
    S ∈ periodicClumpsIn n D m P ↔ S ⊆ P ∧ IsPeriodicClump n D m S := by
  classical
  simp only [periodicClumpsIn, Finset.mem_filter, Finset.mem_powersetCard, isPeriodicClump_def]
  exact ⟨fun ⟨⟨hSP, _⟩, h⟩ ↦ ⟨hSP, h⟩, fun ⟨hSP, h1, h2, h3⟩ ↦ ⟨⟨hSP, h2⟩, h1, h2, h3⟩⟩

theorem periodicClumpsIn_mono {n D m : ℕ} {P₁ P₂ : Finset ℤ} (hP : P₁ ⊆ P₂) :
    periodicClumpsIn n D m P₁ ⊆ periodicClumpsIn n D m P₂ := fun _ hS ↦
  mem_periodicClumpsIn.mpr ⟨(mem_periodicClumpsIn.mp hS).1.trans hP, (mem_periodicClumpsIn.mp hS).2⟩

theorem card_periodicClumpsIn_one {n D : ℕ} {P : Finset ℤ} (hP : P ⊆ Finset.Ico (0 : ℤ) n) :
    #(periodicClumpsIn n D 1 P) = #P := by
  have heq : periodicClumpsIn n D 1 P = P.image (fun i ↦ ({i} : Finset ℤ)) := by
    ext S
    rw [mem_periodicClumpsIn, Finset.mem_image, isPeriodicClump_def]
    constructor
    · rintro ⟨hSP, _, hcard, _⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, hSP (Finset.mem_singleton_self i), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_subset_iff.mpr (hP hi),
        Finset.card_singleton i, fun a ha b hb ↦ ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, periodicDist_self]
      exact Nat.zero_le D
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- Total number of periodic $D$-clumps of size $m$ (rows plus columns) after round $\ell$ of the
comparison dynamics, with $L_0^{(\ell)}(D) = n$. -/
noncomputable def bpCompClumpCountD (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  if m = 0 then n
  else
    let st := bpCompState r ρ n ξ₀ ℓ
    #(periodicClumpsIn n D m st.1) + #(periodicClumpsIn n D m st.2)

theorem bpCompClumpCountD_zero_m (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompClumpCountD r ρ n D ξ₀ ℓ 0 = n := by simp [bpCompClumpCountD]

theorem bpCompClumpCountD_pos_m {r ρ n D m : ℕ} (hm : 1 ≤ m) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompClumpCountD r ρ n D ξ₀ ℓ m =
      #(periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).1) +
        #(periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).2) := by
  have hm0 : m ≠ 0 := by omega
  simp [bpCompClumpCountD, hm0]

theorem bpCompClumpCountD_one (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompClumpCountD r ρ n D ξ₀ ℓ 1 =
      #(bpCompState r ρ n ξ₀ ℓ).1 + #(bpCompState r ρ n ξ₀ ℓ).2 := by
  have hsub := bpCompState_subset_Ico r ρ n ξ₀ ℓ
  rw [bpCompClumpCountD_pos_m le_rfl, card_periodicClumpsIn_one hsub.1,
    card_periodicClumpsIn_one hsub.2]

theorem bpCompClumpCountD_mono_round (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (m : ℕ) :
    Monotone (fun ℓ ↦ bpCompClumpCountD r ρ n D ξ₀ ℓ m) := by
  intro ℓ₁ ℓ₂ hle
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bpCompClumpCountD]
  · rw [bpCompClumpCountD_pos_m hm, bpCompClumpCountD_pos_m hm]
    exact Nat.add_le_add
      (Finset.card_le_card (periodicClumpsIn_mono (bpCompState_mono_rows r ρ n ξ₀ hle)))
      (Finset.card_le_card (periodicClumpsIn_mono (bpCompState_mono_cols r ρ n ξ₀ hle)))

/-- Number $\Delta L_m^{(\ell)}(D) = L_m^{(\ell)}(D) - L_m^{(\ell - 1)}(D)$ of new periodic
$D$-clumps of size $m$ created at step $\ell$. -/
noncomputable def bpCompDeltaClumpCountD (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  bpCompClumpCountD r ρ n D ξ₀ ℓ m - bpCompClumpCountD r ρ n D ξ₀ (ℓ - 1) m

theorem bpCompDeltaClumpCountD_def (r ρ n D : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    bpCompDeltaClumpCountD r ρ n D ξ₀ ℓ m =
      bpCompClumpCountD r ρ n D ξ₀ ℓ m - bpCompClumpCountD r ρ n D ξ₀ (ℓ - 1) m := by rfl

/-- Standard $3\rho$-clump count $L_m^{(\ell)}$ (`lng2.tex:1249`). -/
noncomputable def bpCompClumpCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  bpCompClumpCountD r ρ n (3 * ρ) ξ₀ ℓ m

theorem bpCompClumpCount_def (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    bpCompClumpCount r ρ n ξ₀ ℓ m = bpCompClumpCountD r ρ n (3 * ρ) ξ₀ ℓ m := by rfl

/-- Standard new $3\rho$-clump count $\Delta L_m^{(\ell)}$ (`lng2.tex:1250`). -/
noncomputable def bpCompDeltaClumpCount (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) : ℕ :=
  bpCompDeltaClumpCountD r ρ n (3 * ρ) ξ₀ ℓ m

theorem bpCompDeltaClumpCount_def (r ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ m : ℕ) :
    bpCompDeltaClumpCount r ρ n ξ₀ ℓ m = bpCompDeltaClumpCountD r ρ n (3 * ρ) ξ₀ ℓ m := by rfl

theorem bpCompDeltaClumpCountD_succ_eq_sdiff {r ρ n D m : ℕ} (hm : 1 ≤ m)
    (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m =
      #(periodicClumpsIn n D m (bpCompState r ρ n ξ₀ (ℓ + 1)).1 \
          periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).1) +
        #(periodicClumpsIn n D m (bpCompState r ρ n ξ₀ (ℓ + 1)).2 \
          periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).2) := by
  have hsubR : periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).1 ⊆
      periodicClumpsIn n D m (bpCompState r ρ n ξ₀ (ℓ + 1)).1 :=
    periodicClumpsIn_mono (bpCompState_mono_rows r ρ n ξ₀ (Nat.le_succ ℓ))
  have hsubC : periodicClumpsIn n D m (bpCompState r ρ n ξ₀ ℓ).2 ⊆
      periodicClumpsIn n D m (bpCompState r ρ n ξ₀ (ℓ + 1)).2 :=
    periodicClumpsIn_mono (bpCompState_mono_cols r ρ n ξ₀ (Nat.le_succ ℓ))
  rw [bpCompDeltaClumpCountD_def, Nat.add_sub_cancel, bpCompClumpCountD_pos_m hm,
    bpCompClumpCountD_pos_m hm, Finset.card_sdiff_of_subset hsubR,
    Finset.card_sdiff_of_subset hsubC]
  have hleR := Finset.card_le_card hsubR
  have hleC := Finset.card_le_card hsubC
  omega

/-- Every new $D$-clump of size $m \ge 1$ contains a newly added line, and all its lines lie within
periodic distance $D$ of that line, yielding $\Delta L_m^{(\ell)}(D) \le (2 D + 1)^m
\Delta L_1^{(\ell)}(D)$. -/
theorem bpCompDeltaClumpCountD_le_mul_one {r ρ n D m : ℕ} (hm : 1 ≤ m)
    (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) m ≤
      (2 * D + 1) ^ m * bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) 1 := by
  have hbound : ∀ (P P' : Finset ℤ), P ⊆ P' → P' ⊆ Finset.Ico (0 : ℤ) n →
      #(periodicClumpsIn n D m P' \ periodicClumpsIn n D m P) ≤
        (2 * D + 1) ^ m * #(P' \ P) := by
    intro P P' hPP' hP'Ico
    have hsub : periodicClumpsIn n D m P' \ periodicClumpsIn n D m P ⊆
        (P' \ P).biUnion fun i ↦ (periodicBall n D i).powersetCard m := by
      intro S hS
      rw [Finset.mem_sdiff, mem_periodicClumpsIn, mem_periodicClumpsIn] at hS
      have hnotSub : ¬ S ⊆ P := fun hSP ↦ hS.2 ⟨hSP, hS.1.2⟩
      obtain ⟨i, hiS, hiP⟩ := Finset.not_subset.mp hnotSub
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hS.1.1 hiS, hiP⟩,
        Finset.mem_powersetCard.mpr ⟨fun j hjS ↦ ?_, hS.1.2.2.1⟩⟩
      exact mem_periodicBall.mpr
        ⟨Finset.mem_Ico.mp (hS.1.2.1 hjS), hS.1.2.2.2 j hjS i hiS⟩
    calc
      #(periodicClumpsIn n D m P' \ periodicClumpsIn n D m P)
        ≤ #((P' \ P).biUnion fun i ↦ (periodicBall n D i).powersetCard m) :=
            Finset.card_le_card hsub
      _ ≤ ∑ i ∈ P' \ P, #((periodicBall n D i).powersetCard m) := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ P' \ P, (2 * D + 1) ^ m := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Finset.card_powersetCard]
            exact (Nat.choose_le_pow _ m).trans
              (Nat.pow_le_pow_left (card_periodicBall_le n D i) m)
      _ = (2 * D + 1) ^ m * #(P' \ P) := by simp [mul_comm]
  have hsubIco := bpCompState_subset_Ico r ρ n ξ₀ (ℓ + 1)
  have hR_sub : (bpCompState r ρ n ξ₀ ℓ).1 ⊆ (bpCompState r ρ n ξ₀ (ℓ + 1)).1 :=
    bpCompState_mono_rows r ρ n ξ₀ (Nat.le_succ ℓ)
  have hC_sub : (bpCompState r ρ n ξ₀ ℓ).2 ⊆ (bpCompState r ρ n ξ₀ (ℓ + 1)).2 :=
    bpCompState_mono_cols r ρ n ξ₀ (Nat.le_succ ℓ)
  have h1 : bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) 1 =
      #((bpCompState r ρ n ξ₀ (ℓ + 1)).1 \ (bpCompState r ρ n ξ₀ ℓ).1) +
        #((bpCompState r ρ n ξ₀ (ℓ + 1)).2 \ (bpCompState r ρ n ξ₀ ℓ).2) := by
    rw [bpCompDeltaClumpCountD_def, Nat.add_sub_cancel, bpCompClumpCountD_one,
      bpCompClumpCountD_one, Finset.card_sdiff_of_subset hR_sub,
      Finset.card_sdiff_of_subset hC_sub]
    have hleR := Finset.card_le_card hR_sub
    have hleC := Finset.card_le_card hC_sub
    omega
  rw [bpCompDeltaClumpCountD_succ_eq_sdiff hm, h1, Nat.mul_add]
  exact Nat.add_le_add
    (hbound _ _ hR_sub hsubIco.1)
    (hbound _ _ hC_sub hsubIco.2)

theorem bpCompState_eq_of_delta_one_eq_zero {r ρ n D ℓ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (h0 : bpCompDeltaClumpCountD r ρ n D ξ₀ (ℓ + 1) 1 = 0) :
    bpCompState r ρ n ξ₀ (ℓ + 1) = bpCompState r ρ n ξ₀ ℓ := by
  rw [bpCompDeltaClumpCountD_def, Nat.add_sub_cancel, bpCompClumpCountD_one,
    bpCompClumpCountD_one] at h0
  have hR_sub : (bpCompState r ρ n ξ₀ ℓ).1 ⊆ (bpCompState r ρ n ξ₀ (ℓ + 1)).1 :=
    bpCompState_mono_rows r ρ n ξ₀ (Nat.le_succ ℓ)
  have hC_sub : (bpCompState r ρ n ξ₀ ℓ).2 ⊆ (bpCompState r ρ n ξ₀ (ℓ + 1)).2 :=
    bpCompState_mono_cols r ρ n ξ₀ (Nat.le_succ ℓ)
  have hR_le := Finset.card_le_card hR_sub
  have hC_le := Finset.card_le_card hC_sub
  have hR_eq : (bpCompState r ρ n ξ₀ (ℓ + 1)).1 = (bpCompState r ρ n ξ₀ ℓ).1 :=
    (Finset.eq_of_subset_of_card_le hR_sub (by omega)).symm
  have hC_eq : (bpCompState r ρ n ξ₀ (ℓ + 1)).2 = (bpCompState r ρ n ξ₀ ℓ).2 :=
    (Finset.eq_of_subset_of_card_le hC_sub (by omega)).symm
  exact Prod.ext hR_eq hC_eq

/-! #### Algebraic exponent inequalities for `bootstrapMHat` and `bootstrapBeta` -/

theorem two_mul_bootstrapMHat_lt {r : ℕ} (hr : 2 ≤ r) : 2 * bootstrapMHat r < r := by
  have hq := (le_bootstrapMHat_iff_quad_pos (by omega : 1 ≤ r)).mp
    (le_rfl : bootstrapMHat r ≤ bootstrapMHat r)
  rcases Nat.eq_zero_or_pos (bootstrapMHat r) with h0 | hpos
  · omega
  · have hm1 : (1 : ℝ) ≤ (bootstrapMHat r : ℝ) := by exact_mod_cast hpos
    have hlt : 2 * (bootstrapMHat r : ℝ) < (r : ℝ) := by nlinarith
    exact_mod_cast hlt

theorem one_le_bootstrapGamma {r : ℕ} (hr : 2 ≤ r) : 1 ≤ bootstrapGamma r := by
  rw [bootstrapGamma_def]
  have hle : ((bootstrapMHat r : ℝ) + 2) ≤ (r : ℝ) := by
    exact_mod_cast bootstrapMHat_add_two_le hr
  have hden : (0 : ℝ) < 2 * ((bootstrapMHat r : ℝ) + 2) := by positivity
  rw [one_le_div hden]
  have hm0 : (0 : ℝ) ≤ (bootstrapMHat r : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem bootstrapBeta_antiOn {r : ℕ} (hr : 1 ≤ r) :
    AntitoneOn (bootstrapBeta r) (Set.Iic (bootstrapMHat r + 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Iic] at ha hb
  have hstep : ∀ k ≤ bootstrapMHat r, bootstrapBeta r (k + 1) ≤ bootstrapBeta r k := fun k hk ↦ by
    have hdiff := bootstrapBeta_sub_succ r k
    have hpos := sub_bootstrapGamma_pos_of_le_bootstrapMHat hr hk
    linarith
  have hrec : ∀ d : ℕ, a + d ≤ bootstrapMHat r + 1 →
      bootstrapBeta r (a + d) ≤ bootstrapBeta r a := fun d ↦ by
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have h1 := hstep (a + d) (by omega)
      have h2 := ih (by omega)
      exact (show bootstrapBeta r (a + (d + 1)) = bootstrapBeta r (a + d + 1) by
        rw [Nat.add_assoc]).symm ▸ h1.trans h2
  simpa [Nat.add_sub_of_le hab] using hrec (b - a) (by omega)

theorem bootstrapBeta_add_eq (r a k : ℕ) :
    bootstrapBeta r (a + k) =
      bootstrapBeta r a + (k : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) +
        (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [bootstrapBeta_def, bootstrapBeta_def]
  push_cast
  ring

theorem bootstrapBeta_max_add_le {r b ℓ : ℕ} (hb : b ≤ bootstrapMHat r) (hℓ : ℓ ≤ bootstrapMHat r) :
    bootstrapBeta r (max b ℓ) + (b : ℝ) ≤ (ℓ : ℝ) + bootstrapBeta r ℓ := by
  rcases le_total b ℓ with hle | hle
  · rw [max_eq_right hle]
    have hbℓ : (b : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hle
    linarith
  · rw [max_eq_left hle]
    have hanti := (lemma_bp_lb_dec r).1.antitoneOn
    have h := hanti (Set.mem_Iic.mpr hℓ) (Set.mem_Iic.mpr hb) hle
    linarith

private lemma bootstrapGamma_gt_half_mul {r : ℕ} (hr : 1 ≤ r) :
    ((bootstrapMHat r : ℝ) * ((bootstrapMHat r : ℝ) + 1)) / 2 < bootstrapGamma r := by
  have hq := (le_bootstrapMHat_iff_quad_pos hr).mp (le_rfl : bootstrapMHat r ≤ bootstrapMHat r)
  rw [bootstrapGamma_def]
  have hden : (0 : ℝ) < 2 * ((bootstrapMHat r : ℝ) + 2) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hden]
  nlinarith

/-- **Component exponent bound (step $\beta(m)$ target)**: for a connected component of $s \ge 1$
trigger vertices with $a$ blue rows and $b$ blue columns ($a, b \le \hat{m}$, $s \le \hat{m} + 1$)
requiring at least $u$ black vertices with $2 u \ge s(r - a - b)$ and
$u + s(s - 1) \ge s(r - a - b)$,
$$\beta(b) - u \le s(a - r + \gamma) + \frac{s(s - 1)}{2}.$$ -/
theorem component_exponent_le_step {r a b s u : ℕ} (hr : 2 ≤ r)
    (ha : a ≤ bootstrapMHat r) (hb : b ≤ bootstrapMHat r)
    (hs1 : 1 ≤ s) (hs : s ≤ bootstrapMHat r + 1)
    (hu_half : s * (r - a - b) ≤ 2 * u)
    (hu_grid : s * (r - a - b) ≤ u + s * (s - 1)) :
    bootstrapBeta r b - (u : ℝ) ≤
      (s : ℝ) * ((a : ℝ) - (r : ℝ) + bootstrapGamma r) + (s : ℝ) * ((s : ℝ) - 1) / 2 := by
  have hab_lt : a + b < r := (Nat.add_le_add ha hb).trans_lt
    (by simpa [two_mul] using two_mul_bootstrapMHat_lt hr)
  have hsub_cast : ((r - a - b : ℕ) : ℝ) = (r : ℝ) - (a : ℝ) - (b : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub hs1, Nat.cast_one]
  have hu_grid_R : (s : ℝ) * ((r : ℝ) - (a : ℝ) - (b : ℝ)) ≤
      (u : ℝ) + (s : ℝ) * ((s : ℝ) - 1) := by
    have h : ((s * (r - a - b) : ℕ) : ℝ) ≤ ((u + s * (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast hu_grid
    push_cast at h
    rwa [hsub_cast, hs_sub] at h
  have hu_half_R : (s : ℝ) * ((r : ℝ) - (a : ℝ) - (b : ℝ)) ≤ 2 * (u : ℝ) := by
    have h : ((s * (r - a - b) : ℕ) : ℝ) ≤ ((2 * u : ℕ) : ℝ) := by exact_mod_cast hu_half
    push_cast at h
    rwa [hsub_cast] at h
  have hbeta_b : bootstrapBeta r b + (b : ℝ) ≤ bootstrapGamma r := (lemma_bp_lb_dec r).2 b hb
  by_cases hcase : (b : ℝ) + (s : ℝ) / 2 ≤ bootstrapGamma r
  · have hs1_R : (0 : ℝ) ≤ (s : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith
    have hprod : ((s : ℝ) - 1) * ((b : ℝ) + (s : ℝ) / 2 - bootstrapGamma r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs1_R (by linarith)
    linarith
  · -- The only remaining case is `r = 3, mhat = 1, b = 1, s = 2`.
    push Not at hcase
    have hmh_lt3 : bootstrapMHat r < 3 := by
      by_contra hge
      have hge3 : (3 : ℝ) ≤ (bootstrapMHat r : ℝ) := by exact_mod_cast (not_lt.mp hge)
      have hgt := bootstrapGamma_gt_half_mul (by omega : 1 ≤ r)
      have hb_le : (b : ℝ) ≤ (bootstrapMHat r : ℝ) := by exact_mod_cast hb
      have hs_le : (s : ℝ) ≤ (bootstrapMHat r : ℝ) + 1 := by exact_mod_cast hs
      nlinarith
    have hmh_ne0 : bootstrapMHat r ≠ 0 := by
      intro h0
      have hs_eq1 : s = 1 := by omega
      have hb_eq0 : b = 0 := by omega
      have hg1 := one_le_bootstrapGamma hr
      subst hs_eq1; subst hb_eq0
      norm_num at hcase
      linarith
    have hmh_ne2 : bootstrapMHat r ≠ 2 := by
      intro h2
      have hq := (le_bootstrapMHat_iff_quad_pos (by omega : 1 ≤ r)).mp (le_of_eq h2.symm)
      have hr6 : 6 ≤ r := by
        have hq' : (10 : ℝ) < 2 * (r : ℝ) := by norm_num at hq; linarith
        have : (5 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast Nat.lt_of_lt_of_le (by exact_mod_cast this) le_rfl
      have hg_ge : (15 : ℝ) / 4 ≤ bootstrapGamma r := by
        rw [bootstrapGamma_def, h2]
        have hr6_R : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
        norm_num
        linarith
      have hb_le : (b : ℝ) ≤ 2 := by exact_mod_cast (hb.trans_eq h2)
      have hs_le : (s : ℝ) ≤ 3 := by exact_mod_cast (hs.trans_eq (by omega))
      linarith
    have hmh1 : bootstrapMHat r = 1 := by omega
    have hr3 : r = 3 := by
      by_contra hne3
      have hr4 : 4 ≤ r := by
        rcases eq_or_ne r 2 with rfl | hne2
        · rw [bootstrapMHat_two] at hmh1; omega
        · omega
      have hg_ge : (7 : ℝ) / 3 ≤ bootstrapGamma r := by
        rw [bootstrapGamma_def, hmh1]
        have hr4_R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
        norm_num
        linarith
      have hb_le : (b : ℝ) ≤ 1 := by exact_mod_cast (hb.trans_eq hmh1)
      have hs_le : (s : ℝ) ≤ 2 := by exact_mod_cast (hs.trans_eq (by omega))
      linarith
    subst hr3
    have hb_le1 : b ≤ 1 := hb.trans_eq bootstrapMHat_three
    have hs_le2 : s ≤ 2 := hs.trans_eq (by rw [bootstrapMHat_three])
    have ha_le1 : a ≤ 1 := ha.trans_eq bootstrapMHat_three
    have hg3 : bootstrapGamma 3 = 5 / 3 := bootstrapGamma_three
    have hb1 : b = 1 := by
      by_contra hne
      have hb0 : b = 0 := by omega
      subst hb0
      have hs_R : (s : ℝ) ≤ 2 := by exact_mod_cast hs_le2
      norm_num [hg3] at hcase
      linarith
    have hs2 : s = 2 := by
      by_contra hne
      have hs1' : s = 1 := by omega
      subst hs1'; subst hb1
      norm_num [hg3] at hcase
    subst hb1; subst hs2
    have hbeta1 : bootstrapBeta 3 1 = 1 / 3 := by
      rw [bootstrapBeta_def, hg3]; norm_num
    rw [hbeta1, hg3]
    norm_num at hu_half_R ⊢
    linarith

/-- **Component exponent bound ($\Delta L_m^{(\ell + 1)}$ target)**: for any component with
$a, b, \ell \le \hat{m}$ and $u \ge r - a - b$,
$$\beta(\max(b, \ell)) - u \le a - r + \ell + \beta(\ell).$$ -/
theorem component_exponent_le_delta {r a b ℓ u : ℕ} (hr : 2 ≤ r)
    (ha : a ≤ bootstrapMHat r) (hb : b ≤ bootstrapMHat r) (hℓ : ℓ ≤ bootstrapMHat r)
    (hu : r - a - b ≤ u) :
    bootstrapBeta r (max b ℓ) - (u : ℝ) ≤ (a : ℝ) - (r : ℝ) + (ℓ : ℝ) + bootstrapBeta r ℓ := by
  have hab_lt : a + b < r := (Nat.add_le_add ha hb).trans_lt
    (by simpa [two_mul] using two_mul_bootstrapMHat_lt hr)
  have hu_R : (r : ℝ) - (a : ℝ) - (b : ℝ) ≤ (u : ℝ) := by
    have h : ((r - a - b : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
  have hmax := bootstrapBeta_max_add_le hb hℓ
  linarith

end ClumpsAndExponents

end Papers.arxiv_2305_04378
