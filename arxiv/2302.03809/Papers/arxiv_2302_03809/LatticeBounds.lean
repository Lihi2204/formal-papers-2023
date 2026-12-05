
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.AdaptedCoordinateBounds

/-!
# Planar Lattices, Triangle Area Multiplicity & Non-Collinearity (Section 6 of `arXiv:2302.03809v1`)

This module formalizes the planar lattice foundations and arc non-collinearity lemmas from Section 6
(`\label{sec:lattice}`, lines 1440–1520) of Ralph Howard, *"Shur type comparison theorems for
affine curves with application to lattice point estimates"*, `arXiv:2302.03809v1`:

- **Definition 6.1 & Fundamental Area (lines 1444–1456):** `PlaneLattice`, `PlaneLattice.std`, and
  `PlaneLattice.fundamentalArea` $A_\Lambda = |v_1 \wedge v_2|$.
- **Proposition 6.2 (`\label{prop:lat-triangle}`) & Odd-Conic Parity Example:**
  `triangleArea_lattice_eq_half_mul_nat`
  ($\mathrm{area}(\triangle p_1 p_2 p_3) = \frac{\mathfrak{m}}{2} A_\Lambda$)
  and `odd_conic_triangleArea_std_ge` ($\mathrm{area}(\triangle p_1 p_2 p_3) \ge 1$ on
  $ax^2 + bxy + cy^2 = R$ with $a, c, R$ odd and $b$ even).
- **Definition 6.3 (`\label{def:m_C}`):**
  `latticeTriangleMultiplicity` $\mathfrak{m}(\mathcal{C}, \Lambda)$.
- **Arc Non-Collinearity Helpers:** `triangleArea_ne_zero_of_convexBoundary` and
  `strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds`.
-/

namespace Papers.arxiv_2302_03809

open Set Filter MeasureTheory
open scoped Topology

public section

noncomputable section

section PlanarLatticeDefinitions

private lemma contDiffOn_deriv_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} (hU : IsOpen U) {m : ℕ} {h : ℝ → E}
    (hh : ContDiffOn ℝ (m + 1 : ℕ) h U) : ContDiffOn ℝ m (deriv h) U := by
  have hh' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) h U := by exact_mod_cast hh
  exact ((contDiffOn_succ_iff_deriv_of_isOpen hU).1 hh').2.2

/-- **Definition 6.1 (lines 1444–1451):** a planar lattice $\Lambda(v_0, v_1, v_2)$ with origin
$v_0 \in \mathbb{R}^2$ and linearly independent generators $v_1, v_2 \in \mathbb{R}^2$. -/
@[ext] structure PlaneLattice where
  /-- Base point (origin) $v_0 \in \mathbb{R}^2$ of the lattice. -/
  origin : EuclideanSpace ℝ (Fin 2)
  /-- First basis vector $v_1 \in \mathbb{R}^2$. -/
  gen₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second basis vector $v_2 \in \mathbb{R}^2$. -/
  gen₂ : EuclideanSpace ℝ (Fin 2)
  /-- Linear independence condition $v_1 \wedge v_2 \ne 0$. -/
  det_ne_zero : Affine.planarDetForm ![gen₁, gen₂] ≠ 0

/-- The underlying point set $\{v_0 + m v_1 + n v_2 : m, n \in \mathbb{Z}\}$ of a planar
lattice (**Definition 6.1**, line 1449). -/
@[expose] def PlaneLattice.carrier (Λ : PlaneLattice) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ m n : ℤ, p = Λ.origin + (m : ℝ) • Λ.gen₁ + (n : ℝ) • Λ.gen₂}

theorem PlaneLattice.carrier_def (Λ : PlaneLattice) :
    Λ.carrier = {p | ∃ m n : ℤ, p = Λ.origin + (m : ℝ) • Λ.gen₁ + (n : ℝ) • Λ.gen₂} := rfl

instance : Membership (EuclideanSpace ℝ (Fin 2)) PlaneLattice where
  mem Λ p := p ∈ Λ.carrier

theorem PlaneLattice.mem_iff (Λ : PlaneLattice) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Λ ↔ ∃ m n : ℤ, p = Λ.origin + (m : ℝ) • Λ.gen₁ + (n : ℝ) • Λ.gen₂ := Iff.rfl

theorem PlaneLattice.origin_mem (Λ : PlaneLattice) : Λ.origin ∈ Λ :=
  ⟨0, 0, by simp⟩

theorem PlaneLattice.origin_add_gen₁_mem (Λ : PlaneLattice) : Λ.origin + Λ.gen₁ ∈ Λ :=
  ⟨1, 0, by simp⟩

theorem PlaneLattice.origin_add_gen₂_mem (Λ : PlaneLattice) : Λ.origin + Λ.gen₂ ∈ Λ :=
  ⟨0, 1, by simp⟩

/-- The standard integer lattice $\mathbb{Z}^2 \subset \mathbb{R}^2$. -/
def PlaneLattice.std : PlaneLattice where
  origin := 0
  gen₁ := WithLp.toLp 2 ![1, 0]
  gen₂ := WithLp.toLp 2 ![0, 1]
  det_ne_zero := by simp [Affine.planarDetForm_apply]

theorem PlaneLattice.mem_std_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ PlaneLattice.std ↔ ∃ m n : ℤ, p 0 = m ∧ p 1 = n := by
  rw [PlaneLattice.mem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [PlaneLattice.std], by simp [PlaneLattice.std]⟩
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨m, n, ?_⟩
    ext i; fin_cases i <;> simp [PlaneLattice.std, hm, hn]

/-- The fundamental domain area $A_\Lambda := |v_1 \wedge v_2|$ of a planar lattice
(lines 1452–1456). -/
@[expose] def PlaneLattice.fundamentalArea (Λ : PlaneLattice) : ℝ :=
  |Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]|

theorem PlaneLattice.fundamentalArea_def (Λ : PlaneLattice) :
    Λ.fundamentalArea = |Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]| := rfl

theorem PlaneLattice.fundamentalArea_pos (Λ : PlaneLattice) : 0 < Λ.fundamentalArea :=
  abs_pos.2 Λ.det_ne_zero

@[simp] theorem PlaneLattice.std_fundamentalArea : PlaneLattice.std.fundamentalArea = 1 := by
  simp [PlaneLattice.fundamentalArea, PlaneLattice.std, Affine.planarDetForm_apply]

private lemma planarDetForm_linearComb_pair (a₁ b₁ a₂ b₂ : ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    Affine.planarDetForm ![a₁ • v₁ + b₁ • v₂, a₂ • v₁ + b₂ • v₂] =
      (a₁ * b₂ - b₁ * a₂) * Affine.planarDetForm ![v₁, v₂] := by
  simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Proposition 6.2 (`\label{prop:lat-triangle}`, lines 1458–1477):**
For any three points $p_1, p_2, p_3 \in \Lambda$,
$\mathrm{area}(\triangle p_1 p_2 p_3) = \frac{\mathfrak{m}}{2} A_\Lambda$ for some
$\mathfrak{m} \in \mathbb{N}$; when $p_1, p_2, p_3$ are non-collinear, $\mathfrak{m} \ge 1$ and
$\mathrm{area}(\triangle p_1 p_2 p_3) \ge A_\Lambda / 2$. -/
theorem triangleArea_lattice_eq_half_mul_nat (Λ : PlaneLattice)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ ∈ Λ) (hp₂ : p₂ ∈ Λ) (hp₃ : p₃ ∈ Λ) :
    ∃ m : ℕ, triangleArea p₁ p₂ p₃ = (m : ℝ) / 2 * Λ.fundamentalArea ∧
      (triangleArea p₁ p₂ p₃ ≠ 0 → 0 < m ∧ Λ.fundamentalArea / 2 ≤ triangleArea p₁ p₂ p₃) := by
  obtain ⟨m₁, n₁, rfl⟩ := hp₁
  obtain ⟨m₂, n₂, rfl⟩ := hp₂
  obtain ⟨m₃, n₃, rfl⟩ := hp₃
  let d : ℤ := (m₂ - m₁) * (n₃ - n₁) - (n₂ - n₁) * (m₃ - m₁)
  have hsub1 : (Λ.origin + (m₂ : ℝ) • Λ.gen₁ + (n₂ : ℝ) • Λ.gen₂) -
      (Λ.origin + (m₁ : ℝ) • Λ.gen₁ + (n₁ : ℝ) • Λ.gen₂) =
      ((m₂ - m₁ : ℤ) : ℝ) • Λ.gen₁ + ((n₂ - n₁ : ℤ) : ℝ) • Λ.gen₂ := by
    push_cast; module
  have hsub2 : (Λ.origin + (m₃ : ℝ) • Λ.gen₁ + (n₃ : ℝ) • Λ.gen₂) -
      (Λ.origin + (m₁ : ℝ) • Λ.gen₁ + (n₁ : ℝ) • Λ.gen₂) =
      ((m₃ - m₁ : ℤ) : ℝ) • Λ.gen₁ + ((n₃ - n₁ : ℤ) : ℝ) • Λ.gen₂ := by
    push_cast; module
  have hdet : Affine.planarDetForm
      ![(Λ.origin + (m₂ : ℝ) • Λ.gen₁ + (n₂ : ℝ) • Λ.gen₂) -
          (Λ.origin + (m₁ : ℝ) • Λ.gen₁ + (n₁ : ℝ) • Λ.gen₂),
        (Λ.origin + (m₃ : ℝ) • Λ.gen₁ + (n₃ : ℝ) • Λ.gen₂) -
          (Λ.origin + (m₁ : ℝ) • Λ.gen₁ + (n₁ : ℝ) • Λ.gen₂)] =
      (d : ℝ) * Affine.planarDetForm ![Λ.gen₁, Λ.gen₂] := by
    rw [hsub1, hsub2, planarDetForm_linearComb_pair]
    congr 1; dsimp [d]; push_cast; ring
  have hd_natAbs : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  refine ⟨d.natAbs, ?_, ?_⟩
  · rw [triangleArea_def, hdet, abs_mul, PlaneLattice.fundamentalArea, hd_natAbs]
    ring
  · intro hne
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply hne
      rw [triangleArea_def, hdet, hd0]
      simp
    have hm_pos : 0 < d.natAbs := Int.natAbs_pos.2 hd_ne
    have hm_ge : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hm_pos
    refine ⟨hm_pos, ?_⟩
    rw [triangleArea_def, hdet, abs_mul, PlaneLattice.fundamentalArea, ← hd_natAbs]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hm_ge) (by norm_num)

/-- **Odd-conic parity example (lines 1479–1496):**
If $a, c, R \in \mathbb{Z}$ are odd and $b \in \mathbb{Z}$ is even, then any three non-collinear
integer points $p_1, p_2, p_3 \in \mathbb{Z}^2$ lying on $a x^2 + b x y + c y^2 = R$ span a
triangle of area at least $1 = \frac{2}{2} A_{\mathbb{Z}^2}$. -/
theorem odd_conic_triangleArea_std_ge {a b c R : ℤ}
    (ha : Odd a) (hb : Even b) (hc : Odd c) (hR : Odd R)
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (h1 : a * x₁ ^ 2 + b * x₁ * y₁ + c * y₁ ^ 2 = R)
    (h2 : a * x₂ ^ 2 + b * x₂ * y₂ + c * y₂ ^ 2 = R)
    (h3 : a * x₃ ^ 2 + b * x₃ * y₃ + c * y₃ ^ 2 = R)
    (hnc : triangleArea (WithLp.toLp 2 ![(x₁ : ℝ), (y₁ : ℝ)])
      (WithLp.toLp 2 ![(x₂ : ℝ), (y₂ : ℝ)])
      (WithLp.toLp 2 ![(x₃ : ℝ), (y₃ : ℝ)]) ≠ 0) :
    1 ≤ triangleArea (WithLp.toLp 2 ![(x₁ : ℝ), (y₁ : ℝ)])
      (WithLp.toLp 2 ![(x₂ : ℝ), (y₂ : ℝ)])
      (WithLp.toLp 2 ![(x₃ : ℝ), (y₃ : ℝ)]) := by
  have hparity : ∀ x y : ℤ, a * x ^ 2 + b * x * y + c * y ^ 2 = R →
      (x % 2 = 1 ∧ y % 2 = 0) ∨ (x % 2 = 0 ∧ y % 2 = 1) := by
    intro x y hxy
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kb, rfl⟩ := hb
    obtain ⟨kc, rfl⟩ := hc
    obtain ⟨kR, rfl⟩ := hR
    have hx_mod := Int.emod_two_eq_zero_or_one x
    have hy_mod := Int.emod_two_eq_zero_or_one y
    have hsq_x : x ^ 2 % 2 = x % 2 := by
      rcases hx_mod with hx0 | hx1
      · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hx0; ring_nf; omega
      · have hq : x = 2 * (x / 2) + 1 := by omega
        rw [hq]; ring_nf; omega
    have hsq_y : y ^ 2 % 2 = y % 2 := by
      rcases hy_mod with hy0 | hy1
      · obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero hy0; ring_nf; omega
      · have hq : y = 2 * (y / 2) + 1 := by omega
        rw [hq]; ring_nf; omega
    have ha_m : (2 * ka + 1) % 2 = 1 := by omega
    have hb_m : (kb + kb) % 2 = 0 := by omega
    have hc_m : (2 * kc + 1) % 2 = 1 := by omega
    have hR_m : (2 * kR + 1) % 2 = 1 := by omega
    have hmod := congrArg (· % 2) hxy
    rw [Int.add_emod, Int.add_emod ((2 * ka + 1) * x ^ 2),
      Int.mul_emod (2 * ka + 1), Int.mul_emod ((kb + kb) * x),
      Int.mul_emod (kb + kb), Int.mul_emod (2 * kc + 1),
      ha_m, hb_m, hc_m, hR_m, hsq_x, hsq_y] at hmod
    simp only [one_mul, zero_mul, Int.zero_emod, add_zero] at hmod
    omega
  have hp1 := hparity x₁ y₁ h1
  have hp2 := hparity x₂ y₂ h2
  have hp3 := hparity x₃ y₃ h3
  have h_even_odd : ∀ u v : ℤ, (u % 2 = 1 ∧ v % 2 = 0) ∨ (u % 2 = 0 ∧ v % 2 = 1) →
      ∃ p q : ℤ, (u = 2 * p + 1 ∧ v = 2 * q) ∨ (u = 2 * p ∧ v = 2 * q + 1) :=
    fun u v h ↦ ⟨u / 2, v / 2, by omega⟩
  obtain ⟨a₁, b₁, h1'⟩ := h_even_odd x₁ y₁ hp1
  obtain ⟨a₂, b₂, h2'⟩ := h_even_odd x₂ y₂ hp2
  obtain ⟨a₃, b₃, h3'⟩ := h_even_odd x₃ y₃ hp3
  let d : ℤ := (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)
  have hd_even : d % 2 = 0 := by
    dsimp [d]
    rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h3' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (ring_nf; omega)
  have htri : triangleArea (WithLp.toLp 2 ![(x₁ : ℝ), (y₁ : ℝ)])
      (WithLp.toLp 2 ![(x₂ : ℝ), (y₂ : ℝ)])
      (WithLp.toLp 2 ![(x₃ : ℝ), (y₃ : ℝ)]) = |(d : ℝ)| / 2 := by
    simp only [triangleArea_def, Affine.planarDetForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply]
    congr 2; dsimp [d]; push_cast; ring
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hnc; rw [htri, hd0]; simp
  have hd_abs : (2 : ℤ) ≤ |d| := by
    rcases lt_trichotomy d 0 with hneg | h | hpos
    · rw [abs_of_neg hneg]; omega
    · exact absurd h hd_ne
    · rw [abs_of_pos hpos]; omega
  have hd_abs_real : (2 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hd_abs
  rw [htri]; linarith

/-- **Definition 6.3 (`\label{def:m_C}`, lines 1500–1507):**
$\mathfrak{m}(\mathcal{C}, \Lambda)$ is the largest positive integer $m \ge 1$ such that
$\mathrm{area}(\triangle p_1 p_2 p_3) \ge \frac{m}{2} A_\Lambda$ for all pairwise distinct
points $p_1, p_2, p_3 \in \Lambda \cap \mathcal{C}$ (and $1$ when
$\#(\Lambda \cap \mathcal{C}) \le 2$ or a collinear triple is present). -/
noncomputable def latticeTriangleMultiplicity
    (S : Set (EuclideanSpace ℝ (Fin 2))) (Λ : PlaneLattice) : ℕ :=
  by
    classical
    let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧
      ∀ p₁ ∈ S, p₁ ∈ Λ → ∀ p₂ ∈ S, p₂ ∈ Λ → ∀ p₃ ∈ S, p₃ ∈ Λ →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        ((m : ℝ) / 2) * Λ.fundamentalArea ≤ triangleArea p₁ p₂ p₃
    exact if (∃ m, P m) ∧ BddAbove {m : ℕ | P m} then sSup {m : ℕ | P m} else 1

theorem one_le_latticeTriangleMultiplicity
    (S : Set (EuclideanSpace ℝ (Fin 2))) (Λ : PlaneLattice) :
    1 ≤ latticeTriangleMultiplicity S Λ := by
  classical
  dsimp only [latticeTriangleMultiplicity]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h.1
    exact hm.1.trans (le_csSup h.2 hm)
  · exact le_rfl

theorem latticeTriangleMultiplicity_spec
    {S : Set (EuclideanSpace ℝ (Fin 2))} {Λ : PlaneLattice}
    (hnc : ∀ p₁ ∈ S, p₁ ∈ Λ → ∀ p₂ ∈ S, p₂ ∈ Λ → ∀ p₃ ∈ S, p₃ ∈ Λ →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → triangleArea p₁ p₂ p₃ ≠ 0)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁S : p₁ ∈ S) (hp₁Λ : p₁ ∈ Λ) (hp₂S : p₂ ∈ S) (hp₂Λ : p₂ ∈ Λ)
    (hp₃S : p₃ ∈ S) (hp₃Λ : p₃ ∈ Λ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    ((latticeTriangleMultiplicity S Λ : ℝ) / 2) * Λ.fundamentalArea ≤
      triangleArea p₁ p₂ p₃ := by
  classical
  let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧
    ∀ q₁ ∈ S, q₁ ∈ Λ → ∀ q₂ ∈ S, q₂ ∈ Λ → ∀ q₃ ∈ S, q₃ ∈ Λ →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ((m : ℝ) / 2) * Λ.fundamentalArea ≤ triangleArea q₁ q₂ q₃
  have hP1 : P 1 := by
    refine ⟨le_rfl, fun q₁ hq₁S hq₁Λ q₂ hq₂S hq₂Λ q₃ hq₃S hq₃Λ hq12 hq13 hq23 ↦ ?_⟩
    obtain ⟨_, _, hge⟩ := triangleArea_lattice_eq_half_mul_nat Λ hq₁Λ hq₂Λ hq₃Λ
    linarith [(hge (hnc q₁ hq₁S hq₁Λ q₂ hq₂S hq₂Λ q₃ hq₃S hq₃Λ hq12 hq13 hq23)).2]
  have hbdd : BddAbove {m : ℕ | P m} := by
    refine ⟨⌈2 * triangleArea p₁ p₂ p₃ / Λ.fundamentalArea⌉₊, fun m hm ↦ ?_⟩
    have hle := hm.2 p₁ hp₁S hp₁Λ p₂ hp₂S hp₂Λ p₃ hp₃S hp₃Λ h12 h13 h23
    have hreal : (m : ℝ) ≤ 2 * triangleArea p₁ p₂ p₃ / Λ.fundamentalArea := by
      rw [le_div_iff₀ Λ.fundamentalArea_pos]; linarith
    exact Nat.cast_le.1 (hreal.trans (Nat.le_ceil _))
  have hmem : sSup {m : ℕ | P m} ∈ {m : ℕ | P m} :=
    Nat.sSup_mem ⟨1, hP1⟩ hbdd
  have heq : latticeTriangleMultiplicity S Λ = sSup {m : ℕ | P m} := by
    dsimp only [latticeTriangleMultiplicity]
    exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot ⟨⟨1, hP1⟩, hbdd⟩)
  rw [heq]
  exact hmem.2 p₁ hp₁S hp₁Λ p₂ hp₂S hp₂Λ p₃ hp₃S hp₃Λ h12 h13 h23

theorem latticeTriangleMultiplicity_le_of_subset
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂) (Λ : PlaneLattice)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁S : p₁ ∈ S₁) (hp₁Λ : p₁ ∈ Λ) (hp₂S : p₂ ∈ S₁) (hp₂Λ : p₂ ∈ Λ)
    (hp₃S : p₃ ∈ S₁) (hp₃Λ : p₃ ∈ Λ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    latticeTriangleMultiplicity S₂ Λ ≤ latticeTriangleMultiplicity S₁ Λ := by
  classical
  let P : Set (EuclideanSpace ℝ (Fin 2)) → ℕ → Prop := fun S m ↦ 1 ≤ m ∧
    ∀ q₁ ∈ S, q₁ ∈ Λ → ∀ q₂ ∈ S, q₂ ∈ Λ → ∀ q₃ ∈ S, q₃ ∈ Λ →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ((m : ℝ) / 2) * Λ.fundamentalArea ≤ triangleArea q₁ q₂ q₃
  by_cases h2 : (∃ m, P S₂ m) ∧ BddAbove {m : ℕ | P S₂ m}
  · have hbdd1 : BddAbove {m : ℕ | P S₁ m} := by
      refine ⟨⌈2 * triangleArea p₁ p₂ p₃ / Λ.fundamentalArea⌉₊, fun m hm ↦ ?_⟩
      have hle := hm.2 p₁ hp₁S hp₁Λ p₂ hp₂S hp₂Λ p₃ hp₃S hp₃Λ h12 h13 h23
      have hreal : (m : ℝ) ≤ 2 * triangleArea p₁ p₂ p₃ / Λ.fundamentalArea := by
        rw [le_div_iff₀ Λ.fundamentalArea_pos]; linarith
      exact Nat.cast_le.1 (hreal.trans (Nat.le_ceil _))
    have hsubP : {m : ℕ | P S₂ m} ⊆ {m : ℕ | P S₁ m} := fun m hm ↦
      ⟨hm.1, fun q₁ hq₁S hq₁Λ q₂ hq₂S hq₂Λ q₃ hq₃S hq₃Λ hq12 hq13 hq23 ↦
        hm.2 q₁ (hsub hq₁S) hq₁Λ q₂ (hsub hq₂S) hq₂Λ q₃ (hsub hq₃S) hq₃Λ hq12 hq13 hq23⟩
    have heq1 : latticeTriangleMultiplicity S₁ Λ = sSup {m : ℕ | P S₁ m} := by
      dsimp only [latticeTriangleMultiplicity]
      exact ite_eq_left_iff.2 fun hnot ↦
        False.elim (hnot ⟨⟨h2.1.choose, hsubP h2.1.choose_spec⟩, hbdd1⟩)
    have heq2 : latticeTriangleMultiplicity S₂ Λ = sSup {m : ℕ | P S₂ m} := by
      dsimp only [latticeTriangleMultiplicity]
      exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot h2)
    rw [heq1, heq2]
    exact csSup_le_csSup hbdd1 h2.1 hsubP
  · have heq2 : latticeTriangleMultiplicity S₂ Λ = 1 := by
      dsimp only [latticeTriangleMultiplicity]
      exact ite_eq_right_iff.2 fun hpos ↦ False.elim (h2 hpos)
    rw [heq2]
    exact one_le_latticeTriangleMultiplicity S₁ Λ

end PlanarLatticeDefinitions

section FiniteCardAndArcGeometryHelpers

theorem exists_three_of_not_finite_ncard_le_two
    {α : Type*} {T : Set α} (h : ¬ (T.Finite ∧ T.ncard ≤ 2)) :
    ∃ p₁ ∈ T, ∃ p₂ ∈ T, ∃ p₃ ∈ T, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  by_cases hfin : T.Finite
  · have hlt : 2 < hfin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card T hfin]
      exact lt_of_not_ge fun hle ↦ h ⟨hfin, hle⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.1 hlt
    exact ⟨p₁, hfin.mem_toFinset.1 hp₁, p₂, hfin.mem_toFinset.1 hp₂,
      p₃, hfin.mem_toFinset.1 hp₃, h12, h13, h23⟩
  · have hne1 : T.Nonempty := Set.nonempty_iff_ne_empty.2 fun h0 ↦ hfin (h0 ▸ Set.finite_empty)
    obtain ⟨p₁, hp₁⟩ := hne1
    have hinf2 : ¬ (T \ {p₁}).Finite := fun hf ↦
      hfin ((hf.insert p₁).subset (fun x hx ↦ by
        by_cases hxp : x = p₁
        · exact Or.inl hxp
        · exact Or.inr ⟨hx, hxp⟩))
    have hne2 : (T \ {p₁}).Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h0 ↦ hinf2 (h0 ▸ Set.finite_empty)
    obtain ⟨p₂, hp₂, hp₂1⟩ := hne2
    have hinf3 : ¬ (T \ {p₁, p₂}).Finite := fun hf ↦
      hfin (((hf.insert p₁).insert p₂).subset (fun x hx ↦ by
        by_cases h2 : x = p₂
        · exact Or.inl h2
        · by_cases h1 : x = p₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨hx, by simp [h1, h2]⟩)))
    have hne3 : (T \ {p₁, p₂}).Nonempty :=
      Set.nonempty_iff_ne_empty.2 fun h0 ↦ hinf3 (h0 ▸ Set.finite_empty)
    obtain ⟨p₃, hp₃, hp₃12⟩ := hne3
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp₂1 hp₃12
    exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, Ne.symm hp₂1, Ne.symm hp₃12.1, Ne.symm hp₃12.2⟩

theorem exists_four_of_not_finite_ncard_le_three
    {α : Type*} {T : Set α} (h : ¬ (T.Finite ∧ T.ncard ≤ 3)) :
    ∃ p₁ ∈ T, ∃ p₂ ∈ T, ∃ p₃ ∈ T, ∃ p₄ ∈ T,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ := by
  have h1 : ¬ (T.Finite ∧ T.ncard ≤ 2) := fun ⟨hf, hc⟩ ↦ h ⟨hf, hc.trans (by decide)⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := exists_three_of_not_finite_ncard_le_two h1
  have hne4 : (T \ {p₁, p₂, p₃}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hfin_sub : ({p₁, p₂, p₃} : Set α).Finite := by simp
    have hfinT : T.Finite := hfin_sub.subset hemp
    have hcard_le : T.ncard ≤ ({p₁, p₂, p₃} : Set α).ncard := Set.ncard_le_ncard hemp hfin_sub
    have hcard3 : ({p₁, p₂, p₃} : Set α).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (by rw [Set.ncard_singleton]))))
    exact h ⟨hfinT, hcard_le.trans hcard3⟩
  obtain ⟨p₄, hp₄, hp₄123⟩ := hne4
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp₄123
  exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄,
    h12, h13, Ne.symm hp₄123.1, h23, Ne.symm hp₄123.2.1, Ne.symm hp₄123.2.2⟩

theorem sort_three_reals {s₁ s₂ s₃ : ℝ} (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ < t₂ ∧ t₂ < t₃ ∧
      ({t₁, t₂, t₃} : Set ℝ) = {s₁, s₂, s₃} := by
  rcases lt_or_gt_of_ne h12 with h₁₂ | h₂₁
  · rcases lt_or_gt_of_ne h23 with h₂₃ | h₃₂
    · exact ⟨s₁, s₂, s₃, h₁₂, h₂₃, rfl⟩
    · rcases lt_or_gt_of_ne h13 with h₁₃ | h₃₁
      · refine ⟨s₁, s₃, s₂, h₁₃, h₃₂, ?_⟩
        ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      · refine ⟨s₃, s₁, s₂, h₃₁, h₁₂, ?_⟩
        ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  · rcases lt_or_gt_of_ne h13 with h₁₃ | h₃₁
    · refine ⟨s₂, s₁, s₃, h₂₁, h₁₃, ?_⟩
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    · rcases lt_or_gt_of_ne h23 with h₂₃ | h₃₂
      · refine ⟨s₂, s₃, s₁, h₂₃, h₃₁, ?_⟩
        ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
      · refine ⟨s₃, s₂, s₁, h₃₂, h₂₁, ?_⟩
        ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto

private lemma not_supporting_hyperplane_at_two_points
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hinj : InjOn c (Icc a b))
    {s₂ q : ℝ} (hs₂_oo : s₂ ∈ Ioo a b) (hq : q ∈ Icc a b) (hq_ne : q ≠ s₂)
    (fM : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (hfM_D_s2 : ∀ y ∈ D, fM (c s₂) < fM y)
    (hfM_q_eq : fM (c q) = fM (c s₂)) : False := by
  obtain ⟨hD_conv, hD_open, hfront, hinward⟩ := hD
  have hs₂ : s₂ ∈ Icc a b := Ioo_subset_Icc_self hs₂_oo
  have hd_2 : HasDerivAt c (derivWithin c (Icc a b) s₂) s₂ :=
    (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero s₂
      hs₂).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs₂_oo.1 hs₂_oo.2)
  obtain ⟨ε, hε_pos, hε⟩ := hinward s₂ hs₂
  have hW : Affine.planarDetForm ![derivWithin c (Icc a b) s₂,
      iteratedDerivWithin 2 c (Icc a b) s₂] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₂
  have hd_eq_ab : ∀ u ∈ Ioo a b, deriv c u = derivWithin c (Icc a b) u := fun u hu ↦
    (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero u
      (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu.1 hu.2) |>.deriv
  have hc'_cd1_ab : ContDiffOn ℝ 1 (deriv c) (Ioo a b) :=
    contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 1) (hunit.contDiffOn.mono Ioo_subset_Icc_self)
  have h2c_eq_ab : ∀ u ∈ Ioo a b, deriv (deriv c) u = iteratedDerivWithin 2 c (Icc a b) u := by
    intro u hu
    have hu_cc : u ∈ Icc a b := Ioo_subset_Icc_self hu
    have hdd := ((hc'_cd1_ab.differentiableOn one_ne_zero u hu).differentiableAt
      (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      ← hdd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab u hu_cc)]
    exact Filter.EventuallyEq.derivWithin_eq
      (by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with v hv
        exact hd_eq_ab v hv)
      (hd_eq_ab u hu)
  have h2c_at_ab : ∀ u ∈ Ioo a b,
      HasDerivAt (deriv c) (iteratedDerivWithin 2 c (Icc a b) u) u := by
    intro u hu
    have hdd := ((hc'_cd1_ab.differentiableOn one_ne_zero u hu).differentiableAt
      (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    rwa [h2c_eq_ab u hu] at hdd
  have hfM_cl_s2 : ∀ y ∈ closure D, fM (c s₂) ≤ fM y :=
    closure_minimal (fun y hy ↦ (hfM_D_s2 y hy).le) (isClosed_le continuous_const fM.continuous)
  have hmin_M : IsLocalMin (fun τ ↦ fM (c τ)) s₂ := by
    filter_upwards [Icc_mem_nhds hs₂_oo.1 hs₂_oo.2] with τ hτ
    exact hfM_cl_s2 (c τ) (frontier_subset_closure (hfront (mem_image_of_mem c hτ)))
  have hfM'0 : fM (derivWithin c (Icc a b) s₂) = 0 :=
    hmin_M.hasDerivAt_eq_zero (fM.hasFDerivAt.comp_hasDerivAt s₂ hd_2)
  let e₁ := derivWithin c (Icc a b) s₂
  let e₂ := iteratedDerivWithin 2 c (Icc a b) s₂
  let x₀ := c s₂ + (ε / 2) • e₂
  have hx₀_D : x₀ ∈ D := hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩
  have hfMx₀ := hfM_D_s2 x₀ hx₀_D
  dsimp [x₀] at hfMx₀
  rw [map_add, map_smul, smul_eq_mul] at hfMx₀
  have hfMe₂ : 0 < fM e₂ := (pos_iff_pos_of_mul_pos (by linarith)).1 (half_pos hε_pos)
  let u_q := Affine.planarDetForm ![c q - c s₂, e₂]
  have hcq_cram := Affine.cramer_frame_expansion (by simp) hW (c q - c s₂)
  have hfq_v : Affine.planarDetForm ![e₁, c q - c s₂] = 0 := by
    have h1 := congrArg fM hcq_cram
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfM'0, mul_zero,
      zero_add, hfM_q_eq, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hfMe₂.ne'
  have hcq_eq : c q - c s₂ = u_q • e₁ := by
    have h1 : c q - c s₂ = u_q • e₁ + Affine.planarDetForm ![e₁, c q - c s₂] • e₂ := hcq_cram
    rw [hfq_v, zero_smul, add_zero] at h1
    exact h1
  have hu_q_ne : u_q ≠ 0 := by
    intro hu0
    rw [hu0, zero_smul, sub_eq_zero] at hcq_eq
    exact hq_ne (hinj hq hs₂ hcq_eq)
  have hmem_tri : ∀ {β_q β₀ : ℝ}, 0 < β_q → 0 < β₀ → β_q + β₀ < 1 →
      c s₂ + (β_q * u_q) • e₁ + (β₀ * (ε / 2)) • e₂ ∈ D := by
    intro β_q β₀ hβq hβ₀ hβsum
    have h1m : 0 < 1 - β₀ := by linarith
    let γ := β_q / (1 - β₀)
    have hγ0 : 0 ≤ γ := div_nonneg hβq.le h1m.le
    have hγ1 : γ ≤ 1 := (div_le_one h1m).2 (by linarith)
    let q₁ := (1 - γ) • c s₂ + γ • c q
    have hq₁_cl : q₁ ∈ closure D := hD_conv.closure
      (frontier_subset_closure (hfront (mem_image_of_mem c hs₂)))
      (frontier_subset_closure (hfront (mem_image_of_mem c hq)))
      (sub_nonneg.2 hγ1) hγ0 (sub_add_cancel 1 γ)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hD_open x₀ hx₀_D
    obtain ⟨q₁', hq₁'_D, hq₁'_dist⟩ := Metric.mem_closure_iff.1 hq₁_cl
      ((β₀ / (1 - β₀)) * r) (mul_pos (div_pos hβ₀ h1m) hr_pos)
    let x₀' := x₀ + ((1 - β₀) / β₀) • (q₁ - q₁')
    have hx₀'_D : x₀' ∈ D := by
      apply hr_ball
      have hdiff : x₀' - x₀ = ((1 - β₀) / β₀) • (q₁ - q₁') := by dsimp [x₀']; module
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul,
        Real.norm_of_nonneg (div_nonneg h1m.le hβ₀.le), ← dist_eq_norm]
      calc ((1 - β₀) / β₀) * dist q₁ q₁' < ((1 - β₀) / β₀) * ((β₀ / (1 - β₀)) * r) :=
            mul_lt_mul_of_pos_left hq₁'_dist (div_pos h1m hβ₀)
        _ = r := by field_simp [h1m.ne', hβ₀.ne']
    have hconv_D : (1 - β₀) • q₁' + β₀ • x₀' ∈ D :=
      hD_conv hq₁'_D hx₀'_D h1m.le hβ₀.le (sub_add_cancel 1 β₀)
    have hcomb_eq : (1 - β₀) • q₁' + β₀ • x₀' =
        c s₂ + (β_q * u_q) • e₁ + (β₀ * (ε / 2)) • e₂ := by
      have h1 : (1 - β₀) • q₁' + β₀ • x₀' = (1 - β₀) • q₁ + β₀ • x₀ := by
        dsimp [x₀']
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ₀.ne', smul_sub]
        module
      have h2 : (1 - β₀) • q₁ = (1 - β₀) • c s₂ + β_q • (u_q • e₁) := by
        have hsc : (1 - β₀) * (1 - γ) = 1 - β₀ - β_q := by
          dsimp [γ]; field_simp [h1m.ne']
        have hsc2 : (1 - β₀) * γ = β_q := by
          dsimp [γ]; exact mul_div_cancel₀ _ h1m.ne'
        dsimp [q₁]
        rw [smul_add, smul_smul, smul_smul, hsc, hsc2, ← hcq_eq, sub_smul, smul_sub]
        module
      rw [h1, h2]
      dsimp [x₀]
      rw [smul_add, smul_smul, smul_smul]
      module
    rwa [hcomb_eq] at hconv_D
  let u : ℝ → ℝ := fun τ ↦ Affine.planarDetForm ![c τ - c s₂, e₂]
  let v : ℝ → ℝ := fun τ ↦ Affine.planarDetForm ![e₁, c τ - c s₂]
  have hu_formula : ∀ τ, u τ = ((c τ - c s₂) 0) * e₂ 1 - ((c τ - c s₂) 1) * e₂ 0 := fun τ ↦ by
    simp [u, Affine.planarDetForm_apply]
  have hv_formula : ∀ τ, v τ = e₁ 0 * ((c τ - c s₂) 1) - e₁ 1 * ((c τ - c s₂) 0) := fun τ ↦ by
    simp [v, Affine.planarDetForm_apply]
  have hu_s2 : u s₂ = 0 := by simp [hu_formula]
  have hv_s2 : v s₂ = 0 := by simp [hv_formula]
  have hu_deriv : HasDerivAt u 1 s₂ := by
    have hd0 : HasDerivAt (fun τ ↦ (c τ - c s₂) 0) (e₁ 0) s₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s₂
        (hd_2.sub_const (c s₂))
    have hd1 : HasDerivAt (fun τ ↦ (c τ - c s₂) 1) (e₁ 1) s₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s₂
        (hd_2.sub_const (c s₂))
    have hdet1 : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = 1 := by
      simpa [e₁, e₂, Affine.planarDetForm_apply] using hW
    rw [← hdet1]
    exact ((hd0.mul_const (e₂ 1)).sub (hd1.mul_const (e₂ 0))).congr_of_eventuallyEq
      (Eventually.of_forall hu_formula)
  have hv_deriv : ∀ τ ∈ Ioo a b, HasDerivAt v (Affine.planarDetForm ![e₁, deriv c τ]) τ := by
    intro τ hτ
    have hdτ := (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero τ
      (Ioo_subset_Icc_self hτ)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    rw [← hd_eq_ab τ hτ] at hdτ
    have hd0 : HasDerivAt (fun t ↦ (c t - c s₂) 0) (deriv c τ 0) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ
        (hdτ.sub_const (c s₂))
    have hd1 : HasDerivAt (fun t ↦ (c t - c s₂) 1) (deriv c τ 1) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ
        (hdτ.sub_const (c s₂))
    have hdetτ : e₁ 0 * deriv c τ 1 - e₁ 1 * deriv c τ 0 =
        Affine.planarDetForm ![e₁, deriv c τ] := by
      simp [Affine.planarDetForm_apply]
    rw [← hdetτ]
    exact ((hd1.const_mul (e₁ 0)).sub (hd0.const_mul (e₁ 1))).congr_of_eventuallyEq
      (Eventually.of_forall hv_formula)
  have hv_deriv2 : HasDerivAt (fun τ ↦ Affine.planarDetForm ![e₁, deriv c τ]) 1 s₂ := by
    have h2 := h2c_at_ab s₂ hs₂_oo
    have hd0 : HasDerivAt (fun τ ↦ deriv c τ 0) (e₂ 0) s₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s₂ h2
    have hd1 : HasDerivAt (fun τ ↦ deriv c τ 1) (e₂ 1) s₂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s₂ h2
    have hdet1 : e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0 = 1 := by
      simpa [e₁, e₂, Affine.planarDetForm_apply] using hW
    rw [← hdet1]
    exact ((hd1.const_mul (e₁ 0)).sub (hd0.const_mul (e₁ 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [Affine.planarDetForm_apply])
  have hv_s2_deriv : HasDerivAt v 0 s₂ := by
    have h := hv_deriv s₂ hs₂_oo
    have h0 : Affine.planarDetForm ![e₁, deriv c s₂] = 0 := by
      rw [hd_eq_ab s₂ hs₂_oo]
      simp [Affine.planarDetForm_apply]; ring
    rwa [h0] at h
  have hv_pos_near : ∀ᶠ τ in 𝓝[≠] s₂, 0 < v τ := by
    have hdv_lim := hv_deriv2.tendsto_slope_zero
    have h0_val : Affine.planarDetForm ![e₁, deriv c s₂] = 0 := by
      rw [hd_eq_ab s₂ hs₂_oo]
      simp [Affine.planarDetForm_apply]; ring
    rw [h0_val] at hdv_lim
    have hdv_pos := (tendsto_order.1 hdv_lim).1 0 zero_lt_one
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hdv_pos
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hdv_pos
    rw [Metric.nhdsWithin_basis_ball.eventually_iff]
    refine ⟨min r₁ (min (s₂ - a) (b - s₂)),
      lt_min hr₁_pos (lt_min (sub_pos.2 hs₂_oo.1) (sub_pos.2 hs₂_oo.2)), ?_⟩
    intro τ ⟨hτ_ball, hτ_ne⟩
    have hτ_dist : |τ - s₂| < min r₁ (min (s₂ - a) (b - s₂)) := by
      simpa [Real.dist_eq] using hτ_ball
    have hτ_ab : τ ∈ Ioo a b :=
      ⟨by
        linarith [(abs_lt.1 hτ_dist).1, min_le_right r₁ (min (s₂ - a) (b - s₂)),
          min_le_left (s₂ - a) (b - s₂)],
       by
        linarith [(abs_lt.1 hτ_dist).2, min_le_right r₁ (min (s₂ - a) (b - s₂)),
          min_le_right (s₂ - a) (b - s₂)]⟩
    rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
    · have hsub : Icc τ s₂ ⊆ Ioo a b := fun w hw ↦
        ⟨lt_of_lt_of_le hτ_ab.1 hw.1, lt_of_le_of_lt hw.2 hs₂_oo.2⟩
      have hdiff_v : DifferentiableOn ℝ v (Icc τ s₂) := fun w hw ↦
        (hv_deriv w (hsub hw)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ_oo, hξ_slope⟩ := exists_deriv_eq_slope v hlt
        hdiff_v.continuousOn (hdiff_v.mono Ioo_subset_Icc_self)
      have hξ_ab : ξ ∈ Ioo a b := hsub (Ioo_subset_Icc_self hξ_oo)
      have hξ_sl := hr₁ ⟨Metric.mem_ball.2 (by
        rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.2 hξ_oo.2)]
        linarith [(abs_lt.1 hτ_dist).1, min_le_left r₁ (min (s₂ - a) (b - s₂)), hξ_oo.1]),
        sub_ne_zero.2 hξ_oo.2.ne⟩
      rw [add_sub_cancel, sub_zero, smul_eq_mul] at hξ_sl
      have hdξ_neg : deriv v ξ < 0 := by
        rw [(hv_deriv ξ hξ_ab).deriv]
        exact neg_of_mul_pos_right hξ_sl (inv_neg''.2 (sub_neg.2 hξ_oo.2)).le
      rw [hξ_slope, hv_s2, zero_sub] at hdξ_neg
      have hneg := (div_lt_iff₀ (sub_pos.2 hlt)).1 hdξ_neg
      linarith
    · have hsub : Icc s₂ τ ⊆ Ioo a b := fun w hw ↦
        ⟨lt_of_lt_of_le hs₂_oo.1 hw.1, lt_of_le_of_lt hw.2 hτ_ab.2⟩
      have hdiff_v : DifferentiableOn ℝ v (Icc s₂ τ) := fun w hw ↦
        (hv_deriv w (hsub hw)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ_oo, hξ_slope⟩ := exists_deriv_eq_slope v hgt
        hdiff_v.continuousOn (hdiff_v.mono Ioo_subset_Icc_self)
      have hξ_ab : ξ ∈ Ioo a b := hsub (Ioo_subset_Icc_self hξ_oo)
      have hξ_sl := hr₁ ⟨Metric.mem_ball.2 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hξ_oo.1)]
        linarith [(abs_lt.1 hτ_dist).2, min_le_left r₁ (min (s₂ - a) (b - s₂)), hξ_oo.2]),
        sub_ne_zero.2 hξ_oo.1.ne'⟩
      rw [add_sub_cancel, sub_zero, smul_eq_mul] at hξ_sl
      have hdξ_pos : 0 < deriv v ξ := by
        rw [(hv_deriv ξ hξ_ab).deriv]
        exact (pos_iff_pos_of_mul_pos hξ_sl).1 (inv_pos.2 (sub_pos.2 hξ_oo.1))
      rw [hξ_slope, hv_s2, sub_zero] at hdξ_pos
      exact (div_pos_iff_of_pos_right (sub_pos.2 hgt)).1 hdξ_pos
  have hu_small : ∀ᶠ τ in 𝓝 s₂, |u τ| < |u_q| / 2 := by
    have hcont : ContinuousAt (fun τ ↦ |u τ|) s₂ := hu_deriv.continuousAt.abs
    have hval : |u s₂| < |u_q| / 2 := by rw [hu_s2, abs_zero]; exact half_pos (abs_pos.2 hu_q_ne)
    exact (tendsto_order.1 hcont).2 (|u_q| / 2) hval
  have hv_small : ∀ᶠ τ in 𝓝 s₂, v τ < (ε / 2) / 2 := by
    have hval : v s₂ < (ε / 2) / 2 := by rw [hv_s2]; exact half_pos (half_pos hε_pos)
    exact (tendsto_order.1 hv_s2_deriv.continuousAt).2 ((ε / 2) / 2) hval
  have hIoo_nhds : ∀ᶠ τ in 𝓝 s₂, τ ∈ Ioo a b := Ioo_mem_nhds hs₂_oo.1 hs₂_oo.2
  have hu_slope := (tendsto_order.1 hu_deriv.tendsto_slope_zero).1 (1 / 2) (by norm_num)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hu_slope
  obtain ⟨r_u, hr_u_pos, hr_u⟩ := hu_slope
  have hcomb_ev :=
    ((hu_small.and (hv_small.and hIoo_nhds)).filter_mono nhdsWithin_le_nhds).and hv_pos_near
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hcomb_ev
  obtain ⟨r_uv, hr_uv_pos, hr_uv⟩ := hcomb_ev
  let r₂ := min r_uv r_u
  have hr₂_pos : 0 < r₂ := lt_min hr_uv_pos hr_u_pos
  have hr₂_pos' : 0 < min r_uv r_u := hr₂_pos
  rcases lt_or_gt_of_ne hu_q_ne with huq_neg | huq_pos
  · let τ := s₂ - r₂ / 2
    have hτ_ball : τ ∈ Metric.ball s₂ r_uv ∩ {s₂}ᶜ := ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq]; dsimp [τ]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr₂_pos)]
      dsimp [r₂]; linarith [min_le_left r_uv r_u, hr₂_pos']),
      by dsimp [τ]; intro h; rw [Set.mem_singleton_iff] at h; linarith [hr₂_pos]⟩
    obtain ⟨⟨hu_lt, hv_lt, hτ_oo⟩, hv_gt⟩ := hr_uv hτ_ball
    have hsl_gt := hr_u ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr₂_pos)]
      dsimp [r₂]; linarith [min_le_right r_uv r_u, hr₂_pos']), neg_ne_zero.2 (half_pos hr₂_pos).ne'⟩
    have hτ_eq : s₂ + -(r₂ / 2) = τ := by dsimp [τ]; ring
    rw [hτ_eq, hu_s2, sub_zero, smul_eq_mul] at hsl_gt
    have hmul_pos : 0 < (-(r₂ / 2))⁻¹ * u τ := lt_trans (by norm_num) hsl_gt
    have hinv_neg : (-(r₂ / 2))⁻¹ < 0 := inv_neg''.2 (neg_neg_of_pos (half_pos hr₂_pos))
    have hu_neg : u τ < 0 := neg_of_mul_pos_right hmul_pos hinv_neg.le
    have hβq_pos : 0 < u τ / u_q := div_pos_of_neg_of_neg hu_neg huq_neg
    have hβq_lt : u τ / u_q < 1 / 2 := by
      rw [div_lt_iff_of_neg huq_neg]
      have habs_u : |u τ| = -u τ := abs_of_neg hu_neg
      have habs_uq : |u_q| = -u_q := abs_of_neg huq_neg
      linarith
    have hβ0_pos : 0 < v τ / (ε / 2) := div_pos hv_gt (half_pos hε_pos)
    have hβ0_lt : v τ / (ε / 2) < 1 / 2 := (div_lt_iff₀ (half_pos hε_pos)).2 (by linarith)
    have hcτ_inD := hmem_tri hβq_pos hβ0_pos (by linarith)
    have hcτ_eq : c τ = c s₂ + (u τ / u_q * u_q) • e₁ + (v τ / (ε / 2) * (ε / 2)) • e₂ := by
      rw [div_mul_cancel₀ _ hu_q_ne, div_mul_cancel₀ _ (half_pos hε_pos).ne']
      have hcr := Affine.cramer_frame_expansion (by simp) hW (c τ - c s₂)
      have : c τ = (c τ - c s₂) + c s₂ := (sub_add_cancel (c τ) (c s₂)).symm
      rw [this, hcr]; module
    rw [← hcτ_eq] at hcτ_inD
    exact (hfront (mem_image_of_mem c (Ioo_subset_Icc_self hτ_oo))).2
      (by rwa [hD_open.interior_eq])
  · let τ := s₂ + r₂ / 2
    have hτ_ball : τ ∈ Metric.ball s₂ r_uv ∩ {s₂}ᶜ := ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq]; dsimp [τ]; rw [add_sub_cancel_left, abs_of_pos (half_pos hr₂_pos)]
      dsimp [r₂]; linarith [min_le_left r_uv r_u, hr₂_pos']),
      by dsimp [τ]; intro h; rw [Set.mem_singleton_iff] at h; linarith [hr₂_pos]⟩
    obtain ⟨⟨hu_lt, hv_lt, hτ_oo⟩, hv_gt⟩ := hr_uv hτ_ball
    have hsl_gt := hr_u ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr₂_pos)]
      dsimp [r₂]; linarith [min_le_right r_uv r_u, hr₂_pos']), (half_pos hr₂_pos).ne'⟩
    have hτ_eq : s₂ + r₂ / 2 = τ := rfl
    rw [hτ_eq, hu_s2, sub_zero, smul_eq_mul] at hsl_gt
    have hmul_pos : 0 < (r₂ / 2)⁻¹ * u τ := lt_trans (by norm_num) hsl_gt
    have hu_pos : 0 < u τ := (pos_iff_pos_of_mul_pos hmul_pos).1 (inv_pos.2 (half_pos hr₂_pos))
    have hβq_pos : 0 < u τ / u_q := div_pos hu_pos huq_pos
    have hβq_lt : u τ / u_q < 1 / 2 := by
      rw [div_lt_iff₀ huq_pos]
      rw [abs_of_pos hu_pos, abs_of_pos huq_pos] at hu_lt
      linarith
    have hβ0_pos : 0 < v τ / (ε / 2) := div_pos hv_gt (half_pos hε_pos)
    have hβ0_lt : v τ / (ε / 2) < 1 / 2 := (div_lt_iff₀ (half_pos hε_pos)).2 (by linarith)
    have hcτ_inD := hmem_tri hβq_pos hβ0_pos (by linarith)
    have hcτ_eq : c τ = c s₂ + (u τ / u_q * u_q) • e₁ + (v τ / (ε / 2) * (ε / 2)) • e₂ := by
      rw [div_mul_cancel₀ _ hu_q_ne, div_mul_cancel₀ _ (half_pos hε_pos).ne']
      have hcr := Affine.cramer_frame_expansion (by simp) hW (c τ - c s₂)
      have : c τ = (c τ - c s₂) + c s₂ := (sub_add_cancel (c τ) (c s₂)).symm
      rw [this, hcr]; module
    rw [← hcτ_eq] at hcτ_inD
    exact (hfront (mem_image_of_mem c (Ioo_subset_Icc_self hτ_oo))).2
      (by rwa [hD_open.interior_eq])

private lemma no_chord_through_interior_point_of_convexBoundary
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hinj : InjOn c (Icc a b))
    {s₂ pMid q : ℝ} (hs₂_oo : s₂ ∈ Ioo a b) (hpMid : pMid ∈ Icc a b) (hq : q ∈ Icc a b)
    (hq_ne : q ≠ s₂) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hcomb : c pMid = α • c s₂ + (1 - α) • c q) : False := by
  have hD_orig := hD
  obtain ⟨hD_conv, hD_open, hfront, _⟩ := hD
  have hs₂ : s₂ ∈ Icc a b := Ioo_subset_Icc_self hs₂_oo
  have hpMid_notD : c pMid ∉ D := fun hmem ↦
    (hfront (mem_image_of_mem c hpMid)).2 (by rwa [hD_open.interior_eq])
  obtain ⟨fM, hfM_D⟩ := geometric_hahn_banach_point_open hD_conv hD_open hpMid_notD
  have hfM_cl : ∀ y ∈ closure D, fM (c pMid) ≤ fM y :=
    closure_minimal (fun y hy ↦ (hfM_D y hy).le) (isClosed_le continuous_const fM.continuous)
  have hfM1 : fM (c pMid) ≤ fM (c s₂) :=
    hfM_cl (c s₂) (frontier_subset_closure (hfront (mem_image_of_mem c hs₂)))
  have hfM2 : fM (c pMid) ≤ fM (c q) :=
    hfM_cl (c q) (frontier_subset_closure (hfront (mem_image_of_mem c hq)))
  have hfM_comb := congrArg fM hcomb
  simp only [map_add, map_smul, smul_eq_mul] at hfM_comb
  have hfM_s2 : fM (c s₂) = fM (c pMid) := by nlinarith
  have hfM_q : fM (c q) = fM (c pMid) := by nlinarith
  exact not_supporting_hyperplane_at_two_points hab hD_orig hunit hinj hs₂_oo hq hq_ne fM
    (fun y hy ↦ hfM_s2.symm ▸ hfM_D y hy) (hfM_q.trans hfM_s2.symm)

theorem triangleArea_ne_zero_of_convexBoundary {D : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hinj : InjOn c (Icc a b))
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (hs₃ : s₃ ∈ Icc a b)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) :
    triangleArea (c s₁) (c s₂) (c s₃) ≠ 0 := by
  have hD_orig : IsPositivelyOrientedConvexBoundaryArc D c a b := hD
  obtain ⟨hD_conv, hD_open, hfront, hinward⟩ := hD
  intro h0
  have hdet0 : Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₁] = 0 := by
    rw [triangleArea_def, div_eq_zero_iff, abs_eq_zero] at h0
    exact h0.resolve_right (by norm_num)
  have hdet0' : Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] = 0 := by
    have heq : Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] =
        Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₁] := by
      simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
      ring
    rw [heq, hdet0]
  have hs₂_oo : s₂ ∈ Ioo a b := ⟨hs₁.1.trans_lt hs₁₂, hs₂₃.trans_le hs₃.2⟩
  have hs₂_notD : c s₂ ∉ D := fun hmem ↦
    (hfront (mem_image_of_mem c hs₂)).2 (by rwa [hD_open.interior_eq])
  obtain ⟨f, hf_D⟩ := geometric_hahn_banach_point_open hD_conv hD_open hs₂_notD
  have hf_cl : ∀ y ∈ closure D, f (c s₂) ≤ f y :=
    closure_minimal (fun y hy ↦ (hf_D y hy).le) (isClosed_le continuous_const f.continuous)
  have hmin : IsLocalMin (fun τ ↦ f (c τ)) s₂ := by
    filter_upwards [Icc_mem_nhds hs₂_oo.1 hs₂_oo.2] with τ hτ
    exact hf_cl (c τ) (frontier_subset_closure (hfront (mem_image_of_mem c hτ)))
  have hd_2 : HasDerivAt c (derivWithin c (Icc a b) s₂) s₂ :=
    (((hunit.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero s₂
      hs₂).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs₂_oo.1 hs₂_oo.2)
  have hf'0 : f (derivWithin c (Icc a b) s₂) = 0 :=
    hmin.hasDerivAt_eq_zero (f.hasFDerivAt.comp_hasDerivAt s₂ hd_2)
  obtain ⟨ε, hε_pos, hε⟩ := hinward s₂ hs₂
  have hfinw : f (c s₂) < f (c s₂ + (ε / 2) • iteratedDerivWithin 2 c (Icc a b) s₂) :=
    hf_D _ (hε (ε / 2) ⟨half_pos hε_pos, half_lt_self hε_pos⟩)
  rw [map_add, map_smul, smul_eq_mul] at hfinw
  have hfc'' : 0 < f (iteratedDerivWithin 2 c (Icc a b) s₂) :=
    (pos_iff_pos_of_mul_pos (by linarith)).1 (half_pos hε_pos)
  have hW : Affine.planarDetForm ![derivWithin c (Icc a b) s₂,
      iteratedDerivWithin 2 c (Icc a b) s₂] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₂
  have hcram1 := Affine.cramer_frame_expansion (by simp) hW (c s₂ - c s₁)
  have hcram3 := Affine.cramer_frame_expansion (by simp) hW (c s₃ - c s₂)
  have hdet_ne : Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂] ≠ 0 := by
    intro hdz
    have hf1 := congrArg f hcram1
    have hswap : Affine.planarDetForm ![derivWithin c (Icc a b) s₂, c s₂ - c s₁] =
        -Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂] := by
      simp [Affine.planarDetForm_apply]; ring
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf'0, mul_zero,
      zero_add, hswap, hdz, neg_zero, zero_mul] at hf1
    exact not_supporting_hyperplane_at_two_points hab hD_orig hunit hinj hs₂_oo hs₁ hs₁₂.ne f
      hf_D (sub_eq_zero.1 hf1).symm
  have hcol : ∃ t : ℝ, c s₃ - c s₂ = t • (c s₂ - c s₁) := by
    have hdet_frame : Affine.planarDetForm ![c s₂ - c s₁, c s₃ - c s₂] =
        Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂] *
          Affine.planarDetForm ![c s₃ - c s₂, iteratedDerivWithin 2 c (Icc a b) s₂] -
        Affine.planarDetForm ![c s₂ - c s₁, iteratedDerivWithin 2 c (Icc a b) s₂] *
          Affine.planarDetForm ![c s₃ - c s₂, derivWithin c (Icc a b) s₂] := by
      have hW_exp :
          (derivWithin c (Icc a b) s₂).ofLp 0 * (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 1 -
          (derivWithin c (Icc a b) s₂).ofLp 1 *
            (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 0 = 1 := by
        simpa [Affine.planarDetForm_apply] using hW
      conv_lhs => rw [hcram1, hcram3]
      simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (((c s₂ - c s₁).ofLp 0 * (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 1 -
            (c s₂ - c s₁).ofLp 1 * (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 0) *
          ((derivWithin c (Icc a b) s₂).ofLp 0 * (c s₃ - c s₂).ofLp 1 -
            (derivWithin c (Icc a b) s₂).ofLp 1 * (c s₃ - c s₂).ofLp 0) -
        ((derivWithin c (Icc a b) s₂).ofLp 0 * (c s₂ - c s₁).ofLp 1 -
            (derivWithin c (Icc a b) s₂).ofLp 1 * (c s₂ - c s₁).ofLp 0) *
          ((c s₃ - c s₂).ofLp 0 * (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 1 -
            (c s₃ - c s₂).ofLp 1 * (iteratedDerivWithin 2 c (Icc a b) s₂).ofLp 0)) * hW_exp
    rw [hdet0'] at hdet_frame
    by_cases h30 : Affine.planarDetForm ![c s₃ - c s₂, derivWithin c (Icc a b) s₂] = 0
    · have h30_flip : Affine.planarDetForm ![derivWithin c (Icc a b) s₂, c s₃ - c s₂] = 0 := by
        simp [Affine.planarDetForm_apply] at h30 ⊢; linarith
      have h30_c'' :
          Affine.planarDetForm ![c s₃ - c s₂, iteratedDerivWithin 2 c (Icc a b) s₂] = 0 := by
        rw [h30, mul_zero, sub_zero, zero_eq_mul] at hdet_frame
        exact hdet_frame.resolve_left hdet_ne
      refine ⟨0, ?_⟩
      rw [hcram3, h30_c'', h30_flip, zero_smul, zero_smul, add_zero, zero_smul]
    · have hratio : Affine.planarDetForm ![c s₃ - c s₂, iteratedDerivWithin 2 c (Icc a b) s₂] =
          (Affine.planarDetForm ![c s₃ - c s₂, derivWithin c (Icc a b) s₂] /
            Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂]) *
            Affine.planarDetForm ![c s₂ - c s₁, iteratedDerivWithin 2 c (Icc a b) s₂] := by
        field_simp [hdet_ne]; linarith
      refine ⟨Affine.planarDetForm ![c s₃ - c s₂, derivWithin c (Icc a b) s₂] /
        Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂], ?_⟩
      nth_rw 1 [hcram3]
      nth_rw 2 [hcram1]
      rw [hratio, smul_add, smul_smul, smul_smul]
      exact congrArg₂ (· + ·)
        (congrArg (· • derivWithin c (Icc a b) s₂) (by field_simp [hdet_ne]))
        (congrArg (· • iteratedDerivWithin 2 c (Icc a b) s₂) (by
          have hflip1 : Affine.planarDetForm ![derivWithin c (Icc a b) s₂, c s₂ - c s₁] =
              -Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂] := by
            simp only [Affine.planarDetForm_apply]; ring
          have hflip3 : Affine.planarDetForm ![derivWithin c (Icc a b) s₂, c s₃ - c s₂] =
              -Affine.planarDetForm ![c s₃ - c s₂, derivWithin c (Icc a b) s₂] := by
            simp only [Affine.planarDetForm_apply]; ring
          rw [hflip1, hflip3, mul_neg, div_mul_cancel₀ _ hdet_ne]))
  obtain ⟨t, ht⟩ := hcol
  have ht_ne : t ≠ 0 := by
    rintro rfl; rw [zero_smul, sub_eq_zero] at ht; exact hs₂₃.ne' (hinj hs₃ hs₂ ht)
  have ht_ne_neg1 : t ≠ -1 := by
    intro h1
    have h31 : c s₃ = c s₁ := by
      have : c s₃ - c s₁ = (c s₃ - c s₂) + (c s₂ - c s₁) := by abel
      rw [ht, h1] at this
      have : c s₃ - c s₁ = 0 := by rw [this]; module
      exact sub_eq_zero.1 this
    exact (hs₁₂.trans hs₂₃).ne' (hinj hs₃ hs₁ h31)
  have hf_rel := congrArg f ht
  simp only [map_sub, map_smul, smul_eq_mul] at hf_rel
  have hle1 : f (c s₂) ≤ f (c s₁) :=
    hf_cl (c s₁) (frontier_subset_closure (hfront (mem_image_of_mem c hs₁)))
  have hle3 : f (c s₂) ≤ f (c s₃) :=
    hf_cl (c s₃) (frontier_subset_closure (hfront (mem_image_of_mem c hs₃)))
  have hf1_ne : f (c s₂) ≠ f (c s₁) := by
    intro heq1
    have h1 := congrArg f hcram1
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf'0, mul_zero,
      zero_add, heq1, sub_self] at h1
    have hswap : Affine.planarDetForm ![derivWithin c (Icc a b) s₂, c s₂ - c s₁] =
        -Affine.planarDetForm ![c s₂ - c s₁, derivWithin c (Icc a b) s₂] := by
      simp [Affine.planarDetForm_apply]; ring
    have hzero := (mul_eq_zero.1 h1.symm).resolve_right hfc''.ne'
    exact hdet_ne (by linarith)
  have ht_neg : t < 0 := by
    by_contra hge0; push Not at hge0
    have ht_pos : 0 < t := lt_of_le_of_ne hge0 (Ne.symm ht_ne)
    have hlt1 : f (c s₂) < f (c s₁) := lt_of_le_of_ne hle1 hf1_ne
    nlinarith
  rcases lt_or_gt_of_ne ht_ne_neg1 with ht_lt_neg1 | ht_gt_neg1
  · refine no_chord_through_interior_point_of_convexBoundary hab hD_orig hunit hinj hs₂_oo
      hs₁ hs₃ hs₂₃.ne'
      (α := (1 + t) / t) (div_pos_of_neg_of_neg (by linarith) ht_neg)
      (by rw [div_lt_one_of_neg ht_neg]; linarith) ?_
    have hcoeff : 1 - (1 + t) / t = -(1 / t) := by field_simp [ht_ne]; ring
    rw [hcoeff]
    have h1 : t • c s₁ = (1 + t) • c s₂ - c s₃ := by
      have hsub : c s₃ - c s₂ = t • (c s₂ - c s₁) := ht
      calc t • c s₁ = t • c s₂ - (c s₃ - c s₂) := by rw [hsub]; module
        _ = (1 + t) • c s₂ - c s₃ := by module
    calc c s₁ = (1 / t) • (t • c s₁) := by rw [smul_smul, one_div_mul_cancel ht_ne, one_smul]
      _ = (1 / t) • ((1 + t) • c s₂ - c s₃) := by rw [h1]
      _ = ((1 + t) / t) • c s₂ + -(1 / t) • c s₃ := by
        rw [smul_sub, smul_smul, one_div_mul_eq_div, neg_smul, sub_eq_add_neg]
  · refine no_chord_through_interior_point_of_convexBoundary hab hD_orig hunit hinj hs₂_oo
      hs₃ hs₁ hs₁₂.ne
      (α := 1 + t) (by linarith) (by linarith) ?_
    have hcoeff : 1 - (1 + t) = -t := by ring
    rw [hcoeff]
    have h1 : c s₃ - c s₂ = t • c s₂ - t • c s₁ := by simpa only [smul_sub] using ht
    calc c s₃ = (c s₃ - c s₂) + c s₂ := by abel
      _ = (t • c s₂ - t • c s₁) + c s₂ := by rw [h1]
      _ = (1 + t) • c s₂ + (-t) • c s₁ := by rw [add_smul, one_smul, neg_smul]; abel

theorem strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b L k₀ k₁ : ℝ} (hab : a < b) (hL : 0 < L)
    (hlen : b - a ≤ 2 * L)
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (hk₁_len : k₁ ≤ (Real.pi / (2 * L)) ^ 2) :
    InjOn c (Icc a b) ∧
    ∀ {s₁ s₂ s₃ : ℝ}, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₃ ∈ Icc a b →
      s₁ < s₂ → s₂ < s₃ → triangleArea (c s₁) (c s₂) (c s₃) ≠ 0 := by
  let s₀ := (a + b) / 2
  let ℓ := (b - a) / 2
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; linarith
  have hℓ_le : ℓ ≤ L := by dsimp [ℓ]; linarith
  let cMid : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c (t + s₀)
  have hmaps : MapsTo (fun t ↦ t + s₀) (Icc (-ℓ) ℓ) (Icc a b) := fun t ht ↦
    ⟨by dsimp [s₀, ℓ] at ht ⊢; linarith [ht.1], by dsimp [s₀, ℓ] at ht ⊢; linarith [ht.2]⟩
  have hmaps_inv : MapsTo (fun s ↦ s + -s₀) (Icc a b) (Icc (-ℓ) ℓ) := fun s hs ↦
    ⟨by dsimp [s₀, ℓ]; linarith [hs.1], by dsimp [s₀, ℓ]; linarith [hs.2]⟩
  have hpre_eq : (· + s₀) ⁻¹' Icc a b = Icc (-ℓ) ℓ := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> dsimp [s₀, ℓ] at * <;> linarith [h.1, h.2]
  have hderiv_shift : ∀ m : ℕ, ∀ t ∈ Icc (-ℓ) ℓ,
      iteratedDerivWithin m cMid (Icc (-ℓ) ℓ) t = iteratedDerivWithin m c (Icc a b) (t + s₀) := by
    intro m t ht
    have ht_pre : t ∈ (· + s₀) ⁻¹' Icc a b := by rw [hpre_eq]; exact ht
    rw [← hpre_eq] at ht ⊢
    induction m generalizing t with
    | zero => simp [cMid]
    | succ m ih =>
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hfun : EqOn (iteratedDerivWithin m cMid ((· + s₀) ⁻¹' Icc a b))
          (fun u ↦ iteratedDerivWithin m c (Icc a b) (u + s₀)) ((· + s₀) ⁻¹' Icc a b) :=
        fun u hu ↦ ih u (hpre_eq ▸ hu) hu
      have hud_pre : UniqueDiffOn ℝ ((· + s₀) ⁻¹' Icc a b) := by
        rw [hpre_eq]; exact uniqueDiffOn_Icc (by linarith)
      rw [derivWithin_congr hfun (hfun ht_pre)]
      by_cases hdiff : DifferentiableWithinAt ℝ
          (iteratedDerivWithin m c (Icc a b)) (Icc a b) (t + s₀)
      · have h1 : HasDerivWithinAt (fun u : ℝ ↦ u + s₀) 1 ((· + s₀) ⁻¹' Icc a b) t :=
          ((hasDerivAt_id' t).add_const s₀).hasDerivWithinAt
        have hcomp := hdiff.hasDerivWithinAt.scomp t h1 (fun _ hu ↦ hu)
        rw [one_smul] at hcomp
        exact hcomp.derivWithin (hud_pre t ht_pre)
      · have hdiff' : ¬ DifferentiableWithinAt ℝ
            (fun u ↦ iteratedDerivWithin m c (Icc a b) (u + s₀))
            ((· + s₀) ⁻¹' Icc a b) t := by
          intro hd
          apply hdiff
          have h1 : HasDerivWithinAt (fun u : ℝ ↦ u - s₀) 1 (Icc a b) (t + s₀) :=
            ((hasDerivAt_id' (t + s₀)).sub_const s₀).hasDerivWithinAt
          have hmaps' : MapsTo (fun u : ℝ ↦ u - s₀) (Icc a b) ((· + s₀) ⁻¹' Icc a b) := by
            intro u hu; simpa [sub_add_cancel] using hu
          have hd_at : DifferentiableWithinAt ℝ
              (fun u ↦ iteratedDerivWithin m c (Icc a b) (u + s₀))
              ((· + s₀) ⁻¹' Icc a b) ((t + s₀) - s₀) := by
            simpa [add_sub_cancel_right] using hd
          exact (hd_at.hasDerivWithinAt.scomp (t + s₀) h1 hmaps').differentiableWithinAt.congr
            (fun u _ ↦ by dsimp; rw [sub_add_cancel]) (by dsimp; rw [sub_add_cancel])
        rw [derivWithin_zero_of_not_differentiableWithinAt hdiff',
          derivWithin_zero_of_not_differentiableWithinAt hdiff]
  have hcMid4 : ContDiffOn ℝ 4 cMid (Icc (-ℓ) ℓ) :=
    hc4.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have huMid : IsAffineUnitSpeedOn cMid (Icc (-ℓ) ℓ) := by
    rw [isAffineUnitSpeedOn_iff] at hunit ⊢
    refine ⟨hcMid4.of_le (by norm_num), fun t ht ↦ ?_⟩
    simp only [affineWronskianOn_apply, hderiv_shift 2 t ht]
    have h1 := hderiv_shift 1 t ht
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one] at h1
    rw [h1]
    simpa [affineWronskianOn_apply] using hunit.2 _ (hmaps ht)
  have hk₁_ℓ : k₁ ≤ (Real.pi / (2 * ℓ)) ^ 2 := hk₁_len.trans
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)) 2)
  have hcurv_shift : ∀ t ∈ Icc (-ℓ) ℓ, affineCurvatureOn cMid (Icc (-ℓ) ℓ) t =
      affineCurvatureOn c (Icc a b) (t + s₀) := fun t ht ↦ by
    simp only [affineCurvatureOn_apply, hderiv_shift 2 t ht, hderiv_shift 3 t ht]
  have hbds := adapted_coord_bounds (c := cMid) (L := ℓ) (k₀ := k₀) (k₁ := k₁) hℓ_pos hcMid4 huMid
    (fun t ht ↦ by rw [hcurv_shift t ht]; exact hk₀ _ (hmaps ht))
    (fun t ht ↦ by rw [hcurv_shift t ht]; exact hk₁ _ (hmaps ht))
    hk₁_ℓ
  let x : ℝ → ℝ := fun t ↦ affineAdaptedXi cMid (Icc (-ℓ) ℓ) 0 (cMid t)
  let y : ℝ → ℝ := fun t ↦ affineAdaptedEta cMid (Icc (-ℓ) ℓ) 0 (cMid t)
  have hneℓ : (Icc (-ℓ) ℓ).Nontrivial :=
    ⟨-ℓ, left_mem_Icc.2 (by linarith), ℓ, right_mem_Icc.2 (by linarith), by linarith⟩
  have h0_ℓ : (0 : ℝ) ∈ Icc (-ℓ) ℓ := ⟨neg_nonpos.mpr hℓ_pos.le, hℓ_pos.le⟩
  obtain ⟨hx_cd, hy_cd, _, _, _, _⟩ := adapted_xy_ivp ordConnected_Icc hneℓ
    (hcMid4.of_le (by norm_num)) huMid h0_ℓ
  have hx_strict : StrictMonoOn x (Icc (-ℓ) ℓ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-ℓ) ℓ) hx_cd.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd_eq : deriv x t = derivWithin x (Icc (-ℓ) ℓ) t :=
      ((hx_cd.differentiableOn (by decide) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2) |>.deriv
    rw [hd_eq]; exact hbds.1 t ht
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have ht₁ : s₁ - s₀ ∈ Icc (-ℓ) ℓ := hmaps_inv hs₁
    have ht₂ : s₂ - s₀ ∈ Icc (-ℓ) ℓ := hmaps_inv hs₂
    have hxeq : x (s₁ - s₀) = x (s₂ - s₀) := by
      dsimp [x, cMid]; rw [sub_add_cancel, sub_add_cancel, heq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hx_strict ht₁ ht₂ (by linarith)).ne hxeq
    · exact (hx_strict ht₂ ht₁ (by linarith)).ne' hxeq
  · intro s₁ s₂ s₃ hs₁ hs₂ hs₃ hs₁₂ hs₂₃ h0
    let t₁ := s₁ - s₀; let t₂ := s₂ - s₀; let t₃ := s₃ - s₀
    have ht₁ : t₁ ∈ Icc (-ℓ) ℓ := hmaps_inv hs₁
    have ht₂ : t₂ ∈ Icc (-ℓ) ℓ := hmaps_inv hs₂
    have ht₃ : t₃ ∈ Icc (-ℓ) ℓ := hmaps_inv hs₃
    have ht₁₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
    have ht₂₃ : t₂ < t₃ := by dsimp [t₂, t₃]; linarith
    let φ := affineAdaptedCoords cMid (Icc (-ℓ) ℓ) 0
    have hφ_sam : IsSpecialAffineMotion φ :=
      isSpecialAffineMotion_affineAdaptedCoords huMid h0_ℓ
    have hφ_c : ∀ t, (φ (cMid t)).ofLp = ![x t, y t] := fun t ↦ by
      ext i; fin_cases i <;> rfl
    have htri_eq : triangleArea (c s₁) (c s₂) (c s₃) =
        |(x t₂ - x t₁) * (y t₃ - y t₂) - (y t₂ - y t₁) * (x t₃ - x t₂)| / 2 := by
      have hc1 : c s₁ = cMid t₁ := by dsimp [cMid, t₁]; rw [sub_add_cancel]
      have hc2 : c s₂ = cMid t₂ := by dsimp [cMid, t₂]; rw [sub_add_cancel]
      have hc3 : c s₃ = cMid t₃ := by dsimp [cMid, t₃]; rw [sub_add_cancel]
      rw [hc1, hc2, hc3, ← triangleArea_specialAffineMotion hφ_sam]
      simp only [triangleArea_def, Affine.planarDetForm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.sub_apply, hφ_c]
      congr 2; ring
    have hudℓ := uniqueDiffOn_Icc (by linarith : -ℓ < ℓ)
    let Lφ := φ.linear.toContinuousLinearMap
    have hdx_oo : ∀ u ∈ Ioo (-ℓ) ℓ, deriv x u = derivWithin x (Icc (-ℓ) ℓ) u := fun u hu ↦
      ((hx_cd.differentiableOn (by decide) u
        (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu.1 hu.2) |>.deriv
    have hdy_oo : ∀ u ∈ Ioo (-ℓ) ℓ, deriv y u = derivWithin y (Icc (-ℓ) ℓ) u := fun u hu ↦
      ((hy_cd.differentiableOn (by decide) u
        (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu.1 hu.2) |>.deriv
    have hdc_oo : ∀ u ∈ Ioo (-ℓ) ℓ, deriv cMid u = derivWithin cMid (Icc (-ℓ) ℓ) u := fun u hu ↦
      (((hcMid4.of_le (by norm_num)).differentiableOn one_ne_zero u
        (Ioo_subset_Icc_self hu)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu.1 hu.2) |>.deriv
    have hx'_cd2 : ContDiffOn ℝ 2 (deriv x) (Ioo (-ℓ) ℓ) :=
      contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 2) (hx_cd.mono Ioo_subset_Icc_self)
    have hy'_cd2 : ContDiffOn ℝ 2 (deriv y) (Ioo (-ℓ) ℓ) :=
      contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 2) (hy_cd.mono Ioo_subset_Icc_self)
    have hc'_cd2 : ContDiffOn ℝ 2 (deriv cMid) (Ioo (-ℓ) ℓ) :=
      contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 2)
        ((hcMid4.of_le (by norm_num)).mono Ioo_subset_Icc_self)
    have h2x_oo : ∀ u ∈ Ioo (-ℓ) ℓ, deriv (deriv x) u = iteratedDerivWithin 2 x (Icc (-ℓ) ℓ) u := by
      intro u hu
      have hu_cc : u ∈ Icc (-ℓ) ℓ := Ioo_subset_Icc_self hu
      have hdd := ((hx'_cd2.differentiableOn (by decide) u hu).differentiableAt
        (isOpen_Ioo.mem_nhds hu)).hasDerivAt
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        ← hdd.hasDerivWithinAt.derivWithin (hudℓ u hu_cc)]
      exact Filter.EventuallyEq.derivWithin_eq
        (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with v hv
          exact hdx_oo v hv)
        (hdx_oo u hu)
    have h2y_oo : ∀ u ∈ Ioo (-ℓ) ℓ, deriv (deriv y) u = iteratedDerivWithin 2 y (Icc (-ℓ) ℓ) u := by
      intro u hu
      have hu_cc : u ∈ Icc (-ℓ) ℓ := Ioo_subset_Icc_self hu
      have hdd := ((hy'_cd2.differentiableOn (by decide) u hu).differentiableAt
        (isOpen_Ioo.mem_nhds hu)).hasDerivAt
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        ← hdd.hasDerivWithinAt.derivWithin (hudℓ u hu_cc)]
      exact Filter.EventuallyEq.derivWithin_eq
        (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with v hv
          exact hdy_oo v hv)
        (hdy_oo u hu)
    have h2c_oo : ∀ u ∈ Ioo (-ℓ) ℓ,
        deriv (deriv cMid) u = iteratedDerivWithin 2 cMid (Icc (-ℓ) ℓ) u := by
      intro u hu
      have hu_cc : u ∈ Icc (-ℓ) ℓ := Ioo_subset_Icc_self hu
      have hdd := ((hc'_cd2.differentiableOn (by decide) u hu).differentiableAt
        (isOpen_Ioo.mem_nhds hu)).hasDerivAt
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        ← hdd.hasDerivWithinAt.derivWithin (hudℓ u hu_cc)]
      exact Filter.EventuallyEq.derivWithin_eq
        (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hu)] with v hv
          exact hdc_oo v hv)
        (hdc_oo u hu)
    have hW_xy : ∀ t ∈ Ioo (-ℓ) ℓ, deriv x t * deriv (deriv y) t -
        deriv y t * deriv (deriv x) t = 1 := by
      intro t ht
      have ht_cc : t ∈ Icc (-ℓ) ℓ := Ioo_subset_Icc_self ht
      have hW_c := huMid.affineWronskianOn_eq_one ht_cc
      rw [affineWronskianOn_apply, ← hdc_oo t ht, ← h2c_oo t ht] at hW_c
      have hc1_at : HasDerivAt cMid (deriv cMid t) t :=
        (((hcMid4.of_le (by norm_num)).differentiableOn one_ne_zero t ht_cc).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
      have hc2_at : HasDerivAt (deriv cMid) (deriv (deriv cMid) t) t :=
        ((hc'_cd2.differentiableOn (by decide) t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      have heq_fn : ∀ u, φ (cMid u) = φ (cMid 0) + Lφ (cMid u - cMid 0) := fun u ↦ by
        have hv : cMid u = (cMid u - cMid 0) +ᵥ cMid 0 := (sub_add_cancel (cMid u) (cMid 0)).symm
        have hm := AffineMap.map_vadd
          (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
          (cMid 0) (cMid u - cMid 0)
        rw [← hv, vadd_eq_add, add_comm] at hm
        exact hm
      have hxy_at : ∀ u ∈ Ioo (-ℓ) ℓ,
          HasDerivAt x ((Lφ (deriv cMid u)).ofLp 0) u ∧
          HasDerivAt y ((Lφ (deriv cMid u)).ofLp 1) u := by
        intro u hu
        have hu_cc := Ioo_subset_Icc_self hu
        have hcu : HasDerivAt cMid (deriv cMid u) u :=
          (((hcMid4.of_le (by norm_num)).differentiableOn one_ne_zero u
            hu_cc).differentiableAt (Icc_mem_nhds hu.1 hu.2)).hasDerivAt
        have hcomp : HasDerivAt (fun v ↦ φ (cMid v)) (Lφ (deriv cMid u)) u := by
          have h1 := ((Lφ.hasFDerivAt.comp_hasDerivAt u (hcu.sub_const (cMid 0))).const_add
            (φ (cMid 0)))
          exact h1.congr_of_eventuallyEq (Eventually.of_forall heq_fn)
        exact ⟨((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt u hcomp),
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u hcomp)⟩
      have hdx_lin : deriv x t = (Lφ (deriv cMid t)).ofLp 0 := (hxy_at t ht).1.deriv
      have hdy_lin : deriv y t = (Lφ (deriv cMid t)).ofLp 1 := (hxy_at t ht).2.deriv
      have h2x_lin : deriv (deriv x) t = (Lφ (deriv (deriv cMid) t)).ofLp 0 := by
        have h1 : HasDerivAt (fun u ↦ (Lφ (deriv cMid u)).ofLp 0)
            ((Lφ (deriv (deriv cMid) t)).ofLp 0) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt
            t (Lφ.hasFDerivAt.comp_hasDerivAt t hc2_at)
        exact (h1.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; exact (hxy_at u hu).1.deriv)).deriv
      have h2y_lin : deriv (deriv y) t = (Lφ (deriv (deriv cMid) t)).ofLp 1 := by
        have h1 : HasDerivAt (fun u ↦ (Lφ (deriv cMid u)).ofLp 1)
            ((Lφ (deriv (deriv cMid) t)).ofLp 1) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt
            t (Lφ.hasFDerivAt.comp_hasDerivAt t hc2_at)
        exact (h1.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu; exact (hxy_at u hu).2.deriv)).deriv
      change deriv x t = (φ.linear (deriv cMid t)).ofLp 0 at hdx_lin
      change deriv y t = (φ.linear (deriv cMid t)).ofLp 1 at hdy_lin
      change deriv (deriv x) t = (φ.linear (deriv (deriv cMid) t)).ofLp 0 at h2x_lin
      change deriv (deriv y) t = (φ.linear (deriv (deriv cMid) t)).ofLp 1 at h2y_lin
      rw [hdx_lin, hdy_lin, h2x_lin, h2y_lin]
      have hdet_pres := hφ_sam.planarDetForm_linear (deriv cMid t) (deriv (deriv cMid) t)
      simp only [Affine.planarDetForm_apply] at hdet_pres hW_c
      linarith
    have hsl_strict : StrictMonoOn (fun t ↦ deriv y t / deriv x t) (Ioo (-ℓ) ℓ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-ℓ) ℓ) ?_ fun t ht ↦ ?_
      · exact (hy'_cd2.continuousOn.div hx'_cd2.continuousOn fun u hu ↦ by
          rw [hdx_oo u hu]; exact (hbds.1 u hu).ne')
      · rw [interior_Ioo] at ht
        have hdx_pos : 0 < deriv x t := by rw [hdx_oo t ht]; exact hbds.1 t ht
        have h2x : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
          ((hx'_cd2.differentiableOn (by decide) t ht).differentiableAt
            (isOpen_Ioo.mem_nhds ht)).hasDerivAt
        have h2y : HasDerivAt (deriv y) (deriv (deriv y) t) t :=
          ((hy'_cd2.differentiableOn (by decide) t ht).differentiableAt
            (isOpen_Ioo.mem_nhds ht)).hasDerivAt
        have hdiv := HasDerivAt.div h2y h2x hdx_pos.ne'
        change 0 < deriv (deriv y / deriv x) t
        rw [hdiv.deriv]
        exact div_pos (by linarith [hW_xy t ht]) (sq_pos_of_pos hdx_pos)
    have hdiff_x12 : DifferentiableOn ℝ x (Icc t₁ t₂) :=
      (hx_cd.differentiableOn (by decide)).mono (Icc_subset_Icc ht₁.1 ht₂.2)
    have hdiff_y12 : DifferentiableOn ℝ y (Icc t₁ t₂) :=
      (hy_cd.differentiableOn (by decide)).mono (Icc_subset_Icc ht₁.1 ht₂.2)
    obtain ⟨ξ₁, hξ₁_oo, hξ₁_eq⟩ := exists_ratio_deriv_eq_ratio_slope y ht₁₂
      hdiff_y12.continuousOn (hdiff_y12.mono Ioo_subset_Icc_self)
      x hdiff_x12.continuousOn (hdiff_x12.mono Ioo_subset_Icc_self)
    have hdiff_x23 : DifferentiableOn ℝ x (Icc t₂ t₃) :=
      (hx_cd.differentiableOn (by decide)).mono (Icc_subset_Icc ht₂.1 ht₃.2)
    have hdiff_y23 : DifferentiableOn ℝ y (Icc t₂ t₃) :=
      (hy_cd.differentiableOn (by decide)).mono (Icc_subset_Icc ht₂.1 ht₃.2)
    obtain ⟨ξ₂, hξ₂_oo, hξ₂_eq⟩ := exists_ratio_deriv_eq_ratio_slope y ht₂₃
      hdiff_y23.continuousOn (hdiff_y23.mono Ioo_subset_Icc_self)
      x hdiff_x23.continuousOn (hdiff_x23.mono Ioo_subset_Icc_self)
    have hξ₁_in : ξ₁ ∈ Ioo (-ℓ) ℓ :=
      ⟨ht₁.1.trans_lt hξ₁_oo.1, (hξ₁_oo.2.trans ht₂₃).trans_le ht₃.2⟩
    have hξ₂_in : ξ₂ ∈ Ioo (-ℓ) ℓ :=
      ⟨(ht₁.1.trans ht₁₂.le).trans_lt hξ₂_oo.1, hξ₂_oo.2.trans_le ht₃.2⟩
    have hdx1_pos : 0 < deriv x ξ₁ := by rw [hdx_oo ξ₁ hξ₁_in]; exact hbds.1 ξ₁ hξ₁_in
    have hdx2_pos : 0 < deriv x ξ₂ := by rw [hdx_oo ξ₂ hξ₂_in]; exact hbds.1 ξ₂ hξ₂_in
    have hsl_lt : deriv y ξ₁ / deriv x ξ₁ < deriv y ξ₂ / deriv x ξ₂ :=
      hsl_strict hξ₁_in hξ₂_in (hξ₁_oo.2.trans hξ₂_oo.1)
    have hcross_pos : 0 < deriv x ξ₁ * deriv y ξ₂ - deriv y ξ₁ * deriv x ξ₂ := by
      have h1 := (div_lt_div_iff₀ hdx1_pos hdx2_pos).1 hsl_lt
      linarith
    have hx12_pos : 0 < x t₂ - x t₁ := sub_pos.2 (hx_strict ht₁ ht₂ ht₁₂)
    have hx23_pos : 0 < x t₃ - x t₂ := sub_pos.2 (hx_strict ht₂ ht₃ ht₂₃)
    have harea_pos : 0 < (x t₂ - x t₁) * (y t₃ - y t₂) - (y t₂ - y t₁) * (x t₃ - x t₂) := by
      have h1 : (y t₂ - y t₁) * deriv x ξ₁ = (x t₂ - x t₁) * deriv y ξ₁ := hξ₁_eq.symm
      have h2 : (y t₃ - y t₂) * deriv x ξ₂ = (x t₃ - x t₂) * deriv y ξ₂ := hξ₂_eq.symm
      have hprod : (deriv x ξ₁ * deriv y ξ₂ - deriv y ξ₁ * deriv x ξ₂) *
          ((x t₂ - x t₁) * (x t₃ - x t₂)) =
          deriv x ξ₁ * deriv x ξ₂ *
            ((x t₂ - x t₁) * (y t₃ - y t₂) - (y t₂ - y t₁) * (x t₃ - x t₂)) := by
        calc _ = (x t₂ - x t₁) * deriv x ξ₁ * ((x t₃ - x t₂) * deriv y ξ₂) -
              (x t₃ - x t₂) * deriv x ξ₂ * ((x t₂ - x t₁) * deriv y ξ₁) := by ring
          _ = (x t₂ - x t₁) * deriv x ξ₁ * ((y t₃ - y t₂) * deriv x ξ₂) -
              (x t₃ - x t₂) * deriv x ξ₂ * ((y t₂ - y t₁) * deriv x ξ₁) := by rw [← h1, ← h2]
          _ = _ := by ring
      have hlhs_pos : 0 < (deriv x ξ₁ * deriv y ξ₂ - deriv y ξ₁ * deriv x ξ₂) *
          ((x t₂ - x t₁) * (x t₃ - x t₂)) :=
        mul_pos hcross_pos (mul_pos hx12_pos hx23_pos)
      rw [hprod] at hlhs_pos
      exact (pos_iff_pos_of_mul_pos hlhs_pos).1 (mul_pos hdx1_pos hdx2_pos)
    rw [htri_eq, abs_of_pos harea_pos] at h0
    linarith

end FiniteCardAndArcGeometryHelpers

end

end

end Papers.arxiv_2302_03809
