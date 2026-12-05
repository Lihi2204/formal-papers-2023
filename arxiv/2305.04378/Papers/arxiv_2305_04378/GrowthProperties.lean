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

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Papers.arxiv_2305_04378.CrossDynamics

import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Symmetries, Locality, Inertness, Voraciousness, and Origin Hitting Time

Further structural foundations for cross-neighborhood cellular automaton growth on $\mathbb{Z}^2$:

1. **Symmetries**: translation and transpose equivariance of full-lattice and $0$-boundary growth,
   discrete-torus shift `torusShift2D`, and torus translation equivariance of periodic growth.
2. **Speed-of-light locality**: dependence of $x \in \xi_t$ only on $\xi_0$ in the $\ell^\infty$
   ball of radius $t \rho$, and agreement of full-lattice and periodic growth at the box center
   for $2 t \rho < n$.
3. **Inertness and voraciousness**: `IsCrossInert`, `IsCrossVoracious`, non-voraciousness
   `not_isCrossVoracious` whenever finite height $h \le \rho$ and width $\ge \max(h, 2)$, and
   voraciousness of $r = 1$ bootstrap percolation.
4. **Origin hitting time and measurability**: `crossOriginHitTime` ($T \in \mathbb{N}_\infty$)
   and measurability on $\mathrm{Set}(\mathbb{Z} \times \mathbb{Z})$.

## Main declarations

- `Papers.arxiv_2305_04378.crossGrowth_add_image`,
  `Papers.arxiv_2305_04378.crossGrowth_swap_image`,
  `Papers.arxiv_2305_04378.torusShift2D`,
  `Papers.arxiv_2305_04378.crossGrowthPeriodic_torusShift2D_image`.
- `Papers.arxiv_2305_04378.crossGrowth_mem_iff_of_eq_on_ball`,
  `Papers.arxiv_2305_04378.mem_crossGrowth_iff_periodic_of_ball_subset`,
  `Papers.arxiv_2305_04378.mem_crossGrowth_center_iff_periodic`.
- `Papers.arxiv_2305_04378.IsCrossInert`, `Papers.arxiv_2305_04378.crossInfiniteSeeds`,
  `Papers.arxiv_2305_04378.IsCrossVoracious`, `Papers.arxiv_2305_04378.not_isCrossVoracious`,
  `Papers.arxiv_2305_04378.isCrossVoracious_bootstrapZeroSet_one`.
- `Papers.arxiv_2305_04378.crossOriginHitTime`,
  `Papers.arxiv_2305_04378.measurableSet_isBoxSpanned`,
  `Papers.arxiv_2305_04378.measurable_crossOriginHitTime`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-intro}` (lines 303–346): inert configurations, voraciousness and
  non-voraciousness, and origin hitting time $T$.
- `\label{sec-prelim}` (`\label{lemma-lb-easy}`, lines 632–648): discrete-torus translation
  invariance and speed-of-light locality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open scoped Finset

/-! ### Symmetries and speed-of-light locality -/

section SymmetriesAndLocality

/-- Lattice translation equivariance of full-lattice growth on $\mathbb{Z}^2$. -/
theorem crossGrowth_add_image (Z : Set (ℕ × ℕ)) (ρ : ℕ) (v : ℤ × ℤ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth Z ρ ((· + v) '' ξ₀) t = (· + v) '' crossGrowth Z ρ ξ₀ t := by
  have hinj : Function.Injective (· + v : ℤ × ℤ → ℤ × ℤ) := add_left_injective v
  induction t with
  | zero => simp only [crossGrowth_zero]
  | succ _ ih =>
    rw [crossGrowth_succ, ih, crossGrowth_succ]; ext y
    refine ⟨fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩, ?_⟩
    · have hsub : (y - v) + v = y := sub_add_cancel y v
      rw [mem_crossStep] at hy ⊢
      rcases hy with hyA | hyZ
      · rw [← hsub] at hyA; exact Or.inl (hinj.mem_set_image.mp hyA)
      · refine Or.inr ?_; rw [Set.mem_ofPred_eq] at hyZ ⊢
        rwa [← crossHorizCount_add_image ρ (y - v) v _, ← crossVertCount_add_image ρ (y - v) v _,
          hsub]
    · rintro ⟨x, hx, rfl⟩
      rw [mem_crossStep] at hx ⊢
      rcases hx with hxA | hxZ
      · exact Or.inl ⟨x, hxA, rfl⟩
      · refine Or.inr ?_; rw [Set.mem_ofPred_eq] at hxZ ⊢
        rwa [crossHorizCount_add_image, crossVertCount_add_image]

private lemma crossStep_swap_image (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) :
    crossStep (Prod.swap ⁻¹' Z) ρ (Prod.swap '' A) = Prod.swap '' crossStep Z ρ A := by
  have hinj : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  ext y; refine ⟨fun hy ↦ ⟨y.swap, ?_, Prod.swap_swap y⟩, ?_⟩
  · rw [mem_crossStep] at hy ⊢
    rcases hy with hyA | hyZ
    · rw [← Prod.swap_swap y] at hyA; exact Or.inl (hinj.mem_set_image.mp hyA)
    · refine Or.inr ?_
      have h1 := crossHorizCount_swap_image ρ y.swap A
      have h2 := crossVertCount_swap_image ρ y.swap A
      rw [Prod.swap_swap] at h1 h2
      change (crossHorizCount ρ y (Prod.swap '' A), crossVertCount ρ y (Prod.swap '' A)) ∉
        Prod.swap ⁻¹' Z at hyZ
      rwa [Set.mem_preimage, h1, h2] at hyZ
  · rintro ⟨x, hx, rfl⟩
    rw [mem_crossStep] at hx ⊢
    rcases hx with hxA | hxZ
    · exact Or.inl ⟨x, hxA, rfl⟩
    · refine Or.inr ?_
      rwa [Set.mem_preimage, crossHorizCount_swap_image, crossVertCount_swap_image]

/-- Transpose equivariance of full-lattice growth on $\mathbb{Z}^2$. -/
theorem crossGrowth_swap_image (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth (Prod.swap ⁻¹' Z) ρ (Prod.swap '' ξ₀) t = Prod.swap '' crossGrowth Z ρ ξ₀ t := by
  induction t with
  | zero => simp only [crossGrowth_zero]
  | succ _ ih => rw [crossGrowth_succ, ih, crossStep_swap_image, crossGrowth_succ]

private lemma image_swap_latticeBox2D (n : ℕ) :
    Prod.swap '' (latticeBox2D n : Set (ℤ × ℤ)) = (latticeBox2D n : Set (ℤ × ℤ)) := by
  ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [and_comm] using hy,
    fun hx ↦ ⟨x.swap, by simpa [and_comm] using hx, Prod.swap_swap x⟩⟩

/-- Transpose equivariance of $0$-boundary growth on $B_n$. -/
theorem crossGrowthOn_latticeBox2D_swap_image (Z : Set (ℕ × ℕ)) (ρ n : ℕ)
    (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn (Prod.swap ⁻¹' Z) ρ (latticeBox2D n : Set (ℤ × ℤ)) (Prod.swap '' ξ₀) t =
      Prod.swap '' crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t := by
  have hinj : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  induction t with
  | zero =>
    rw [crossGrowthOn_zero, crossGrowthOn_zero, Set.image_inter hinj, image_swap_latticeBox2D]
  | succ _ ih =>
    rw [crossGrowthOn_succ, ih, crossStep_swap_image, ← image_swap_latticeBox2D n,
      ← Set.image_inter hinj, image_swap_latticeBox2D, crossGrowthOn_succ]

/-- Discrete-torus translation on $B_n = [0, n - 1]^2$, extended by the identity outside $B_n$. -/
def torusShift2D (n : ℕ) (v : ℤ × ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  if x ∈ (latticeBox2D n : Set (ℤ × ℤ)) then
    ((x.1 + v.1).emod (n : ℤ), (x.2 + v.2).emod (n : ℤ))
  else x

theorem torusShift2D_def (n : ℕ) (v x : ℤ × ℤ) :
    torusShift2D n v x =
      if x ∈ (latticeBox2D n : Set (ℤ × ℤ)) then
        ((x.1 + v.1).emod (n : ℤ), (x.2 + v.2).emod (n : ℤ))
      else x := by rfl

theorem torusShift2D_mem_latticeBox2D_iff (n : ℕ) (v x : ℤ × ℤ) :
    torusShift2D n v x ∈ latticeBox2D n ↔ x ∈ latticeBox2D n := by
  rw [torusShift2D_def]
  by_cases hx : x ∈ (latticeBox2D n : Set (ℤ × ℤ))
  · have hn : (0 : ℤ) < (n : ℤ) := by rw [Finset.mem_coe, mem_latticeBox2D] at hx; omega
    simp only [hx, ↓reduceIte, mem_latticeBox2D, Finset.mem_coe.mp hx, iff_true]
    exact ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩,
      Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  · simp [hx]

@[simp] theorem torusShift2D_neg_apply (n : ℕ) (v x : ℤ × ℤ) :
    torusShift2D n (-v) (torusShift2D n v x) = x := by
  by_cases hx : x ∈ (latticeBox2D n : Set (ℤ × ℤ))
  · have hy : torusShift2D n v x ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
      Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n v x).mpr hx)
    rw [torusShift2D_def n (-v)]; simp only [hy, ↓reduceIte]
    rw [torusShift2D_def n v]; simp only [hx, ↓reduceIte, Prod.fst_neg, Prod.snd_neg]
    rw [Finset.mem_coe, mem_latticeBox2D] at hx; ext
    · change ((x.1 + v.1) % (n : ℤ) + -v.1) % (n : ℤ) = x.1
      rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt hx.1.1 hx.1.2]
    · change ((x.2 + v.2) % (n : ℤ) + -v.2) % (n : ℤ) = x.2
      rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt hx.2.1 hx.2.2]
  · have hy : torusShift2D n v x ∉ (latticeBox2D n : Set (ℤ × ℤ)) :=
      fun h ↦ hx ((torusShift2D_mem_latticeBox2D_iff n v x).mp h)
    rw [torusShift2D_def n (-v)]; simp only [hy, ↓reduceIte]
    rw [torusShift2D_def n v]; simp only [hx, ↓reduceIte]

/-- For every $n$ and shift vector $v \in \mathbb{Z}^2$, `torusShift2D n v` is bijective on
$\mathbb{Z}^2$. -/
theorem torusShift2D_bijective (n : ℕ) (v : ℤ × ℤ) : Function.Bijective (torusShift2D n v) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨torusShift2D n (-v), torusShift2D_neg_apply n v, fun x ↦ by
      simpa using torusShift2D_neg_apply n (-v) x⟩

@[simp] theorem image_torusShift2D_latticeBox2D (n : ℕ) (v : ℤ × ℤ) :
    torusShift2D n v '' (latticeBox2D n : Set (ℤ × ℤ)) = (latticeBox2D n : Set (ℤ × ℤ)) := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦
      hxy ▸ Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n v x).mpr hx),
    fun hy ↦ ⟨torusShift2D n (-v) y,
      Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n (-v) y).mpr hy),
      by simpa using torusShift2D_neg_apply n (-v) y⟩⟩

private lemma torusShift2D_swap (n : ℕ) (v x : ℤ × ℤ) :
    (torusShift2D n v x).swap = torusShift2D n v.swap x.swap := by
  have hmem : x.swap ∈ (latticeBox2D n : Set (ℤ × ℤ)) ↔ x ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by
    simp [and_comm]
  rw [torusShift2D_def, torusShift2D_def]
  by_cases hx : x ∈ (latticeBox2D n : Set (ℤ × ℤ))
  · simp [hx, hmem.mpr hx]
  · simp [hx, mt hmem.mp hx]

private lemma crossPeriodicHorizCount_torusShift2D {ρ n : ℕ} {v x : ℤ × ℤ}
    (hx : x ∈ (latticeBox2D n : Set (ℤ × ℤ))) (A : Set (ℤ × ℤ)) :
    crossPeriodicHorizCount ρ n (torusShift2D n v x) (torusShift2D n v '' A) =
      crossPeriodicHorizCount ρ n x A := by
  have hinj := (torusShift2D_bijective n v).injective
  have hn : (0 : ℤ) < (n : ℤ) := by rw [Finset.mem_coe, mem_latticeBox2D] at hx; omega
  have hnhd : crossPeriodicHorizNhd ρ n (torusShift2D n v x) =
      (crossPeriodicHorizNhd ρ n x).image (torusShift2D n v) := by
    rw [crossPeriodicHorizNhd_def, crossPeriodicHorizNhd_def, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    have hz : ((x.1 + i).emod n, x.2.emod n) ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
      Finset.mem_coe.mpr <| mem_latticeBox2D.mpr
        ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩,
          Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
    rw [Function.comp_apply, torusShift2D_def, torusShift2D_def]
    simp only [hx, hz, ↓reduceIte]; ext
    · change (((x.1 + v.1) % (n : ℤ) + i) % (n : ℤ)) = (((x.1 + i) % (n : ℤ) + v.1) % (n : ℤ))
      rw [Int.emod_add_emod, Int.emod_add_emod, add_right_comm]
    · change (((x.2 + v.2) % (n : ℤ)) % (n : ℤ)) = ((x.2 % (n : ℤ) + v.2) % (n : ℤ))
      rw [Int.emod_add_emod, Int.emod_emod]
  rw [crossPeriodicHorizCount_def, hnhd, Finset.coe_image, ← Set.image_inter hinj,
    Set.ncard_image_of_injective _ hinj, crossPeriodicHorizCount_def]

private lemma crossPeriodicVertCount_torusShift2D {ρ n : ℕ} {v x : ℤ × ℤ}
    (hx : x ∈ (latticeBox2D n : Set (ℤ × ℤ))) (A : Set (ℤ × ℤ)) :
    crossPeriodicVertCount ρ n (torusShift2D n v x) (torusShift2D n v '' A) =
      crossPeriodicVertCount ρ n x A := by
  have hxSwap : x.swap ∈ (latticeBox2D n : Set (ℤ × ℤ)) := by simpa [and_comm] using hx
  have hcomm :
      Prod.swap '' (torusShift2D n v '' A) = torusShift2D n v.swap '' (Prod.swap '' A) := by
    ext z; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦
        ⟨a.swap, ⟨a, ha, rfl⟩, (torusShift2D_swap n v a).symm.trans h⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨torusShift2D n v a, ⟨a, ha, rfl⟩, by rw [torusShift2D_swap, h]⟩⟩
  rw [crossPeriodicVertCount_eq_swap, torusShift2D_swap, hcomm,
    crossPeriodicHorizCount_torusShift2D hxSwap, ← crossPeriodicVertCount_eq_swap]

/-- Discrete-torus translation equivariance of periodic-boundary growth on $B_n$. -/
theorem crossGrowthPeriodic_torusShift2D_image (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (v : ℤ × ℤ)
    (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthPeriodic Z ρ n (torusShift2D n v '' ξ₀) t =
      torusShift2D n v '' crossGrowthPeriodic Z ρ n ξ₀ t := by
  have hinj := (torusShift2D_bijective n v).injective
  induction t with
  | zero =>
    rw [crossGrowthPeriodic_zero, crossGrowthPeriodic_zero, Set.image_inter hinj,
      image_torusShift2D_latticeBox2D]
  | succ _ ih =>
    rw [crossGrowthPeriodic_succ, ih, crossGrowthPeriodic_succ, crossPeriodicStep_def,
      crossPeriodicStep_def]
    ext y; refine ⟨fun hy ↦ ?_, ?_⟩
    · let x := torusShift2D n (-v) y
      have hxy : torusShift2D n v x = y := by simpa [x] using torusShift2D_neg_apply n (-v) y
      have hbox (h : y ∈ (latticeBox2D n : Set (ℤ × ℤ))) : x ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
        Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n (-v) y).mpr h)
      refine ⟨x, ?_, hxy⟩; rcases hy with ⟨hyA, hyB⟩ | ⟨hyB, hyZ⟩
      · rw [← hxy] at hyA; exact Or.inl ⟨hinj.mem_set_image.mp hyA, hbox hyB⟩
      · refine Or.inr ⟨hbox hyB, ?_⟩
        rwa [← hxy, crossPeriodicHorizCount_torusShift2D (hbox hyB) _,
          crossPeriodicVertCount_torusShift2D (hbox hyB) _] at hyZ
    · rintro ⟨x, ⟨hxA, hxB⟩ | ⟨hxB, hxZ⟩, rfl⟩
      · exact Or.inl ⟨⟨x, hxA, rfl⟩,
          Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n v x).mpr hxB)⟩
      · refine Or.inr ⟨Finset.mem_coe.mpr ((torusShift2D_mem_latticeBox2D_iff n v x).mpr hxB), ?_⟩
        rwa [crossPeriodicHorizCount_torusShift2D hxB _, crossPeriodicVertCount_torusShift2D hxB _]

theorem crossGrowthPeriodicInf_torusShift2D_image (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (v : ℤ × ℤ)
    (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthPeriodicInf Z ρ n (torusShift2D n v '' ξ₀) =
      torusShift2D n v '' crossGrowthPeriodicInf Z ρ n ξ₀ := by
  simp_rw [crossGrowthPeriodicInf_def, Set.image_iUnion, crossGrowthPeriodic_torusShift2D_image]

private lemma ball_step_bound {x y z : ℤ × ℤ} {t ρ : ℕ}
    (hy1 : |y.1 - x.1| ≤ (ρ : ℤ)) (hy2 : |y.2 - x.2| ≤ (ρ : ℤ))
    (hz : max |z.1 - y.1| |z.2 - y.2| ≤ ((t * ρ : ℕ) : ℤ)) :
    max |z.1 - x.1| |z.2 - x.2| ≤ (((t + 1) * ρ : ℕ) : ℤ) := by
  rw [Nat.add_mul, one_mul, Nat.cast_add, max_le_iff, abs_le, abs_le]
  rw [max_le_iff, abs_le, abs_le] at hz
  rw [abs_le] at hy1 hy2
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- Speed-of-light locality: occupation of $x$ at time $t$ depends only on $\xi_0$ inside the
$\ell^\infty$-ball of radius $t \rho$ around $x$. -/
theorem crossGrowth_mem_iff_of_eq_on_ball {Z : Set (ℕ × ℕ)} {ρ : ℕ}
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} {t : ℕ} {x : ℤ × ℤ}
    (heq : ∀ z : ℤ × ℤ, max |z.1 - x.1| |z.2 - x.2| ≤ ((t * ρ : ℕ) : ℤ) →
      (z ∈ ξ₀ ↔ z ∈ ξ₀')) :
    x ∈ crossGrowth Z ρ ξ₀ t ↔ x ∈ crossGrowth Z ρ ξ₀' t := by
  induction t generalizing x with
  | zero => simp only [crossGrowth_zero]; exact heq x (by simp)
  | succ t ih =>
    have hball : ∀ y : ℤ × ℤ, |y.1 - x.1| ≤ (ρ : ℤ) → |y.2 - x.2| ≤ (ρ : ℤ) →
        (y ∈ crossGrowth Z ρ ξ₀ t ↔ y ∈ crossGrowth Z ρ ξ₀' t) :=
      fun y hy1 hy2 ↦ ih fun z hz ↦ heq z (ball_step_bound hy1 hy2 hz)
    have hh := crossHorizCount_congr (ρ := ρ) (x := x)
      (A := crossGrowth Z ρ ξ₀ t) (B := crossGrowth Z ρ ξ₀' t) fun y hy ↦ by
        rw [mem_crossHorizNhd] at hy; exact hball y hy.1 (by simp [hy.2])
    have hv := crossVertCount_congr (ρ := ρ) (x := x)
      (A := crossGrowth Z ρ ξ₀ t) (B := crossGrowth Z ρ ξ₀' t) fun y hy ↦ by
        rw [mem_crossVertNhd] at hy; exact hball y (by simp [hy.1]) hy.2
    simp only [crossGrowth_succ, mem_crossStep, hh, hv, hball x (by simp) (by simp)]

/-- If the $\ell^\infty$-ball of radius $t \rho$ around $x$ lies in $B_n$, full-lattice and
periodic-boundary growth agree at $x$ at time $t$. -/
theorem mem_crossGrowth_iff_periodic_of_ball_subset {Z : Set (ℕ × ℕ)} {ρ n : ℕ}
    {ξ₀ : Set (ℤ × ℤ)} {t : ℕ} {x : ℤ × ℤ}
    (hball : ∀ z : ℤ × ℤ, max |z.1 - x.1| |z.2 - x.2| ≤ ((t * ρ : ℕ) : ℤ) →
      z ∈ latticeBox2D n) :
    x ∈ crossGrowth Z ρ ξ₀ t ↔ x ∈ crossGrowthPeriodic Z ρ n ξ₀ t := by
  have hxB : x ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
    Finset.mem_coe.mpr (hball x (by simp only [sub_self, abs_zero, max_self]; omega))
  induction t generalizing x with
  | zero => simp [hxB]
  | succ t ih =>
    have hstep : ∀ y : ℤ × ℤ, |y.1 - x.1| ≤ (ρ : ℤ) → |y.2 - x.2| ≤ (ρ : ℤ) →
        y ∈ latticeBox2D n ∧
          (y ∈ crossGrowth Z ρ ξ₀ t ↔ y ∈ crossGrowthPeriodic Z ρ n ξ₀ t) := by
      intro y hy1 hy2
      have hsub : ∀ z : ℤ × ℤ, max |z.1 - y.1| |z.2 - y.2| ≤ ((t * ρ : ℕ) : ℤ) →
          z ∈ latticeBox2D n := fun z hz ↦ hball z (ball_step_bound hy1 hy2 hz)
      have hyB := hsub y (by simp only [sub_self, abs_zero, max_self]; omega)
      exact ⟨hyB, ih hsub (Finset.mem_coe.mpr hyB)⟩
    have hnhd_h : crossPeriodicHorizNhd ρ n x = crossHorizNhd ρ x := by
      rw [crossPeriodicHorizNhd_def, crossHorizNhd_def]; refine Finset.image_congr fun i hi ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc] at hi
      have hyB := mem_latticeBox2D.mp (hstep (x.1 + i, x.2) (by rw [abs_le]; omega) (by simp)).1
      ext <;> [exact Int.emod_eq_of_lt hyB.1.1 hyB.1.2; exact Int.emod_eq_of_lt hyB.2.1 hyB.2.2]
    have hnhd_v : crossPeriodicVertNhd ρ n x = crossVertNhd ρ x := by
      rw [crossPeriodicVertNhd_def, crossVertNhd_def]; refine Finset.image_congr fun j hj ↦ ?_
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      have hyB := mem_latticeBox2D.mp (hstep (x.1, x.2 + j) (by simp) (by rw [abs_le]; omega)).1
      ext <;> [exact Int.emod_eq_of_lt hyB.1.1 hyB.1.2; exact Int.emod_eq_of_lt hyB.2.1 hyB.2.2]
    have hh : crossHorizCount ρ x (crossGrowth Z ρ ξ₀ t) =
        crossPeriodicHorizCount ρ n x (crossGrowthPeriodic Z ρ n ξ₀ t) := by
      rw [crossPeriodicHorizCount_def, hnhd_h, ← crossHorizCount_def]
      exact crossHorizCount_congr fun y hy ↦
        (hstep y (mem_crossHorizNhd.mp hy).1 (by simp [(mem_crossHorizNhd.mp hy).2])).2
    have hv : crossVertCount ρ x (crossGrowth Z ρ ξ₀ t) =
        crossPeriodicVertCount ρ n x (crossGrowthPeriodic Z ρ n ξ₀ t) := by
      rw [crossPeriodicVertCount_def, hnhd_v, ← crossVertCount_def]
      exact crossVertCount_congr fun y hy ↦
        (hstep y (by simp [(mem_crossVertNhd.mp hy).1]) (mem_crossVertNhd.mp hy).2).2
    simp only [crossGrowth_succ, mem_crossStep, crossGrowthPeriodic_succ, crossPeriodicStep_def,
      Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, hxB, and_true, true_and, hh, hv,
      (hstep x (by simp) (by simp)).2]

theorem center_mem_latticeBox2D {n : ℕ} (hn : 1 ≤ n) :
    ((n / 2 : ℤ), (n / 2 : ℤ)) ∈ latticeBox2D n := by rw [mem_latticeBox2D]; omega

/-- Speed-of-light comparison at the box center: if $2 t \rho < n$, full-lattice and
periodic-boundary growth agree at $(\lfloor n / 2 \rfloor, \lfloor n / 2 \rfloor)$ at time $t$. -/
theorem mem_crossGrowth_center_iff_periodic {Z : Set (ℕ × ℕ)} {ρ n t : ℕ}
    (ht : 2 * (t * ρ) < n) (ξ₀ : Set (ℤ × ℤ)) :
    ((n / 2 : ℤ), (n / 2 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t ↔
      ((n / 2 : ℤ), (n / 2 : ℤ)) ∈ crossGrowthPeriodic Z ρ n ξ₀ t := by
  refine mem_crossGrowth_iff_periodic_of_ball_subset fun z hz ↦ ?_
  rw [max_le_iff, abs_le, abs_le] at hz; rw [mem_latticeBox2D]; omega

end SymmetriesAndLocality

/-! ### Inertness, voraciousness, origin hitting time, and measurability -/

section InertVoraciousAndMeasurability

/-- A configuration $A \subseteq \mathbb{Z}^2$ is inert if one step of cross-neighborhood growth
leaves $A$ unchanged. -/
def IsCrossInert (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) : Prop := crossStep Z ρ A = A

theorem isCrossInert_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) :
    IsCrossInert Z ρ A = (crossStep Z ρ A = A) := by rfl

theorem isCrossInert_iff_forall_notMem {Z : Set (ℕ × ℕ)} {ρ : ℕ} {A : Set (ℤ × ℤ)} :
    IsCrossInert Z ρ A ↔ ∀ x ∉ A, (crossHorizCount ρ x A, crossVertCount ρ x A) ∈ Z := by
  rw [isCrossInert_def]
  exact ⟨fun h x hxA ↦ by_contra fun hZ ↦
      hxA (h ▸ (mem_crossStep.mpr (Or.inr hZ) : x ∈ crossStep Z ρ A)),
    fun h ↦ Set.Subset.antisymm
      (fun x hx ↦ (mem_crossStep.mp hx).elim id fun hZ ↦ by_contra fun hxA ↦ hZ (h x hxA))
      (subset_crossStep Z ρ A)⟩

theorem isCrossInert_iff_crossGrowth_eq {Z : Set (ℕ × ℕ)} {ρ : ℕ} {A : Set (ℤ × ℤ)} :
    IsCrossInert Z ρ A ↔ ∀ t : ℕ, crossGrowth Z ρ A t = A := by
  rw [isCrossInert_def]
  exact ⟨fun h t ↦ by
      induction t with | zero => rw [crossGrowth_zero] | succ _ ih => rw [crossGrowth_succ, ih, h],
    fun h ↦ by simpa [crossGrowth_succ, crossGrowth_zero] using h 1⟩

theorem IsCrossInert.crossGrowthInf_eq {Z : Set (ℕ × ℕ)} {ρ : ℕ} {A : Set (ℤ × ℤ)}
    (h : IsCrossInert Z ρ A) : crossGrowthInf Z ρ A = A := by
  ext x; simp [isCrossInert_iff_crossGrowth_eq.mp h]

@[simp] theorem isCrossInert_univ (Z : Set (ℕ × ℕ)) (ρ : ℕ) : IsCrossInert Z ρ Set.univ := by
  rw [isCrossInert_def]
  exact Set.Subset.antisymm (Set.subset_univ _) (subset_crossStep Z ρ Set.univ)

theorem not_isCrossInert_empty_of_zero_notMem {Z : Set (ℕ × ℕ)} (h0 : (0, 0) ∉ Z) (ρ : ℕ) :
    ¬ IsCrossInert Z ρ ∅ := by
  rw [isCrossInert_iff_forall_notMem]; intro h; have hmem := h (0, 0) (Set.notMem_empty _)
  simp [crossHorizCount_def, crossVertCount_def, h0] at hmem

@[simp] theorem isBoxSpannedAt_univ (Z : Set (ℕ × ℕ)) (ρ n t : ℕ) :
    IsBoxSpannedAt Z ρ n t Set.univ := by
  rw [isBoxSpannedAt_def]; refine Set.Subset.antisymm (crossGrowthOn_subset Z ρ _ _ t) ?_
  simpa using crossGrowthOn_mono_time Z ρ (latticeBox2D n : Set (ℤ × ℤ)) Set.univ (Nat.zero_le t)

@[simp] theorem isBoxSpanned_univ (Z : Set (ℕ × ℕ)) (ρ n : ℕ) : IsBoxSpanned Z ρ n Set.univ :=
  isBoxSpanned_iff_isBoxSpannedAt_sq.mpr (isBoxSpannedAt_univ Z ρ n (n ^ 2))

theorem not_isBoxSpanned_empty_of_zero_mem {Z : Set (ℕ × ℕ)} (h0 : (0, 0) ∈ Z) (ρ : ℕ)
    {n : ℕ} (hn : 1 ≤ n) : ¬ IsBoxSpanned Z ρ n ∅ := by
  have hempty : ∀ t, crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ∅ t = ∅ := fun t ↦ by
    induction t with
    | zero => rw [crossGrowthOn_zero, Set.empty_inter]
    | succ _ ih =>
      rw [crossGrowthOn_succ, ih, crossStep_def]
      ext x; simp [crossHorizCount_def, crossVertCount_def, h0]
  rw [isBoxSpanned_iff_isBoxSpannedAt_sq, isBoxSpannedAt_def, hempty]; intro h
  exact Set.notMem_empty _ (h ▸ Finset.mem_coe.mpr (center_mem_latticeBox2D hn))

/-- Family $\mathcal{A}$ of finite seed sets $A \subseteq \mathbb{Z}^2$ that generate an infinite
final occupied set $\xi_\infty$. -/
def crossInfiniteSeeds (Z : Set (ℕ × ℕ)) (ρ : ℕ) : Set (Set (ℤ × ℤ)) :=
  {A | A.Finite ∧ (crossGrowthInf Z ρ A).Infinite}

theorem crossInfiniteSeeds_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) :
    crossInfiniteSeeds Z ρ = {A | A.Finite ∧ (crossGrowthInf Z ρ A).Infinite} := by rfl

@[simp, grind =] theorem mem_crossInfiniteSeeds {Z : Set (ℕ × ℕ)} {ρ : ℕ} {A : Set (ℤ × ℤ)} :
    A ∈ crossInfiniteSeeds Z ρ ↔ A.Finite ∧ (crossGrowthInf Z ρ A).Infinite := by
  rw [crossInfiniteSeeds_def]; exact Iff.rfl

/-- Cross-neighborhood dynamics is voracious if every minimum-cardinality finite seed generating an
infinite final configuration fills the entire lattice $\mathbb{Z}^2$. -/
def IsCrossVoracious (Z : Set (ℕ × ℕ)) (ρ : ℕ) : Prop :=
  ∀ A ∈ crossInfiniteSeeds Z ρ,
    (∀ B ∈ crossInfiniteSeeds Z ρ, A.encard ≤ B.encard) → crossGrowthInf Z ρ A = Set.univ

theorem isCrossVoracious_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) :
    IsCrossVoracious Z ρ = (∀ A ∈ crossInfiniteSeeds Z ρ,
      (∀ B ∈ crossInfiniteSeeds Z ρ, A.encard ≤ B.encard) → crossGrowthInf Z ρ A = Set.univ) := by
  rfl

private lemma crossCount_prod_of_fst_notMem (ρ : ℕ) {S₁ S₂ : Set ℤ} {x : ℤ × ℤ} (hx1 : x.1 ∉ S₁) :
    crossVertCount ρ x (S₁ ×ˢ S₂) = 0 ∧ (crossHorizCount ρ x (S₁ ×ˢ S₂) : ℕ∞) ≤ S₁.encard := by
  refine ⟨?_, ?_⟩
  · suffices ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ S₁ ×ˢ S₂) = ∅ by
      rw [crossVertCount_def, this, Set.ncard_empty]
    ext y; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_crossVertNhd, Set.mem_prod,
      Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hy h1 _ ↦ hx1 (hy.1.symm.trans (rfl : y.1 = y.1) ▸ h1)
  · have hinj : Set.InjOn Prod.fst ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ S₁ ×ˢ S₂) := by
      intro y hy z hz hyz
      have hy2 := (mem_crossHorizNhd.mp hy.1).2; have hz2 := (mem_crossHorizNhd.mp hz.1).2
      ext <;> [exact hyz; exact hy2.trans hz2.symm]
    rw [crossHorizCount_def]
    exact (Set.ncard_le_encard _).trans (Set.encard_le_encard_of_injOn (fun y hy ↦ hy.2.1) hinj)

/-- Non-voraciousness of supercritical cross-neighborhood dynamics whenever $\mathcal{Z}$ is a
lower set of finite height $h \le \rho$ and width at least $\max(h, 2)$. -/
theorem not_isCrossVoracious {Z : Set (ℕ × ℕ)} {ρ h : ℕ} (hZ : IsLowerSet Z)
    (hh : zeroSetHeight Z = (h : ℕ∞)) (hw : max (h : ℕ∞) 2 ≤ zeroSetWidth Z) (hρ : h ≤ ρ) :
    ¬ IsCrossVoracious Z ρ := by
  have hw2 : (2 : ℕ∞) ≤ zeroSetWidth Z := le_of_max_le_right hw
  have hwh : (h : ℕ∞) ≤ zeroSetWidth Z := le_of_max_le_left hw
  have h00 : (0, 0) ∈ Z :=
    (mem_zero_left_iff_lt_zeroSetWidth hZ).mpr (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hw2)
  have hh_pos : 1 ≤ h := (mem_zero_right_iff_of_zeroSetHeight_eq_coe hZ hh 0).mp h00
  have hmin : ∀ B ∈ crossInfiniteSeeds Z ρ, (h : ℕ∞) ≤ B.encard := by
    intro B hB; rw [mem_crossInfiniteSeeds] at hB
    obtain ⟨hBfin, hBinf⟩ := hB; by_contra hlt; push Not at hlt
    let R : Set (ℤ × ℤ) := (Prod.fst '' B) ×ˢ (Prod.snd '' B)
    have hRfin : R.Finite := (hBfin.image Prod.fst).prod (hBfin.image Prod.snd)
    have hRinert : IsCrossInert Z ρ R := by
      rw [isCrossInert_iff_forall_notMem]; intro x hxR
      by_cases hx1 : x.1 ∈ Prod.fst '' B
      · have hx2 : x.swap.1 ∉ Prod.snd '' B := fun hx2 ↦ hxR ⟨hx1, hx2⟩
        have hprod : Prod.swap '' R = (Prod.snd '' B) ×ˢ (Prod.fst '' B) := by
          ext ⟨y₁, y₂⟩; simp [R, and_comm]
        obtain ⟨hh0, hv_le⟩ :=
          crossCount_prod_of_fst_notMem ρ (S₂ := Prod.fst '' B) (x := x.swap) hx2
        rw [← hprod, crossVertCount_swap_image] at hh0
        rw [← hprod, crossHorizCount_swap_image] at hv_le
        rw [hh0]; refine (mem_zero_right_iff_lt_zeroSetHeight hZ).mpr ?_
        exact (hv_le.trans (Set.encard_image_le _ _)).trans_lt (hh.symm ▸ hlt)
      · obtain ⟨hv0, hh_le⟩ := crossCount_prod_of_fst_notMem ρ (S₂ := Prod.snd '' B) hx1
        rw [hv0]; refine (mem_zero_left_iff_lt_zeroSetWidth hZ).mpr ?_
        exact ((hh_le.trans (Set.encard_image_le _ _)).trans_lt hlt).trans_le hwh
    exact hBinf (hRfin.subset (hRinert.crossGrowthInf_eq ▸
      crossGrowthInf_mono hZ ρ fun b hb ↦ ⟨⟨b, hb, rfl⟩, ⟨b, hb, rfl⟩⟩))
  let F₀ : Finset (ℤ × ℤ) := (Finset.range h).image fun k : ℕ ↦ ((0 : ℤ), (k : ℤ))
  let A₀ : Set (ℤ × ℤ) := (F₀ : Set (ℤ × ℤ))
  have hA₀_card : A₀.encard = (h : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _
      (fun i j hij ↦ by injection hij; omega), Finset.card_range]
  let V : Set (ℤ × ℤ) := ({(0 : ℤ)} : Set ℤ) ×ˢ Set.univ
  have hVinert : IsCrossInert Z ρ V := by
    rw [isCrossInert_iff_forall_notMem]; intro x hxV
    obtain ⟨hv0, hh_le⟩ :=
      crossCount_prod_of_fst_notMem ρ (S₂ := Set.univ) (fun h0 ↦ hxV ⟨h0, trivial⟩)
    rw [Set.encard_singleton] at hh_le; rw [hv0]
    exact (mem_zero_left_iff_lt_zeroSetWidth hZ).mpr
      ((hh_le.trans_lt (by decide : (1 : ℕ∞) < 2)).trans_le hw2)
  have hgrow : ∀ t k : ℕ, k < h + t → ((0 : ℤ), (k : ℤ)) ∈ crossGrowth Z ρ A₀ t := by
    intro t; induction t with
    | zero =>
      exact fun k hk ↦ by
        rw [crossGrowth_zero]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    | succ t ih =>
      intro k hk; by_cases hkt : k < h + t
      · rw [crossGrowth_succ]; exact subset_crossStep Z ρ _ (ih k hkt)
      · have hkeq : k = h + t := by omega
        subst hkeq; rw [crossGrowth_succ, mem_crossStep]; refine Or.inr fun hmem ↦ ?_
        let Ft : Finset (ℤ × ℤ) := (Finset.range h).image fun j : ℕ ↦ ((0 : ℤ), ((t + j : ℕ) : ℤ))
        have hFt_sub : (Ft : Set (ℤ × ℤ)) ⊆
            (crossVertNhd ρ ((0 : ℤ), ((h + t : ℕ) : ℤ)) : Set (ℤ × ℤ)) ∩
              crossGrowth Z ρ A₀ t := by
          intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨j, hj, rfl⟩ := hy
          rw [Finset.mem_range] at hj
          refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩), ih (t + j) (by omega)⟩
          rw [abs_le]; push_cast; omega
        have hFt_card : #Ft = h := by
          rw [Finset.card_image_of_injective _ (fun i j hij ↦ by injection hij; omega),
            Finset.card_range]
        have hv_ge : h ≤ crossVertCount ρ ((0 : ℤ), ((h + t : ℕ) : ℤ)) (crossGrowth Z ρ A₀ t) := by
          rw [crossVertCount_def]
          have hle := Set.ncard_le_ncard hFt_sub ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
          rwa [Set.ncard_coe_finset, hFt_card] at hle
        exact notMem_zero_of_zeroSetHeight_eq_coe hZ hh
          (hZ (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, hv_ge⟩) hmem)
  have hA₀_inf : (crossGrowthInf Z ρ A₀).Infinite := by
    refine (Set.infinite_range_of_injective
      (f := fun k : ℕ ↦ ((0 : ℤ), (k : ℤ))) (fun i j hij ↦ by injection hij; omega)).mono ?_
    rintro _ ⟨k, rfl⟩; exact mem_crossGrowthInf.mpr ⟨k, hgrow k k (by omega)⟩
  rw [isCrossVoracious_def]; intro hvor
  have huniv := hvor A₀ (mem_crossInfiniteSeeds.mpr ⟨F₀.finite_toSet, hA₀_inf⟩)
    fun B hB ↦ hA₀_card ▸ hmin B hB
  have hA₀V : A₀ ⊆ V := by
    intro y hy; rw [Finset.mem_coe, Finset.mem_image] at hy
    obtain ⟨k, _, rfl⟩ := hy; exact ⟨rfl, trivial⟩
  exact one_ne_zero ((hVinert.crossGrowthInf_eq ▸ crossGrowthInf_mono hZ ρ hA₀V)
    (huniv ▸ Set.mem_univ ((1 : ℤ), (0 : ℤ)))).1

private lemma crossGrowthInf_bootstrapZeroSet_one_of_nonempty {ρ : ℕ} (hρ : 1 ≤ ρ)
    {A : Set (ℤ × ℤ)} (hA : A.Nonempty) :
    crossGrowthInf (bootstrapZeroSet 1) ρ A = Set.univ := by
  obtain ⟨x₀, hx₀⟩ := hA
  have hdist : ∀ (d : ℕ) (x : ℤ × ℤ),
      (x.1 - x₀.1).natAbs + (x.2 - x₀.2).natAbs ≤ d →
        x ∈ crossGrowth (bootstrapZeroSet 1) ρ A d := by
    intro d; induction d with
    | zero => intro x hx; have hxeq : x = x₀ := by ext <;> omega
              simpa [hxeq] using hx₀
    | succ d ih =>
      intro x hx; by_cases hle : (x.1 - x₀.1).natAbs + (x.2 - x₀.2).natAbs ≤ d
      · rw [crossGrowth_succ]; exact subset_crossStep _ ρ _ (ih x hle)
      · rw [crossGrowth_succ, mem_crossStep]
        by_cases hxB : x ∈ crossGrowth (bootstrapZeroSet 1) ρ A d
        · exact Or.inl hxB
        · refine Or.inr ?_; rw [notMem_bootstrapZeroSet_crossCount_iff hxB]
          let y : ℤ × ℤ :=
            if x.1 = x₀.1 then (x.1, if x₀.2 < x.2 then x.2 - 1 else x.2 + 1)
            else (if x₀.1 < x.1 then x.1 - 1 else x.1 + 1, x.2)
          have hyA : y ∈ crossGrowth (bootstrapZeroSet 1) ρ A d := by
            apply ih y; simp only [y]; split_ifs <;> omega
          have hyN : y ∈ crossNhd ρ x := by
            rw [mem_crossNhd]; simp only [y, abs_le]; split_ifs <;> omega
          exact Set.Nonempty.ncard_pos ((crossNhd ρ x).finite_toSet.inter_of_left _) ⟨y, hyN, hyA⟩
  ext x; simpa using ⟨(x.1 - x₀.1).natAbs + (x.2 - x₀.2).natAbs, hdist _ x le_rfl⟩

theorem singleton_mem_crossInfiniteSeeds_bootstrapZeroSet_one {ρ : ℕ} (hρ : 1 ≤ ρ)
    (x : ℤ × ℤ) : {x} ∈ crossInfiniteSeeds (bootstrapZeroSet 1) ρ := by
  refine mem_crossInfiniteSeeds.mpr ⟨Set.finite_singleton x, ?_⟩
  rw [crossGrowthInf_bootstrapZeroSet_one_of_nonempty hρ (Set.singleton_nonempty x)]
  exact Set.infinite_univ

/-- Positive voraciousness witness: threshold-$1$ bootstrap percolation with range $\rho \ge 1$ is
voracious. -/
theorem isCrossVoracious_bootstrapZeroSet_one {ρ : ℕ} (hρ : 1 ≤ ρ) :
    IsCrossVoracious (bootstrapZeroSet 1) ρ := by
  rw [isCrossVoracious_def]; intro A hA _
  rw [mem_crossInfiniteSeeds] at hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exfalso
    have hinert : IsCrossInert (bootstrapZeroSet 1) ρ ∅ := by
      rw [isCrossInert_iff_forall_notMem]; intro x _; simp [crossHorizCount_def, crossVertCount_def]
    exact hA.2 (by rw [hinert.crossGrowthInf_eq]; exact Set.finite_empty)
  · exact crossGrowthInf_bootstrapZeroSet_one_of_nonempty hρ hne

/-- First hitting time $T = \inf\{t \ge 0 : (0, 0) \in \xi_t\}$ of the origin under full-lattice
growth, valued in $\mathbb{N}_\infty$. -/
noncomputable def crossOriginHitTime (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t), (t : ℕ∞)

theorem crossOriginHitTime_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossOriginHitTime Z ρ ξ₀ =
      ⨅ (t : ℕ) (_ : ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t), (t : ℕ∞) := by rfl

@[simp] theorem crossOriginHitTime_le_coe_iff {Z : Set (ℕ × ℕ)} {ρ t : ℕ} {ξ₀ : Set (ℤ × ℤ)} :
    crossOriginHitTime Z ρ ξ₀ ≤ (t : ℕ∞) ↔ ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [crossOriginHitTime_def]; exact iInf₂_le t h⟩
  have hlt : crossOriginHitTime Z ρ ξ₀ < ((t + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self t))
  rw [crossOriginHitTime_def, iInf_lt_iff] at hlt; obtain ⟨s, hs⟩ := hlt
  rw [iInf_lt_iff] at hs; obtain ⟨hmem, hslt⟩ := hs
  exact crossGrowth_mono_time Z ρ ξ₀ (Nat.le_of_lt_succ (Nat.cast_lt.mp hslt)) hmem

theorem coe_lt_crossOriginHitTime_iff {Z : Set (ℕ × ℕ)} {ρ t : ℕ} {ξ₀ : Set (ℤ × ℤ)} :
    (t : ℕ∞) < crossOriginHitTime Z ρ ξ₀ ↔ ((0 : ℤ), (0 : ℤ)) ∉ crossGrowth Z ρ ξ₀ t := by
  rw [← not_le, crossOriginHitTime_le_coe_iff]

@[simp] theorem crossOriginHitTime_eq_top_iff {Z : Set (ℕ × ℕ)} {ρ : ℕ} {ξ₀ : Set (ℤ × ℤ)} :
    crossOriginHitTime Z ρ ξ₀ = ⊤ ↔ ((0 : ℤ), (0 : ℤ)) ∉ crossGrowthInf Z ρ ξ₀ := by
  simp [crossOriginHitTime_def, iInf_eq_top]

theorem crossOriginHitTime_antitone {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ) :
    Antitone (crossOriginHitTime Z ρ) :=
  fun _ _ h ↦ by
    rw [crossOriginHitTime_def]; exact le_iInf₂ fun t ht ↦
      crossOriginHitTime_le_coe_iff.mpr (crossGrowth_mono hZ ρ h t ht)

private lemma measurable_crossStep (Z : Set (ℕ × ℕ)) (ρ : ℕ) : Measurable (crossStep Z ρ) := by
  change Measurable fun A ↦ crossStep Z ρ A
  simp_rw [crossStep_def, crossHorizCount_def, crossVertCount_def]
  exact Measurable.of_mem fun x ↦ Measurable.or (measurable_set_mem x) <|
    (MeasurableSet.of_discrete (s := Zᶜ)).mem.comp
      ((measurable_ncard.comp (measurable_const.inter measurable_id)).prodMk
        (measurable_ncard.comp (measurable_const.inter measurable_id)))

theorem measurable_crossGrowth (Z : Set (ℕ × ℕ)) (ρ t : ℕ) :
    Measurable fun ξ₀ : Set (ℤ × ℤ) ↦ crossGrowth Z ρ ξ₀ t := by
  induction t with
  | zero => simp_rw [crossGrowth_zero]; exact measurable_id
  | succ _ ih => simp_rw [crossGrowth_succ]; exact (measurable_crossStep Z ρ).comp ih

/-- Occupation of $x$ at time $t$ is measurable in $\mathrm{Set}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem measurableSet_mem_crossGrowth (Z : Set (ℕ × ℕ)) (ρ : ℕ) (x : ℤ × ℤ) (t : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowth Z ρ ξ₀ t} :=
  (measurableSet_mem x).preimage (measurable_crossGrowth Z ρ t)

theorem measurable_crossGrowthOn (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S : Set (ℤ × ℤ)) (t : ℕ) :
    Measurable fun ξ₀ : Set (ℤ × ℤ) ↦ crossGrowthOn Z ρ S ξ₀ t := by
  induction t with
  | zero => simp_rw [crossGrowthOn_zero]; exact measurable_id.inter measurable_const
  | succ _ ih =>
    simp_rw [crossGrowthOn_succ]
    exact ((measurable_crossStep Z ρ).comp ih).inter measurable_const

/-- Spanning $B_n$ at time $t$ is measurable in $\mathrm{Set}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem measurableSet_isBoxSpannedAt (Z : Set (ℕ × ℕ)) (ρ n t : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsBoxSpannedAt Z ρ n t ξ₀} := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | IsBoxSpannedAt Z ρ n t ξ₀} = ⋂ x ∈ latticeBox2D n,
      {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t} := by
    ext ξ₀; simp only [Set.mem_ofPred_eq, isBoxSpannedAt_def, Set.mem_iInter]
    exact ⟨fun h x hx ↦ h.symm.subset hx,
      fun h ↦ Set.Subset.antisymm (crossGrowthOn_subset Z ρ _ ξ₀ t) h⟩
  rw [heq]; exact (latticeBox2D n).measurableSet_biInter fun x _ ↦
    (measurableSet_mem x).preimage (measurable_crossGrowthOn Z ρ _ t)

/-- Eventual spanning of $B_n$ is measurable in $\mathrm{Set}(\mathbb{Z} \times \mathbb{Z})$. -/
theorem measurableSet_isBoxSpanned (Z : Set (ℕ × ℕ)) (ρ n : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsBoxSpanned Z ρ n ξ₀} := by
  simp_rw [isBoxSpanned_iff_isBoxSpannedAt_sq]; exact measurableSet_isBoxSpannedAt Z ρ n (n ^ 2)

private lemma measurable_crossPeriodicStep (Z : Set (ℕ × ℕ)) (ρ n : ℕ) :
    Measurable (crossPeriodicStep Z ρ n) := by
  change Measurable fun A ↦ crossPeriodicStep Z ρ n A
  simp_rw [crossPeriodicStep_def, crossPeriodicHorizCount_def, crossPeriodicVertCount_def]
  exact Measurable.of_mem fun x ↦ ((measurable_set_mem x).and measurable_const).or <|
    measurable_const.and <| (MeasurableSet.of_discrete (s := Zᶜ)).mem.comp
      ((measurable_ncard.comp (measurable_const.inter measurable_id)).prodMk
        (measurable_ncard.comp (measurable_const.inter measurable_id)))

theorem measurable_crossGrowthPeriodic (Z : Set (ℕ × ℕ)) (ρ n t : ℕ) :
    Measurable fun ξ₀ : Set (ℤ × ℤ) ↦ crossGrowthPeriodic Z ρ n ξ₀ t := by
  induction t with
  | zero => simp_rw [crossGrowthPeriodic_zero]; exact measurable_id.inter measurable_const
  | succ _ ih =>
    simp_rw [crossGrowthPeriodic_succ]
    exact (measurable_crossPeriodicStep Z ρ n).comp ih

/-- Occupation of $x$ at time $t$ under periodic-boundary growth on $B_n$ is measurable. -/
theorem measurableSet_mem_crossGrowthPeriodic (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (x : ℤ × ℤ) (t : ℕ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowthPeriodic Z ρ n ξ₀ t} :=
  (measurableSet_mem x).preimage (measurable_crossGrowthPeriodic Z ρ n t)

/-- Eventual occupation of $x$ under periodic-boundary growth on $B_n$ is measurable. -/
theorem measurableSet_mem_crossGrowthPeriodicInf (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (x : ℤ × ℤ) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowthPeriodicInf Z ρ n ξ₀} := by
  simp_rw [crossGrowthPeriodicInf_eq]; exact measurableSet_mem_crossGrowthPeriodic Z ρ n x (n ^ 2)

/-- The first hitting time `crossOriginHitTime Z ρ` of the origin is measurable from
$\mathrm{Set}(\mathbb{Z} \times \mathbb{Z})$ to $\mathbb{N}_\infty$. -/
theorem measurable_crossOriginHitTime (Z : Set (ℕ × ℕ)) (ρ : ℕ) :
    Measurable (crossOriginHitTime Z ρ) := by
  rw [ENat.measurable_iff]; intro t; cases t with
  | zero =>
    have heq : crossOriginHitTime Z ρ ⁻¹' {((0 : ℕ) : ℕ∞)} =
        {ξ₀ : Set (ℤ × ℤ) | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ 0} := by
      ext ξ₀; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Nat.cast_zero, ← nonpos_iff_eq_zero]
      exact crossOriginHitTime_le_coe_iff (t := 0)
    rw [heq]; exact measurableSet_mem_crossGrowth Z ρ (0, 0) 0
  | succ k =>
    have heq : crossOriginHitTime Z ρ ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
        {ξ₀ : Set (ℤ × ℤ) | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ (k + 1)} \
          {ξ₀ : Set (ℤ × ℤ) | ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth Z ρ ξ₀ k} := by
      ext ξ₀; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        ← crossOriginHitTime_le_coe_iff]
      refine ⟨fun h ↦ ⟨h.le, by rw [h, Nat.cast_le]; omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      generalize crossOriginHitTime Z ρ ξ₀ = m at h1 h2 ⊢
      cases m using ENat.recTopCoe with
      | top => simp at h1
      | coe a => simp only [Nat.cast_le, Nat.cast_inj] at h1 h2 ⊢; omega
    rw [heq]
    exact (measurableSet_mem_crossGrowth Z ρ (0, 0) (k + 1)).diff
      (measurableSet_mem_crossGrowth Z ρ (0, 0) k)

end InertVoraciousAndMeasurability

end Papers.arxiv_2305_04378
