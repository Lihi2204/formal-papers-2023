module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.Asymptotics
public import Papers.arxiv_2305_04378.CrossDynamics

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Asymmetric Line-Growth Upper Bound: Comparison Dynamics and Core Tools

Deterministic strip-comparison dynamics, exponent definitions, `crossGrowthOn` domination, and
disjoint-finset / product-conditioning probability tools supporting the asymmetric line-growth
upper bound ($2 \le s < r \le \rho$, under standard Lean axioms):

1. **Critical exponent and stopping time**: `asymLineGamma`, `asymUpperEllHat`, and the
   exponent algebra used across the induction.
2. **Two-half-step strip comparison dynamics on $B_n$**: `AsymUpperState`, `asymUpperOccupied`,
   `IsVertLineSaturated`, `IsHorizLineSaturated`, `asymUpperInitVertStep`,
   `asymUpperVertHalfStep`, `asymUpperHorizHalfStep`, `asymUpperHalfState`, `asymUpperStep`,
   `asymUpperVertCount`, `asymUpperHorizCount`, monotonicity, box locality, and domination by
   `crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n)`.
3. **Measurability and probabilistic tools**: box-locality measurability, $1 - (1 - q)^k$
   linear/capped lower bound, disjoint-finset Chernoff and all-miss bounds on `setBer(univ, p)`,
   and one-coordinate conditioning on `Measure.pi`.

## Main declarations

- `Papers.arxiv_2305_04378.asymLineGamma`,
  `Papers.arxiv_2305_04378.asymUpperEllHat`.
- `Papers.arxiv_2305_04378.AsymUpperState`,
  `Papers.arxiv_2305_04378.asymUpperOccupied`,
  `Papers.arxiv_2305_04378.IsVertLineSaturated`,
  `Papers.arxiv_2305_04378.IsHorizLineSaturated`,
  `Papers.arxiv_2305_04378.asymUpperInitVertStep`,
  `Papers.arxiv_2305_04378.asymUpperVertHalfStep`,
  `Papers.arxiv_2305_04378.asymUpperHorizHalfStep`,
  `Papers.arxiv_2305_04378.asymUpperHalfState`,
  `Papers.arxiv_2305_04378.asymUpperStep`,
  `Papers.arxiv_2305_04378.asymUpperVertCount`,
  `Papers.arxiv_2305_04378.asymUpperHorizCount`.
- `Papers.arxiv_2305_04378.asymUpperOccupied_subset_crossGrowthOn`,
  `Papers.arxiv_2305_04378.isBoxSpannedAt_of_asymUpper_full_strip`.
- `Papers.arxiv_2305_04378.setBernoulli_real_sum_indicator_le_half_mean`,
  `Papers.arxiv_2305_04378.setBernoulli_real_all_notMem_le_exp`,
  `Papers.arxiv_2305_04378.pi_measureReal_bad_le_compl_good_add`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- Section 7 (`\label{sec-line-general}`, lines 2002–2067):
  critical exponent $\gamma = (r - 1)s / r$, strip comparison dynamics, $V^{(\ell)}_m$,
  $H^{(\ell)}$, and stopping step $\hat\ell$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset unitInterval

/-! ### 1. Critical exponent and stopping rule -/

section ExponentsAndStopping

/-- Critical power $\gamma = \frac{(r - 1) s}{r}$ for line growth with $2 \le s \le r$. -/
noncomputable def asymLineGamma (r s : ℕ) : ℝ := ((r : ℝ) - 1) * (s : ℝ) / (r : ℝ)

theorem asymLineGamma_def (r s : ℕ) :
    asymLineGamma r s = ((r : ℝ) - 1) * (s : ℝ) / (r : ℝ) := by
  rfl

theorem asymLineGamma_eq_sub {r : ℕ} (hr : r ≠ 0) (s : ℕ) :
    asymLineGamma r s = (s : ℝ) - (s : ℝ) / (r : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [asymLineGamma_def]
  field_simp

theorem asymLineGamma_pos {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) : 0 < asymLineGamma r s := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  rw [asymLineGamma_def]
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Witness that $(\ell r + 1)\varepsilon \ge s / r$ for large $\ell$ when $r > 0, \varepsilon > 0$.
-/
theorem exists_asymUpperEllHat_witness (r s : ℕ) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, (s : ℝ) / (r : ℝ) ≤ ((ℓ : ℝ) * (r : ℝ) + 1) * ε := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hre : 0 < (r : ℝ) * ε := mul_pos hr_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / (r : ℝ) / ((r : ℝ) * ε))
  refine ⟨N, ?_⟩
  have h1 : (s : ℝ) / (r : ℝ) < (N : ℝ) * ((r : ℝ) * ε) := (div_lt_iff₀ hre).mp hN
  linarith

/-- Stopping step $\hat\ell = \min\{\ell : (\ell r + 1) \varepsilon \ge s / r\}$ (and $0$ outside
the domain $r > 0, \varepsilon > 0$). -/
noncomputable def asymUpperEllHat (r s : ℕ) (ε : ℝ) : ℕ :=
  if h : 0 < r ∧ 0 < ε then
    @Nat.find (fun ℓ ↦ (s : ℝ) / (r : ℝ) ≤ ((ℓ : ℝ) * (r : ℝ) + 1) * ε)
      (Classical.decPred _) (exists_asymUpperEllHat_witness r s h.1 h.2)
  else 0

theorem asymUpperEllHat_def (r s : ℕ) (ε : ℝ) :
    asymUpperEllHat r s ε =
      if h : 0 < r ∧ 0 < ε then
        @Nat.find (fun ℓ ↦ (s : ℝ) / (r : ℝ) ≤ ((ℓ : ℝ) * (r : ℝ) + 1) * ε)
          (Classical.decPred _) (exists_asymUpperEllHat_witness r s h.1 h.2)
      else 0 := by
  rfl

theorem le_mul_asymUpperEllHat {r s : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    (s : ℝ) / (r : ℝ) ≤ ((asymUpperEllHat r s ε : ℝ) * (r : ℝ) + 1) * ε := by
  simp only [asymUpperEllHat_def, hr, hε, and_self, ↓reduceDIte]
  exact @Nat.find_spec (fun ℓ ↦ (s : ℝ) / (r : ℝ) ≤ ((ℓ : ℝ) * (r : ℝ) + 1) * ε)
    (Classical.decPred _) (exists_asymUpperEllHat_witness r s hr hε)

theorem lt_of_lt_asymUpperEllHat {r s : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ}
    (hℓ : ℓ < asymUpperEllHat r s ε) :
    ((ℓ : ℝ) * (r : ℝ) + 1) * ε < (s : ℝ) / (r : ℝ) := by
  simp only [asymUpperEllHat_def, hr, hε, and_self, ↓reduceDIte] at hℓ
  exact lt_of_not_ge
    (@Nat.find_min (fun ℓ ↦ (s : ℝ) / (r : ℝ) ≤ ((ℓ : ℝ) * (r : ℝ) + 1) * ε)
      (Classical.decPred _) (exists_asymUpperEllHat_witness r s hr hε) ℓ hℓ)

theorem eps_lt_div_of_two_mul_lt {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ}
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) :
    ε < (s : ℝ) / (r : ℝ) := by
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_nonneg : 0 ≤ (s : ℝ) / (r : ℝ) := by positivity
  have h1 : 2 * (r : ℝ) * ε < 1 := by linarith
  have h2 : ε < 1 / (2 * (r : ℝ)) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h3 : 1 / (2 * (r : ℝ)) < (s : ℝ) / (r : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact h2.trans h3

theorem one_le_asymUpperEllHat {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (hε : 0 < ε)
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) :
    1 ≤ asymUpperEllHat r s ε := by
  have hr_pos : 0 < r := by omega
  by_contra h0
  have heq0 : asymUpperEllHat r s ε = 0 := by omega
  have hspec := le_mul_asymUpperEllHat (s := s) hr_pos hε
  rw [heq0, Nat.cast_zero, zero_mul, zero_add, one_mul] at hspec
  exact not_lt_of_ge hspec (eps_lt_div_of_two_mul_lt hs hsr hε_small)

theorem asymUpper_alphaV2_lt_gamma_add {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (hε : 0 < ε)
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) :
    (s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε < asymLineGamma r s + ε := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hγ := asymLineGamma_eq_sub (show r ≠ 0 by omega) s
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hrε : (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ) := by linarith [mul_pos hr_pos hε]
  linarith

theorem asymUpper_alphaV1_lt_alphaV2 {r s : ℕ} (hsr : s < r) {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ}
    (hℓ : ℓ < asymUpperEllHat r s ε) :
    ((ℓ + 1 : ℕ) : ℝ) * (r : ℝ) * ε < (s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε := by
  have hr_pos : 0 < r := by omega
  have hlt := lt_of_lt_asymUpperEllHat hr_pos hε hℓ
  push_cast
  linarith

theorem asymUpper_alphaH_lt_gamma_add {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (hε : 0 < ε)
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : ℓ ≤ asymUpperEllHat r s ε) :
    (ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1 < asymLineGamma r s + ε := by
  have hr_pos : 0 < r := by omega
  have hlt := lt_of_lt_asymUpperEllHat (s := s) hr_pos hε (by omega : ℓ - 1 < asymUpperEllHat r s ε)
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ1, Nat.cast_one]
  rw [hcast] at hlt
  have hγ := asymLineGamma_eq_sub (show r ≠ 0 by omega) s
  have hr_cast : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hrε : (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ) := by linarith [mul_pos hr_cast hε]
  linarith

theorem asymUpper_alphaH_pos {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (_hℓ1 : 1 ≤ ℓ) :
    0 < (ℓ : ℝ) * (r : ℝ) * ε + ε + (s : ℝ) - (s : ℝ) / (r : ℝ) - 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) * (r : ℝ) * ε := by positivity
  linarith

theorem asymUpper_base_exp_eq {r s : ℕ} (hr : r ≠ 0) (ε : ℝ) (m : ℕ) :
    (asymLineGamma r s + ε) * ((m : ℝ) + 1) - (s : ℝ) * (m : ℝ) =
      (asymLineGamma r s + ε) + (m : ℝ) * (-(s : ℝ) / (r : ℝ) + ε) := by
  rw [asymLineGamma_eq_sub hr s]
  ring

theorem asymUpper_base_exp_le_gamma_add {r s : ℕ} (hs : 2 ≤ s) (hsr : s < r) {ε : ℝ} (_hε : 0 < ε)
    (hε_small : 2 * (r : ℝ) * ε < 1 - (s : ℝ) / (r : ℝ)) (m : ℕ) :
    (asymLineGamma r s + ε) + (m : ℝ) * (-(s : ℝ) / (r : ℝ) + ε) ≤ asymLineGamma r s + ε := by
  have hlt := eps_lt_div_of_two_mul_lt hs hsr hε_small
  have hneg : -(s : ℝ) / (r : ℝ) + ε < 0 := by
    rw [neg_div]
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

theorem asymUpper_base_exp_rSubTwo {r s : ℕ} (hr : 2 ≤ r) (ε : ℝ) :
    (asymLineGamma r s + ε) + ((r - 2 : ℕ) : ℝ) * (-(s : ℝ) / (r : ℝ) + ε) =
      (s : ℝ) / (r : ℝ) + ((r : ℝ) - 1) * ε := by
  have hr0 : r ≠ 0 := by omega
  have hr0' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hsub : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub hr]; norm_num
  rw [asymLineGamma_eq_sub hr0 s, hsub]
  field_simp
  ring

theorem asymUpper_base_exp_rSubOne {r s : ℕ} (hr : 1 ≤ r) (ε : ℝ) :
    (asymLineGamma r s + ε) + ((r - 1 : ℕ) : ℝ) * (-(s : ℝ) / (r : ℝ) + ε) = (r : ℝ) * ε := by
  have hr0 : r ≠ 0 := by omega
  have hr0' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  rw [asymLineGamma_eq_sub hr0 s, hsub]
  field_simp
  ring

end ExponentsAndStopping

/-! ### 2. Strip comparison dynamics on `B_n` and `crossGrowthOn` domination -/

section StripComparisonDynamics

/-- State of the strip comparison dynamics on $B_n$: `vert i` is the number of leftmost occupied
vertical lines in vertical strip $i$, and `horiz j` is the number of bottom-most occupied
horizontal lines in horizontal strip $j$. -/
structure AsymUpperState where
  /-- Number of leftmost occupied vertical lines in vertical strip `i`. -/
  vert : ℕ → ℕ
  /-- Number of bottom-most occupied horizontal lines in horizontal strip `j`. -/
  horiz : ℕ → ℕ

@[ext]
theorem AsymUpperState.ext {st₁ st₂ : AsymUpperState} (hv : st₁.vert = st₂.vert)
    (hh : st₁.horiz = st₂.horiz) : st₁ = st₂ := by
  cases st₁; cases st₂; subst hv hh; rfl

@[simp]
theorem AsymUpperState.vert_mk (v h : ℕ → ℕ) : (AsymUpperState.mk v h).vert = v := by rfl

@[simp]
theorem AsymUpperState.horiz_mk (v h : ℕ → ℕ) : (AsymUpperState.mk v h).horiz = h := by rfl

/-- Componentwise order on `AsymUpperState`. -/
def AsymUpperState.Le (st₁ st₂ : AsymUpperState) : Prop :=
  (∀ i, st₁.vert i ≤ st₂.vert i) ∧ ∀ j, st₁.horiz j ≤ st₂.horiz j

theorem asymUpperState_le_def (st₁ st₂ : AsymUpperState) :
    st₁.Le st₂ ↔ (∀ i, st₁.vert i ≤ st₂.vert i) ∧ ∀ j, st₁.horiz j ≤ st₂.horiz j := by
  rfl

theorem AsymUpperState.Le.refl (st : AsymUpperState) : st.Le st :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

theorem AsymUpperState.Le.trans {st₁ st₂ st₃ : AsymUpperState} (h₁₂ : st₁.Le st₂)
    (h₂₃ : st₂.Le st₃) : st₁.Le st₃ :=
  ⟨fun i ↦ (h₁₂.1 i).trans (h₂₃.1 i), fun j ↦ (h₁₂.2 j).trans (h₂₃.2 j)⟩

/-- Lattice sites in $B_n$ covered by the occupied vertical and horizontal lines of `st`. -/
def asymUpperOccupied (r s n : ℕ) (st : AsymUpperState) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | x ∈ (latticeBox2D n : Set (ℤ × ℤ)) ∧
    ((∃ i < n / r, ∃ a < min (st.vert i) r, x.1 = ((i * r + a : ℕ) : ℤ)) ∨
     (∃ j < n / s, ∃ b < min (st.horiz j) s, x.2 = ((j * s + b : ℕ) : ℤ)))}

theorem asymUpperOccupied_def (r s n : ℕ) (st : AsymUpperState) :
    asymUpperOccupied r s n st =
      {x : ℤ × ℤ | x ∈ (latticeBox2D n : Set (ℤ × ℤ)) ∧
        ((∃ i < n / r, ∃ a < min (st.vert i) r, x.1 = ((i * r + a : ℕ) : ℤ)) ∨
         (∃ j < n / s, ∃ b < min (st.horiz j) s, x.2 = ((j * s + b : ℕ) : ℤ)))} := by
  rfl

theorem asymUpperOccupied_subset_latticeBox2D (r s n : ℕ) (st : AsymUpperState) :
    asymUpperOccupied r s n st ⊆ (latticeBox2D n : Set (ℤ × ℤ)) :=
  fun _ hx ↦ hx.1

theorem asymUpperOccupied_mono {r s n : ℕ} {st₁ st₂ : AsymUpperState} (hle : st₁.Le st₂) :
    asymUpperOccupied r s n st₁ ⊆ asymUpperOccupied r s n st₂ := by
  rintro x ⟨hxB, hxV | hxH⟩
  · refine ⟨hxB, Or.inl ?_⟩
    obtain ⟨i, hi, a, ha, hxa⟩ := hxV
    exact ⟨i, hi, a, lt_of_lt_of_le ha (min_le_min (hle.1 i) le_rfl), hxa⟩
  · refine ⟨hxB, Or.inr ?_⟩
    obtain ⟨j, hj, b, hb, hxb⟩ := hxH
    exact ⟨j, hj, b, lt_of_lt_of_le hb (min_le_min (hle.2 j) le_rfl), hxb⟩

/-- A vertical line $x_1$ is saturated in `A` if it contains all $s$ sites of some horizontal
strip $j < \lfloor n / s \rfloor$. -/
def IsVertLineSaturated (s n : ℕ) (x₁ : ℤ) (A : Set (ℤ × ℤ)) : Prop :=
  ∃ j < n / s, ∀ b < s, (x₁, ((j * s + b : ℕ) : ℤ)) ∈ A

theorem isVertLineSaturated_def (s n : ℕ) (x₁ : ℤ) (A : Set (ℤ × ℤ)) :
    IsVertLineSaturated s n x₁ A ↔
      ∃ j < n / s, ∀ b < s, (x₁, ((j * s + b : ℕ) : ℤ)) ∈ A := by
  rfl

theorem isVertLineSaturated_mono {s n : ℕ} {x₁ : ℤ} {A B : Set (ℤ × ℤ)} (hAB : A ⊆ B)
    (h : IsVertLineSaturated s n x₁ A) : IsVertLineSaturated s n x₁ B :=
  let ⟨j, hj, hb⟩ := h
  ⟨j, hj, fun b hlt ↦ hAB (hb b hlt)⟩

theorem isVertLineSaturated_dependsOn_box {s n : ℕ} {x₁ : ℤ} (hx0 : 0 ≤ x₁)
    (hxn : x₁ < (n : ℤ)) (A : Set (ℤ × ℤ)) :
    IsVertLineSaturated s n x₁ A ↔
      IsVertLineSaturated s n x₁ (A ∩ (latticeBox2D n : Set (ℤ × ℤ))) := by
  refine ⟨fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ ⟨hb b hlt, ?_⟩⟩,
    fun ⟨j, hj, hb⟩ ↦ ⟨j, hj, fun b hlt ↦ (hb b hlt).1⟩⟩
  have hmul : (j + 1) * s ≤ n := (Nat.mul_le_mul_right s hj).trans (Nat.div_mul_le_self n s)
  have hlt_n : j * s + b < n := by nlinarith
  rw [Finset.mem_coe, mem_latticeBox2D]
  exact ⟨⟨hx0, hxn⟩, Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt_n⟩

/-- A horizontal line $y_0$ is saturated in `A` if it contains all $r$ sites of some vertical
strip $i < \lfloor n / r \rfloor$. -/
def IsHorizLineSaturated (r n : ℕ) (y₀ : ℤ) (A : Set (ℤ × ℤ)) : Prop :=
  ∃ i < n / r, ∀ a < r, (((i * r + a : ℕ) : ℤ), y₀) ∈ A

theorem isHorizLineSaturated_def (r n : ℕ) (y₀ : ℤ) (A : Set (ℤ × ℤ)) :
    IsHorizLineSaturated r n y₀ A ↔
      ∃ i < n / r, ∀ a < r, (((i * r + a : ℕ) : ℤ), y₀) ∈ A := by
  rfl

theorem isHorizLineSaturated_mono {r n : ℕ} {y₀ : ℤ} {A B : Set (ℤ × ℤ)} (hAB : A ⊆ B)
    (h : IsHorizLineSaturated r n y₀ A) : IsHorizLineSaturated r n y₀ B :=
  let ⟨i, hi, ha⟩ := h
  ⟨i, hi, fun a hlt ↦ hAB (ha a hlt)⟩

theorem isHorizLineSaturated_dependsOn_box {r n : ℕ} {y₀ : ℤ} (hy0 : 0 ≤ y₀)
    (hyn : y₀ < (n : ℤ)) (A : Set (ℤ × ℤ)) :
    IsHorizLineSaturated r n y₀ A ↔
      IsHorizLineSaturated r n y₀ (A ∩ (latticeBox2D n : Set (ℤ × ℤ))) := by
  refine ⟨fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, fun a hlt ↦ ⟨ha a hlt, ?_⟩⟩,
    fun ⟨i, hi, ha⟩ ↦ ⟨i, hi, fun a hlt ↦ (ha a hlt).1⟩⟩
  have hmul : (i + 1) * r ≤ n := (Nat.mul_le_mul_right r hi).trans (Nat.div_mul_le_self n r)
  have hlt_n : i * r + a < n := by nlinarith
  rw [Finset.mem_coe, mem_latticeBox2D]
  exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlt_n⟩, hy0, hyn⟩

/-- First half-step at $\ell = 1$: in every vertical strip $i < \lfloor n / r \rfloor$, occupy
the maximal contiguous prefix of saturated vertical lines from the left. -/
noncomputable def asymUpperInitVertStep (r s n : ℕ) (S : Set (ℤ × ℤ)) : AsymUpperState :=
  { vert := fun i ↦ if i < n / r then
      @Nat.find (fun a ↦ ¬ (a < r ∧ IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S))
        (Classical.decPred _) ⟨r, fun h ↦ absurd h.1 (not_lt_of_ge le_rfl)⟩
      else 0
    horiz := fun _ ↦ 0 }

theorem asymUpperInitVertStep_horiz (r s n : ℕ) (S : Set (ℤ × ℤ)) :
    (asymUpperInitVertStep r s n S).horiz = fun _ ↦ 0 := by
  rfl

theorem asymUpperInitVertStep_vert_le (r s n : ℕ) (S : Set (ℤ × ℤ)) (i : ℕ) :
    (asymUpperInitVertStep r s n S).vert i ≤ r := by
  dsimp only [asymUpperInitVertStep]
  split_ifs with hi
  · exact @Nat.find_min' _ (Classical.decPred _) _ r (fun h ↦ absurd h.1 (not_lt_of_ge le_rfl))
  · exact Nat.zero_le r

theorem asymUpperInitVertStep_vert_eq_zero_of_ge {r s n : ℕ} (S : Set (ℤ × ℤ)) {i : ℕ}
    (hi : n / r ≤ i) : (asymUpperInitVertStep r s n S).vert i = 0 := by
  dsimp only [asymUpperInitVertStep]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hi)]

theorem le_asymUpperInitVertStep_vert_iff {r s n : ℕ} (S : Set (ℤ × ℤ)) {i : ℕ}
    (hi : i < n / r) {m : ℕ} (hm : m ≤ r) :
    m ≤ (asymUpperInitVertStep r s n S).vert i ↔
      ∀ a < m, IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S := by
  dsimp only [asymUpperInitVertStep]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  let P : ℕ → Prop := fun a ↦ ¬ (a < r ∧ IsVertLineSaturated s n ((i * r + a : ℕ) : ℤ) S)
  have hex : ∃ a, P a := ⟨r, fun h ↦ absurd h.1 (not_lt_of_ge le_rfl)⟩
  refine ⟨fun hle a ha ↦ ?_, fun ha ↦ ?_⟩
  · have hmin := @Nat.find_min P (Classical.decPred _) hex a (lt_of_lt_of_le ha hle)
    rw [not_not] at hmin
    exact hmin.2
  · by_contra hlt
    have hlt' : @Nat.find P (Classical.decPred _) hex < m := not_le.mp hlt
    have hspec := @Nat.find_spec P (Classical.decPred _) hex
    exact hspec ⟨lt_of_lt_of_le hlt' hm, ha _ hlt'⟩

theorem asymUpperInitVertStep_mono {r s n : ℕ} {S₁ S₂ : Set (ℤ × ℤ)} (h : S₁ ⊆ S₂) :
    (asymUpperInitVertStep r s n S₁).Le (asymUpperInitVertStep r s n S₂) := by
  refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
  by_cases hi : i < n / r
  · rw [le_asymUpperInitVertStep_vert_iff S₂ hi (asymUpperInitVertStep_vert_le r s n S₁ i)]
    intro a ha
    exact isVertLineSaturated_mono h
      (((le_asymUpperInitVertStep_vert_iff S₁ hi
        (asymUpperInitVertStep_vert_le r s n S₁ i)).mp le_rfl) a ha)
  · rw [asymUpperInitVertStep_vert_eq_zero_of_ge S₁ (not_lt.mp hi),
      asymUpperInitVertStep_vert_eq_zero_of_ge S₂ (not_lt.mp hi)]

theorem asymUpperInitVertStep_dependsOn_box (r s n : ℕ) (S : Set (ℤ × ℤ)) :
    asymUpperInitVertStep r s n S =
      asymUpperInitVertStep r s n (S ∩ (latticeBox2D n : Set (ℤ × ℤ))) := by
  ext i
  · by_cases hi : i < n / r
    · apply le_antisymm
      · rw [le_asymUpperInitVertStep_vert_iff _ hi (asymUpperInitVertStep_vert_le r s n S i)]
        intro a ha
        have hsat := ((le_asymUpperInitVertStep_vert_iff S hi
          (asymUpperInitVertStep_vert_le r s n S i)).mp le_rfl) a ha
        have hlt_r : a < r :=
          lt_of_lt_of_le ha (asymUpperInitVertStep_vert_le r s n S i)
        have hmul : (i + 1) * r ≤ n := (Nat.mul_le_mul_right r hi).trans (Nat.div_mul_le_self n r)
        have hxn : ((i * r + a : ℕ) : ℤ) < (n : ℤ) := by
          exact_mod_cast (by nlinarith : i * r + a < n)
        exact (isVertLineSaturated_dependsOn_box (Int.natCast_nonneg _) hxn S).mp hsat
      · exact (asymUpperInitVertStep_mono Set.inter_subset_left).1 i
    · rw [asymUpperInitVertStep_vert_eq_zero_of_ge _ (not_lt.mp hi),
        asymUpperInitVertStep_vert_eq_zero_of_ge _ (not_lt.mp hi)]
  · rfl

/-- First half-step for $\ell \ge 2$ (and final vertical half-steps): in each vertical strip
$i < \lfloor n / r \rfloor$, occupy its leftmost unoccupied vertical line if saturated in
`asymUpperOccupied r s n st ∪ S`. -/
noncomputable def asymUpperVertHalfStep (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    AsymUpperState :=
  { vert := fun i ↦ @ite _ (i < n / r ∧ st.vert i < r ∧
      IsVertLineSaturated s n ((i * r + st.vert i : ℕ) : ℤ) (asymUpperOccupied r s n st ∪ S))
      (Classical.propDecidable _) (st.vert i + 1) (st.vert i)
    horiz := st.horiz }

@[simp]
theorem asymUpperVertHalfStep_horiz (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    (asymUpperVertHalfStep r s n S st).horiz = st.horiz := by
  rfl

theorem asymUpperVertHalfStep_vert_apply (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState)
    (i : ℕ) :
    (asymUpperVertHalfStep r s n S st).vert i =
      @ite _ (i < n / r ∧ st.vert i < r ∧
        IsVertLineSaturated s n ((i * r + st.vert i : ℕ) : ℤ) (asymUpperOccupied r s n st ∪ S))
        (Classical.propDecidable _) (st.vert i + 1) (st.vert i) := by
  rfl

theorem asymUpperVertHalfStep_le_self (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    st.Le (asymUpperVertHalfStep r s n S st) := by
  refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
  rw [asymUpperVertHalfStep_vert_apply]
  split_ifs <;> omega

theorem asymUpperVertHalfStep_vert_le {r s n : ℕ} (S : Set (ℤ × ℤ)) {st : AsymUpperState}
    (hst : ∀ i, st.vert i ≤ r) (i : ℕ) :
    (asymUpperVertHalfStep r s n S st).vert i ≤ r := by
  rw [asymUpperVertHalfStep_vert_apply]
  split_ifs with h
  · exact h.2.1
  · exact hst i

theorem asymUpperVertHalfStep_mono {r s n : ℕ} {S₁ S₂ : Set (ℤ × ℤ)}
    {st₁ st₂ : AsymUpperState} (hS : S₁ ⊆ S₂) (hst : st₁.Le st₂) :
    (asymUpperVertHalfStep r s n S₁ st₁).Le (asymUpperVertHalfStep r s n S₂ st₂) := by
  refine ⟨fun i ↦ ?_, hst.2⟩
  rw [asymUpperVertHalfStep_vert_apply, asymUpperVertHalfStep_vert_apply]
  rcases Nat.lt_or_eq_of_le (hst.1 i) with hlt | heq
  · split_ifs <;> omega
  · rw [heq]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exfalso
      exact h₂ ⟨h₁.1, h₁.2.1, isVertLineSaturated_mono
        (Set.union_subset_union (asymUpperOccupied_mono hst) hS) h₁.2.2⟩
    · omega
    · exact le_rfl

theorem asymUpperVertHalfStep_dependsOn_box (r s n : ℕ) (S : Set (ℤ × ℤ))
    (st : AsymUpperState) :
    asymUpperVertHalfStep r s n S st =
      asymUpperVertHalfStep r s n (S ∩ (latticeBox2D n : Set (ℤ × ℤ))) st := by
  ext i
  · rw [asymUpperVertHalfStep_vert_apply, asymUpperVertHalfStep_vert_apply]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exfalso
      apply h₂
      refine ⟨h₁.1, h₁.2.1, ?_⟩
      have hmul : (i + 1) * r ≤ n :=
        (Nat.mul_le_mul_right r h₁.1).trans (Nat.div_mul_le_self n r)
      have hxn : ((i * r + st.vert i : ℕ) : ℤ) < (n : ℤ) := by
        have hv : st.vert i < r := h₁.2.1
        exact_mod_cast (by nlinarith : i * r + st.vert i < n)
      have hbox := (isVertLineSaturated_dependsOn_box (Int.natCast_nonneg _) hxn _).mp h₁.2.2
      rwa [Set.union_inter_distrib_right,
        Set.inter_eq_left.mpr (asymUpperOccupied_subset_latticeBox2D r s n st)] at hbox
    · exfalso
      exact h₁ ⟨h₃.1, h₃.2.1, isVertLineSaturated_mono
        (Set.union_subset_union_right _ Set.inter_subset_left) h₃.2.2⟩
    · rfl
  · rfl

/-- Second half-step for any $\ell \ge 1$: in each horizontal strip $j < \lfloor n / s \rfloor$,
occupy its bottom-most unoccupied horizontal line if saturated in
`asymUpperOccupied r s n st ∪ S`. -/
noncomputable def asymUpperHorizHalfStep (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    AsymUpperState :=
  { vert := st.vert
    horiz := fun j ↦ @ite _ (j < n / s ∧ st.horiz j < s ∧
      IsHorizLineSaturated r n ((j * s + st.horiz j : ℕ) : ℤ) (asymUpperOccupied r s n st ∪ S))
      (Classical.propDecidable _) (st.horiz j + 1) (st.horiz j) }

@[simp]
theorem asymUpperHorizHalfStep_vert (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    (asymUpperHorizHalfStep r s n S st).vert = st.vert := by
  rfl

theorem asymUpperHorizHalfStep_horiz_apply (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState)
    (j : ℕ) :
    (asymUpperHorizHalfStep r s n S st).horiz j =
      @ite _ (j < n / s ∧ st.horiz j < s ∧
        IsHorizLineSaturated r n ((j * s + st.horiz j : ℕ) : ℤ) (asymUpperOccupied r s n st ∪ S))
        (Classical.propDecidable _) (st.horiz j + 1) (st.horiz j) := by
  rfl

theorem asymUpperHorizHalfStep_le_self (r s n : ℕ) (S : Set (ℤ × ℤ)) (st : AsymUpperState) :
    st.Le (asymUpperHorizHalfStep r s n S st) := by
  refine ⟨fun _ ↦ le_rfl, fun j ↦ ?_⟩
  rw [asymUpperHorizHalfStep_horiz_apply]
  split_ifs <;> omega

theorem asymUpperHorizHalfStep_horiz_le {r s n : ℕ} (S : Set (ℤ × ℤ)) {st : AsymUpperState}
    (hst : ∀ j, st.horiz j ≤ s) (j : ℕ) :
    (asymUpperHorizHalfStep r s n S st).horiz j ≤ s := by
  rw [asymUpperHorizHalfStep_horiz_apply]
  split_ifs with h
  · exact h.2.1
  · exact hst j

theorem asymUpperHorizHalfStep_mono {r s n : ℕ} {S₁ S₂ : Set (ℤ × ℤ)}
    {st₁ st₂ : AsymUpperState} (hS : S₁ ⊆ S₂) (hst : st₁.Le st₂) :
    (asymUpperHorizHalfStep r s n S₁ st₁).Le (asymUpperHorizHalfStep r s n S₂ st₂) := by
  refine ⟨hst.1, fun j ↦ ?_⟩
  rw [asymUpperHorizHalfStep_horiz_apply, asymUpperHorizHalfStep_horiz_apply]
  rcases Nat.lt_or_eq_of_le (hst.2 j) with hlt | heq
  · split_ifs <;> omega
  · rw [heq]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exfalso
      exact h₂ ⟨h₁.1, h₁.2.1, isHorizLineSaturated_mono
        (Set.union_subset_union (asymUpperOccupied_mono hst) hS) h₁.2.2⟩
    · omega
    · exact le_rfl

theorem asymUpperHorizHalfStep_dependsOn_box (r s n : ℕ) (S : Set (ℤ × ℤ))
    (st : AsymUpperState) :
    asymUpperHorizHalfStep r s n S st =
      asymUpperHorizHalfStep r s n (S ∩ (latticeBox2D n : Set (ℤ × ℤ))) st := by
  ext j
  · rfl
  · rw [asymUpperHorizHalfStep_horiz_apply, asymUpperHorizHalfStep_horiz_apply]
    split_ifs with h₁ h₂ h₃
    · rfl
    · exfalso
      apply h₂
      refine ⟨h₁.1, h₁.2.1, ?_⟩
      have hmul : (j + 1) * s ≤ n :=
        (Nat.mul_le_mul_right s h₁.1).trans (Nat.div_mul_le_self n s)
      have hyn : ((j * s + st.horiz j : ℕ) : ℤ) < (n : ℤ) := by
        have hh : st.horiz j < s := h₁.2.1
        exact_mod_cast (by nlinarith : j * s + st.horiz j < n)
      have hbox := (isHorizLineSaturated_dependsOn_box (Int.natCast_nonneg _) hyn _).mp h₁.2.2
      rwa [Set.union_inter_distrib_right,
        Set.inter_eq_left.mpr (asymUpperOccupied_subset_latticeBox2D r s n st)] at hbox
    · exfalso
      exact h₁ ⟨h₃.1, h₃.2.1, isHorizLineSaturated_mono
        (Set.union_subset_union_right _ Set.inter_subset_left) h₃.2.2⟩
    · rfl

/-- Half-step state evolution consuming a sequence of layers `S : ℕ → Set (ℤ × ℤ)`:
- $t = 0$: empty state,
- $t = 1$: $\ell = 1$ initial vertical half-step using `S 0`,
- $t \mapsto t + 1$ ($t \ge 1$): horizontal half-step using `S t` when $t$ is odd, vertical
  half-step using `S t` when $t$ is even. -/
noncomputable def asymUpperHalfState (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) : ℕ → AsymUpperState
  | 0 => { vert := fun _ ↦ 0, horiz := fun _ ↦ 0 }
  | 1 => asymUpperInitVertStep r s n (S 0)
  | t + 2 =>
    if (t + 1) % 2 = 1 then
      asymUpperHorizHalfStep r s n (S (t + 1)) (asymUpperHalfState r s n S (t + 1))
    else
      asymUpperVertHalfStep r s n (S (t + 1)) (asymUpperHalfState r s n S (t + 1))

@[simp]
theorem asymUpperHalfState_zero (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) :
    asymUpperHalfState r s n S 0 = { vert := fun _ ↦ 0, horiz := fun _ ↦ 0 } := by
  rfl

@[simp]
theorem asymUpperHalfState_one (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) :
    asymUpperHalfState r s n S 1 = asymUpperInitVertStep r s n (S 0) := by
  rfl

theorem asymUpperHalfState_two_mul_of_pos (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    asymUpperHalfState r s n S (2 * ℓ) =
      asymUpperHorizHalfStep r s n (S (2 * ℓ - 1)) (asymUpperHalfState r s n S (2 * ℓ - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [show 2 * (k + 1) = (2 * k) + 2 from by ring]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [asymUpperHalfState, hmod]

theorem asymUpperHalfState_two_mul_add_one_of_pos (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    asymUpperHalfState r s n S (2 * ℓ + 1) =
      asymUpperVertHalfStep r s n (S (2 * ℓ)) (asymUpperHalfState r s n S (2 * ℓ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hk : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [hk]
  have hmod : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
  dsimp only [asymUpperHalfState]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hmod

theorem asymUpperHalfState_vert_le (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) (t i : ℕ) :
    (asymUpperHalfState r s n S t).vert i ≤ r := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => exact asymUpperInitVertStep_vert_le r s n (S 0) i
    | succ t =>
      dsimp only [asymUpperHalfState]
      split_ifs
      · exact ih i
      · exact asymUpperVertHalfStep_vert_le (S (t + 1)) ih i

theorem asymUpperHalfState_horiz_le (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) (t j : ℕ) :
    (asymUpperHalfState r s n S t).horiz j ≤ s := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => rw [asymUpperHalfState_one, asymUpperInitVertStep_horiz]; exact Nat.zero_le s
    | succ t =>
      dsimp only [asymUpperHalfState]
      split_ifs
      · exact asymUpperHorizHalfStep_horiz_le (S (t + 1)) ih j
      · exact ih j

theorem asymUpperHalfState_mono_time (r s n : ℕ) (S : ℕ → Set (ℤ × ℤ)) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : (asymUpperHalfState r s n S t₁).Le (asymUpperHalfState r s n S t₂) := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.le_zero.mp h
    exact AsymUpperState.Le.refl _
  | succ t₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact AsymUpperState.Le.refl _
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      cases t₂ with
      | zero => exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩
      | succ t₂ =>
        dsimp only [asymUpperHalfState]
        split_ifs
        · exact asymUpperHorizHalfStep_le_self r s n (S (t₂ + 1)) _
        · exact asymUpperVertHalfStep_le_self r s n (S (t₂ + 1)) _

theorem asymUpperHalfState_mono_layers {r s n : ℕ} {S₁ S₂ : ℕ → Set (ℤ × ℤ)}
    (h : ∀ t, S₁ t ⊆ S₂ t) (t : ℕ) :
    (asymUpperHalfState r s n S₁ t).Le (asymUpperHalfState r s n S₂ t) := by
  induction t with
  | zero => exact AsymUpperState.Le.refl _
  | succ t ih =>
    cases t with
    | zero => exact asymUpperInitVertStep_mono (h 0)
    | succ t =>
      dsimp only [asymUpperHalfState]
      split_ifs
      · exact asymUpperHorizHalfStep_mono (h (t + 1)) ih
      · exact asymUpperVertHalfStep_mono (h (t + 1)) ih

theorem asymUpperHalfState_congr_box {r s n : ℕ} {S₁ S₂ : ℕ → Set (ℤ × ℤ)} (t : ℕ)
    (h : ∀ k < t, S₁ k ∩ (latticeBox2D n : Set (ℤ × ℤ)) =
      S₂ k ∩ (latticeBox2D n : Set (ℤ × ℤ))) :
    asymUpperHalfState r s n S₁ t = asymUpperHalfState r s n S₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases t with
    | zero =>
      dsimp only [asymUpperHalfState]
      rw [asymUpperInitVertStep_dependsOn_box, h 0 zero_lt_one,
        ← asymUpperInitVertStep_dependsOn_box]
    | succ t =>
      have hprev := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
      dsimp only [asymUpperHalfState]
      split_ifs
      · rw [hprev, asymUpperHorizHalfStep_dependsOn_box, h (t + 1) (Nat.lt_succ_self _),
          ← asymUpperHorizHalfStep_dependsOn_box]
      · rw [hprev, asymUpperVertHalfStep_dependsOn_box, h (t + 1) (Nat.lt_succ_self _),
          ← asymUpperVertHalfStep_dependsOn_box]

/-- State of the comparison process after $\ell$ full steps on $B_n$ starting from $\xi_0$. -/
noncomputable def asymUpperStep (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) : AsymUpperState :=
  asymUpperHalfState r s n (fun _ ↦ ξ₀) (2 * ℓ)

theorem asymUpperStep_def (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperStep r s n ξ₀ ℓ = asymUpperHalfState r s n (fun _ ↦ ξ₀) (2 * ℓ) := by
  rfl

theorem asymUpperStep_mono {r s n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (ℓ : ℕ) :
    (asymUpperStep r s n ξ₀ ℓ).Le (asymUpperStep r s n ξ₀' ℓ) :=
  asymUpperHalfState_mono_layers (fun _ ↦ h) (2 * ℓ)

theorem asymUpperStep_dependsOn_box (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperStep r s n ξ₀ ℓ =
      asymUpperStep r s n (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ℓ :=
  asymUpperHalfState_congr_box (2 * ℓ) fun _ _ ↦ by
    rw [Set.inter_assoc, Set.inter_self]

/-- Number $V^{(\ell)}_m$ of vertical strips in $B_n$ with at least $m$ occupied lines after step
$\ell$. -/
noncomputable def asymUpperVertCount (r s n m : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) : ℕ :=
  ((Finset.range (n / r)).filter fun i ↦ m ≤ (asymUpperStep r s n ξ₀ ℓ).vert i).card

theorem asymUpperVertCount_def (r s n m : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperVertCount r s n m ξ₀ ℓ =
      ((Finset.range (n / r)).filter fun i ↦ m ≤ (asymUpperStep r s n ξ₀ ℓ).vert i).card := by
  rfl

theorem asymUpperVertCount_mono {r s n m : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (ℓ : ℕ) :
    asymUpperVertCount r s n m ξ₀ ℓ ≤ asymUpperVertCount r s n m ξ₀' ℓ := by
  rw [asymUpperVertCount_def, asymUpperVertCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi.1, hi.2.trans ((asymUpperStep_mono h ℓ).1 i)⟩

theorem asymUpperVertCount_dependsOn_box (r s n m : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperVertCount r s n m ξ₀ ℓ =
      asymUpperVertCount r s n m (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ℓ := by
  rw [asymUpperVertCount_def, asymUpperVertCount_def, ← asymUpperStep_dependsOn_box]

/-- Number $H^{(\ell)}$ of occupied horizontal lines in $B_n$ after step $\ell$. -/
noncomputable def asymUpperHorizCount (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / s), (asymUpperStep r s n ξ₀ ℓ).horiz j

theorem asymUpperHorizCount_def (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperHorizCount r s n ξ₀ ℓ =
      ∑ j ∈ Finset.range (n / s), (asymUpperStep r s n ξ₀ ℓ).horiz j := by
  rfl

theorem asymUpperHorizCount_mono {r s n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (ℓ : ℕ) :
    asymUpperHorizCount r s n ξ₀ ℓ ≤ asymUpperHorizCount r s n ξ₀' ℓ := by
  rw [asymUpperHorizCount_def, asymUpperHorizCount_def]
  exact Finset.sum_le_sum fun j _ ↦ (asymUpperStep_mono h ℓ).2 j

theorem asymUpperHorizCount_dependsOn_box (r s n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (ℓ : ℕ) :
    asymUpperHorizCount r s n ξ₀ ℓ =
      asymUpperHorizCount r s n (ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))) ℓ := by
  rw [asymUpperHorizCount_def, asymUpperHorizCount_def, ← asymUpperStep_dependsOn_box]

private lemma crossGrowthOn_lineGrowthZeroSet_vert_line {r s ρ n T₀ j : ℕ} {x₁ : ℤ}
    {ξ₀ : Set (ℤ × ℤ)} (hs : 1 ≤ s) (hsρ : s ≤ ρ) (hx0 : 0 ≤ x₁) (hxn : x₁ < (n : ℤ))
    (hj : j < n / s)
    (hsat : ∀ b < s, (x₁, ((j * s + b : ℕ) : ℤ)) ∈
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀) :
    ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) →
      (x₁, y) ∈ crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀
        (T₀ + n) := by
  let A : ℕ → Set (ℤ × ℤ) := fun d ↦
    crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (T₀ + d)
  have hmul : (j + 1) * s ≤ n := (Nat.mul_le_mul_right s hj).trans (Nat.div_mul_le_self n s)
  have hj_mul : ((j * s + s : ℕ) : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast (by nlinarith : j * s + s ≤ n)
  have hdist : ∀ d : ℕ, ∀ y : ℤ, 0 ≤ y → y < (n : ℤ) →
      y - (((j + 1) * s - 1 : ℕ) : ℤ) ≤ (d : ℤ) → ((j * s : ℕ) : ℤ) - y ≤ (d : ℤ) →
      (x₁, y) ∈ A d := by
    intro d
    induction d with
    | zero =>
      intro y hy0 hyn hy_up hy_dn
      have hy_ge : ((j * s : ℕ) : ℤ) ≤ y := by omega
      have hy_lt : y < ((j * s + s : ℕ) : ℤ) := by
        have hsub : (((j + 1) * s - 1 : ℕ) : ℤ) = ((j * s + s : ℕ) : ℤ) - 1 := by
          have : 1 ≤ (j + 1) * s := by nlinarith
          have : (j + 1) * s = j * s + s := by ring
          omega
        omega
      have hb_nat : (y - ((j * s : ℕ) : ℤ)).toNat < s := by omega
      have hyeq : ((j * s + (y - ((j * s : ℕ) : ℤ)).toNat : ℕ) : ℤ) = y := by omega
      have hpt : (x₁, ((j * s + (y - ((j * s : ℕ) : ℤ)).toNat : ℕ) : ℤ)) = (x₁, y) := by
        ext <;> [rfl; exact hyeq]
      exact hpt ▸ hsat _ hb_nat
    | succ d ih =>
      intro y hy0 hyn hy_up hy_dn
      by_cases hy_in : ((j * s : ℕ) : ℤ) ≤ y ∧ y < ((j * s + s : ℕ) : ℤ)
      · have hb_nat : (y - ((j * s : ℕ) : ℤ)).toNat < s := by omega
        have hyeq : ((j * s + (y - ((j * s : ℕ) : ℤ)).toNat : ℕ) : ℤ) = y := by omega
        have hpt : (x₁, ((j * s + (y - ((j * s : ℕ) : ℤ)).toNat : ℕ) : ℤ)) = (x₁, y) := by
          ext <;> [rfl; exact hyeq]
        exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ (d + 1)) (hpt ▸ hsat _ hb_nat)
      · have hyB : (x₁, y) ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
          Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)
        have hstep : A (d + 1) =
            crossStep (lineGrowthZeroSet r s) ρ (A d) ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by
          simp only [A, ← Nat.add_assoc, crossGrowthOn_succ]
        rw [hstep]
        refine ⟨mem_crossStep.mpr (Or.inr fun hmem ↦ ?_), hyB⟩
        rw [mem_lineGrowthZeroSet] at hmem
        have hlt : ¬ (crossVertCount ρ (x₁, y) (A d) < s) := by
          rw [not_lt, crossVertCount_def]
          rcases le_or_gt ((j * s + s : ℕ) : ℤ) y with hge | hlt_top
          · rw [Nat.cast_add] at hge
            let F : Finset (ℤ × ℤ) := (Finset.range s).image fun k : ℕ ↦ (x₁, y - 1 - (k : ℤ))
            have hFsub : (F : Set (ℤ × ℤ)) ⊆
                (crossVertNhd ρ (x₁, y) : Set (ℤ × ℤ)) ∩ A d := by
              intro z hz
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk
              have h1 : (((j + 1) * s - 1 : ℕ) : ℤ) = ((j * s : ℕ) : ℤ) + (s : ℤ) - 1 := by
                have : 1 ≤ (j + 1) * s := by nlinarith
                have : (j + 1) * s = j * s + s := by ring
                omega
              refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
                ih (y - 1 - (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; constructor <;> omega
            have hFcard : #F = s := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h with _ h2; omega),
                Finset.card_range]
            have hc := Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFcard] at hc
          · have hy_lt_js : y < ((j * s : ℕ) : ℤ) := by omega
            rw [Nat.cast_add] at hj_mul
            let F : Finset (ℤ × ℤ) := (Finset.range s).image fun k : ℕ ↦ (x₁, y + 1 + (k : ℤ))
            have hFsub : (F : Set (ℤ × ℤ)) ⊆
                (crossVertNhd ρ (x₁, y) : Set (ℤ × ℤ)) ∩ A d := by
              intro z hz
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk
              have h1 : (((j + 1) * s - 1 : ℕ) : ℤ) = ((j * s : ℕ) : ℤ) + (s : ℤ) - 1 := by
                have : 1 ≤ (j + 1) * s := by nlinarith
                have : (j + 1) * s = j * s + s := by ring
                omega
              refine ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, ?_⟩),
                ih (y + 1 + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; constructor <;> omega
            have hFcard : #F = s := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h with _ h2; omega),
                Finset.card_range]
            have hc := Set.ncard_le_ncard hFsub ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFcard] at hc
        exact hlt hmem.2
  intro y hy0 hyn
  exact hdist n y hy0 hyn (by omega) (by push_cast at hj_mul; omega)

private lemma crossGrowthOn_lineGrowthZeroSet_horiz_line {r s ρ n T₀ i : ℕ} {y₀ : ℤ}
    {ξ₀ : Set (ℤ × ℤ)} (hr : 1 ≤ r) (hrρ : r ≤ ρ) (hy0 : 0 ≤ y₀) (hyn : y₀ < (n : ℤ))
    (hi : i < n / r)
    (hsat : ∀ a < r, (((i * r + a : ℕ) : ℤ), y₀) ∈
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀) :
    ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) →
      (x, y₀) ∈ crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀
        (T₀ + n) := by
  let A : ℕ → Set (ℤ × ℤ) := fun d ↦
    crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (T₀ + d)
  have hmul : (i + 1) * r ≤ n := (Nat.mul_le_mul_right r hi).trans (Nat.div_mul_le_self n r)
  have hi_mul : ((i * r + r : ℕ) : ℤ) ≤ (n : ℤ) := by
    exact_mod_cast (by nlinarith : i * r + r ≤ n)
  have hdist : ∀ d : ℕ, ∀ x : ℤ, 0 ≤ x → x < (n : ℤ) →
      x - (((i + 1) * r - 1 : ℕ) : ℤ) ≤ (d : ℤ) → ((i * r : ℕ) : ℤ) - x ≤ (d : ℤ) →
      (x, y₀) ∈ A d := by
    intro d
    induction d with
    | zero =>
      intro x hx0 hxn hx_up hx_dn
      have hx_ge : ((i * r : ℕ) : ℤ) ≤ x := by omega
      have hx_lt : x < ((i * r + r : ℕ) : ℤ) := by
        have hsub : (((i + 1) * r - 1 : ℕ) : ℤ) = ((i * r + r : ℕ) : ℤ) - 1 := by
          have : 1 ≤ (i + 1) * r := by nlinarith
          have : (i + 1) * r = i * r + r := by ring
          omega
        omega
      have ha_nat : (x - ((i * r : ℕ) : ℤ)).toNat < r := by omega
      have hxeq : ((i * r + (x - ((i * r : ℕ) : ℤ)).toNat : ℕ) : ℤ) = x := by omega
      have hpt : (((i * r + (x - ((i * r : ℕ) : ℤ)).toNat : ℕ) : ℤ), y₀) = (x, y₀) := by
        ext <;> [exact hxeq; rfl]
      exact hpt ▸ hsat _ ha_nat
    | succ d ih =>
      intro x hx0 hxn hx_up hx_dn
      by_cases hx_in : ((i * r : ℕ) : ℤ) ≤ x ∧ x < ((i * r + r : ℕ) : ℤ)
      · have ha_nat : (x - ((i * r : ℕ) : ℤ)).toNat < r := by omega
        have hxeq : ((i * r + (x - ((i * r : ℕ) : ℤ)).toNat : ℕ) : ℤ) = x := by omega
        have hpt : (((i * r + (x - ((i * r : ℕ) : ℤ)).toNat : ℕ) : ℤ), y₀) = (x, y₀) := by
          ext <;> [exact hxeq; rfl]
        exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ (d + 1)) (hpt ▸ hsat _ ha_nat)
      · have hxB : (x, y₀) ∈ (latticeBox2D n : Set (ℤ × ℤ)) :=
          Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)
        have hstep : A (d + 1) =
            crossStep (lineGrowthZeroSet r s) ρ (A d) ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by
          simp only [A, ← Nat.add_assoc, crossGrowthOn_succ]
        rw [hstep]
        refine ⟨mem_crossStep.mpr (Or.inr fun hmem ↦ ?_), hxB⟩
        rw [mem_lineGrowthZeroSet] at hmem
        have hlt : ¬ (crossHorizCount ρ (x, y₀) (A d) < r) := by
          rw [not_lt, crossHorizCount_def]
          rcases le_or_gt ((i * r + r : ℕ) : ℤ) x with hge | hlt_top
          · rw [Nat.cast_add] at hge
            let F : Finset (ℤ × ℤ) := (Finset.range r).image fun k : ℕ ↦ (x - 1 - (k : ℤ), y₀)
            have hFsub : (F : Set (ℤ × ℤ)) ⊆
                (crossHorizNhd ρ (x, y₀) : Set (ℤ × ℤ)) ∩ A d := by
              intro z hz
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk
              have h1 : (((i + 1) * r - 1 : ℕ) : ℤ) = ((i * r : ℕ) : ℤ) + (r : ℤ) - 1 := by
                have : 1 ≤ (i + 1) * r := by nlinarith
                have : (i + 1) * r = i * r + r := by ring
                omega
              refine ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨?_, rfl⟩),
                ih (x - 1 - (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; constructor <;> omega
            have hFcard : #F = r := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h with h1 _; omega),
                Finset.card_range]
            have hc := Set.ncard_le_ncard hFsub ((crossHorizNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFcard] at hc
          · have hx_lt_ir : x < ((i * r : ℕ) : ℤ) := by omega
            rw [Nat.cast_add] at hi_mul
            let F : Finset (ℤ × ℤ) := (Finset.range r).image fun k : ℕ ↦ (x + 1 + (k : ℤ), y₀)
            have hFsub : (F : Set (ℤ × ℤ)) ⊆
                (crossHorizNhd ρ (x, y₀) : Set (ℤ × ℤ)) ∩ A d := by
              intro z hz
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨k, hk, rfl⟩
              rw [Finset.mem_range] at hk
              have h1 : (((i + 1) * r - 1 : ℕ) : ℤ) = ((i * r : ℕ) : ℤ) + (r : ℤ) - 1 := by
                have : 1 ≤ (i + 1) * r := by nlinarith
                have : (i + 1) * r = i * r + r := by ring
                omega
              refine ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨?_, rfl⟩),
                ih (x + 1 + (k : ℤ)) (by omega) (by omega) (by omega) (by omega)⟩
              rw [abs_le]; constructor <;> omega
            have hFcard : #F = r := by
              rw [Finset.card_image_of_injective _ (fun a b h ↦ by injection h with h1 _; omega),
                Finset.card_range]
            have hc := Set.ncard_le_ncard hFsub ((crossHorizNhd ρ _).finite_toSet.inter_of_left _)
            rwa [Set.ncard_coe_finset, hFcard] at hc
        exact hlt hmem.1
  intro x hx0 hxn
  exact hdist n x hx0 hxn (by omega) (by push_cast at hi_mul; omega)

theorem asymUpperOccupied_vertHalfStep_subset_crossGrowthOn {r s ρ n T₀ : ℕ}
    {S ξ₀ : Set (ℤ × ℤ)} {st : AsymUpperState} (hs : 1 ≤ s) (hsρ : s ≤ ρ) (hS : S ⊆ ξ₀)
    (hst : asymUpperOccupied r s n st ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀) :
    asymUpperOccupied r s n (asymUpperVertHalfStep r s n S st) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (T₀ + n) := by
  have hS_time : S ∩ (latticeBox2D n : Set (ℤ × ℤ)) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀ := by
    refine (Set.inter_subset_inter_left _ hS).trans ?_
    simpa [crossGrowthOn_zero] using
      crossGrowthOn_mono_time (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀
        (Nat.zero_le T₀)
  rintro ⟨x, y⟩ ⟨hxyB, hV | hH⟩
  · obtain ⟨i, hi, a, ha, rfl⟩ := hV
    rw [Finset.mem_coe, mem_latticeBox2D] at hxyB
    rw [asymUpperVertHalfStep_vert_apply] at ha
    split_ifs at ha with hcond
    · by_cases ha_old : a < min (st.vert i) r
      · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
          (hst ⟨Finset.mem_coe.mpr (mem_latticeBox2D.mpr hxyB), Or.inl ⟨i, hi, a, ha_old, rfl⟩⟩)
      · have ha_eq : a = st.vert i := by omega
        subst ha_eq
        have hxn : ((i * r + st.vert i : ℕ) : ℤ) < (n : ℤ) := hxyB.1.2
        have hsat_box := (isVertLineSaturated_dependsOn_box (Int.natCast_nonneg _) hxn _).mp
          hcond.2.2
        rw [Set.union_inter_distrib_right,
          Set.inter_eq_left.mpr (asymUpperOccupied_subset_latticeBox2D r s n st)] at hsat_box
        obtain ⟨j, hj, hsat_j⟩ := hsat_box
        refine crossGrowthOn_lineGrowthZeroSet_vert_line hs hsρ (Int.natCast_nonneg _) hxn hj
          (fun b hb ↦ ?_) y hxyB.2.1 hxyB.2.2
        exact (Set.union_subset hst hS_time) (hsat_j b hb)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
        (hst ⟨Finset.mem_coe.mpr (mem_latticeBox2D.mpr hxyB), Or.inl ⟨i, hi, a, ha, rfl⟩⟩)
  · rw [asymUpperVertHalfStep_horiz] at hH
    exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
      (hst ⟨hxyB, Or.inr hH⟩)

theorem asymUpperOccupied_horizHalfStep_subset_crossGrowthOn {r s ρ n T₀ : ℕ}
    {S ξ₀ : Set (ℤ × ℤ)} {st : AsymUpperState} (hr : 1 ≤ r) (hrρ : r ≤ ρ) (hS : S ⊆ ξ₀)
    (hst : asymUpperOccupied r s n st ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀) :
    asymUpperOccupied r s n (asymUpperHorizHalfStep r s n S st) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (T₀ + n) := by
  have hS_time : S ∩ (latticeBox2D n : Set (ℤ × ℤ)) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀ := by
    refine (Set.inter_subset_inter_left _ hS).trans ?_
    simpa [crossGrowthOn_zero] using
      crossGrowthOn_mono_time (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀
        (Nat.zero_le T₀)
  rintro ⟨x, y⟩ ⟨hxyB, hV | hH⟩
  · rw [asymUpperHorizHalfStep_vert] at hV
    exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
      (hst ⟨hxyB, Or.inl hV⟩)
  · obtain ⟨j, hj, b, hb, rfl⟩ := hH
    rw [Finset.mem_coe, mem_latticeBox2D] at hxyB
    rw [asymUpperHorizHalfStep_horiz_apply] at hb
    split_ifs at hb with hcond
    · by_cases hb_old : b < min (st.horiz j) s
      · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
          (hst ⟨Finset.mem_coe.mpr (mem_latticeBox2D.mpr hxyB), Or.inr ⟨j, hj, b, hb_old, rfl⟩⟩)
      · have hb_eq : b = st.horiz j := by omega
        subst hb_eq
        have hyn : ((j * s + st.horiz j : ℕ) : ℤ) < (n : ℤ) := hxyB.2.2
        have hsat_box := (isHorizLineSaturated_dependsOn_box (Int.natCast_nonneg _) hyn _).mp
          hcond.2.2
        rw [Set.union_inter_distrib_right,
          Set.inter_eq_left.mpr (asymUpperOccupied_subset_latticeBox2D r s n st)] at hsat_box
        obtain ⟨i, hi, hsat_i⟩ := hsat_box
        refine crossGrowthOn_lineGrowthZeroSet_horiz_line hr hrρ (Int.natCast_nonneg _) hyn hi
          (fun a ha ↦ ?_) x hxyB.1.1 hxyB.1.2
        exact (Set.union_subset hst hS_time) (hsat_i a ha)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_add_right T₀ n)
        (hst ⟨Finset.mem_coe.mpr (mem_latticeBox2D.mpr hxyB), Or.inr ⟨j, hj, b, hb, rfl⟩⟩)

/-- Domination of the comparison dynamics by the original cross-neighborhood dynamics on $B_n$:
every site occupied after $t$ half-steps using layers `S 0, ..., S (t - 1) ⊆ ξ₀` is occupied in
`crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n) ξ₀ (t * n)`. -/
theorem asymUpperOccupied_subset_crossGrowthOn {r s ρ n t : ℕ} {S : ℕ → Set (ℤ × ℤ)}
    {ξ₀ : Set (ℤ × ℤ)} (hs : 1 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ) (hS : ∀ k < t, S k ⊆ ξ₀) :
    asymUpperOccupied r s n (asymUpperHalfState r s n S t) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (t * n) := by
  have hsρ : s ≤ ρ := hsr.le.trans hrρ
  have hr : 1 ≤ r := hs.trans hsr.le
  induction t with
  | zero =>
    rintro x ⟨_, ⟨i, _, a, ha, _⟩ | ⟨j, _, b, hb, _⟩⟩
    · simp at ha
    · simp at hb
  | succ t ih =>
    cases t with
    | zero =>
      rw [zero_add, one_mul]
      rintro ⟨x, y⟩ ⟨hxyB, hV | hH⟩
      · obtain ⟨i, hi, a, ha, rfl⟩ := hV
        rw [Finset.mem_coe, mem_latticeBox2D] at hxyB
        have ha_lt : a < (asymUpperInitVertStep r s n (S 0)).vert i :=
          lt_of_lt_of_le ha (min_le_left _ _)
        have hsat := ((le_asymUpperInitVertStep_vert_iff (S 0) hi
          (asymUpperInitVertStep_vert_le r s n (S 0) i)).mp le_rfl) a ha_lt
        have hxn : ((i * r + a : ℕ) : ℤ) < (n : ℤ) := hxyB.1.2
        have hsat_box :=
          (isVertLineSaturated_dependsOn_box (Int.natCast_nonneg _) hxn (S 0)).mp hsat
        obtain ⟨j, hj, hsat_j⟩ := hsat_box
        have hmem_zero :
            ∀ b < s, (((i * r + a : ℕ) : ℤ), ((j * s + b : ℕ) : ℤ)) ∈
              crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ 0 := by
          intro b hb
          have hm := hsat_j b hb
          rw [crossGrowthOn_zero]
          exact ⟨hS 0 zero_lt_one hm.1, hm.2⟩
        simpa only [Nat.zero_add] using
          crossGrowthOn_lineGrowthZeroSet_vert_line (r := r) (T₀ := 0) hs hsρ
            (Int.natCast_nonneg _) hxn hj hmem_zero y hxyB.2.1 hxyB.2.2
      · obtain ⟨j, _, b, hb, _⟩ := hH
        rw [asymUpperHalfState_one, asymUpperInitVertStep_horiz] at hb
        simp at hb
    | succ t =>
      have ih' := ih fun k hk ↦ hS k (Nat.lt_succ_of_lt hk)
      rw [show (t + 2) * n = (t + 1) * n + n from by ring]
      dsimp only [asymUpperHalfState]
      split_ifs
      · exact asymUpperOccupied_horizHalfStep_subset_crossGrowthOn hr hrρ
          (hS (t + 1) (Nat.lt_succ_self _)) ih'
      · exact asymUpperOccupied_vertHalfStep_subset_crossGrowthOn hs hsρ
          (hS (t + 1) (Nat.lt_succ_self _)) ih'

/-- Domination for the single-layer comparison dynamics `asymUpperStep`:
all occupied sites after step $\ell$ lie in
`crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n) ξ₀ ((2 * ℓ) * n)`. -/
theorem asymUpperOccupied_step_subset_crossGrowthOn {r s ρ n ℓ : ℕ} (ξ₀ : Set (ℤ × ℤ))
    (hs : 1 ≤ s) (hsr : s < r) (hrρ : r ≤ ρ) :
    asymUpperOccupied r s n (asymUpperStep r s n ξ₀ ℓ) ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ ((2 * ℓ) * n) :=
  asymUpperOccupied_subset_crossGrowthOn hs hsr hrρ fun _ _ ↦ Set.Subset.rfl

/-- Once any vertical strip $i < \lfloor n / r \rfloor$ has all $r$ lines occupied at time $T_0$,
the original dynamics spans $B_n$ by time $T_0 + n$. -/
theorem isBoxSpannedAt_of_asymUpper_full_strip {r s ρ n T₀ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {st : AsymUpperState} (hr : 1 ≤ r) (hrρ : r ≤ ρ)
    (hst : asymUpperOccupied r s n st ⊆
      crossGrowthOn (lineGrowthZeroSet r s) ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ T₀)
    {i : ℕ} (hi : i < n / r) (hfull : r ≤ st.vert i) :
    IsBoxSpannedAt (lineGrowthZeroSet r s) ρ n (T₀ + n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) ?_
  rintro ⟨x, y⟩ hxyB
  rw [Finset.mem_coe, mem_latticeBox2D] at hxyB
  refine crossGrowthOn_lineGrowthZeroSet_horiz_line hr hrρ hxyB.2.1 hxyB.2.2 hi (fun a ha ↦ ?_)
    x hxyB.1.1 hxyB.1.2
  have hmul : (i + 1) * r ≤ n := (Nat.mul_le_mul_right r hi).trans (Nat.div_mul_le_self n r)
  have hax : ((i * r + a : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast (by nlinarith : i * r + a < n)
  refine hst ⟨Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨Int.natCast_nonneg _, hax⟩, hxyB.2⟩),
    Or.inl ⟨i, hi, a, ?_, rfl⟩⟩
  exact lt_min (lt_of_lt_of_le ha hfull) ha

end StripComparisonDynamics

/-! ### 3. Measurability, binomial/disjoint-block Chernoff, and product conditioning -/

section ProbabilityHelpers

/-- Any predicate on `Set ι` depending only on `S ∩ (F : Set ι)` for a finset `F` is measurable. -/
theorem measurableSet_of_dependsOn_finset {ι : Type*} (F : Finset ι) {P : Set ι → Prop}
    (hdep : ∀ S : Set ι, P S ↔ P (S ∩ (F : Set ι))) :
    MeasurableSet {S : Set ι | P S} := by
  classical
  let valid : Finset (Finset ι) := F.powerset.filter (fun K : Finset ι ↦ P (K : Set ι))
  have heq : {S : Set ι | P S} = ⋃ K ∈ valid,
      ((⋂ x ∈ K, {S : Set ι | x ∈ S}) ∩ ⋂ x ∈ F \ K, {S : Set ι | x ∈ S}ᶜ) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_filter,
      Finset.mem_powerset, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_sdiff, valid]
    refine ⟨fun hS ↦ ⟨F.filter (· ∈ S), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩, ?_⟩
    · convert (hdep S).mp hS using 2
      ext x; simp [and_comm]
    · exact ⟨fun x hx ↦ (Finset.mem_filter.mp hx).2,
        fun x hx hxs ↦ hx.2 (Finset.mem_filter.mpr ⟨hx.1, hxs⟩)⟩
    · rintro ⟨K, ⟨hKF, hPK⟩, hKmem, hKnmem⟩
      have hinter : S ∩ (F : Set ι) = (K : Set ι) := by
        ext x
        simp only [Set.mem_inter_iff, Finset.mem_coe]
        exact ⟨fun ⟨hxS, hxF⟩ ↦ by_contra fun hxK ↦ hKnmem x ⟨hxF, hxK⟩ hxS,
          fun hxK ↦ ⟨hKmem x hxK, hKF hxK⟩⟩
      exact (hdep S).mpr (hinter ▸ hPK)
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun K _ ↦
    (K.measurableSet_biInter fun x _ ↦ measurableSet_mem x).inter
      ((F \ K).measurableSet_biInter fun x _ ↦ (measurableSet_mem x).compl)

/-- Any predicate on `Fin m → Set ι` depending only on `fun k ↦ S k ∩ (F : Set ι)` for a finset
`F` is measurable. -/
theorem measurableSet_pi_of_dependsOn_finset {ι : Type*} (m : ℕ) (F : Finset ι)
    {P : (Fin m → Set ι) → Prop}
    (hdep : ∀ S : Fin m → Set ι, P S ↔ P (fun k ↦ S k ∩ (F : Set ι))) :
    MeasurableSet {S : Fin m → Set ι | P S} := by
  classical
  let Sub : Type _ := {K : Finset ι // K ∈ F.powerset}
  let valid : Finset (Fin m → Sub) := Finset.univ.filter fun K ↦ P (fun k ↦ ((K k).1 : Set ι))
  have heq : {S : Fin m → Set ι | P S} = ⋃ K ∈ valid, ⋂ k : Fin m,
      (fun S : Fin m → Set ι ↦ S k) ⁻¹'
        ((⋂ x ∈ (K k).1, {X : Set ι | x ∈ X}) ∩ ⋂ x ∈ F \ (K k).1, {X : Set ι | x ∈ X}ᶜ) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Finset.mem_sdiff,
      valid]
    refine ⟨fun hS ↦ ⟨fun k ↦ ⟨F.filter (· ∈ S k),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_, ?_⟩, ?_⟩
    · convert (hdep S).mp hS using 2
      ext x; simp [and_comm]
    · intro k
      exact ⟨fun x hx ↦ (Finset.mem_filter.mp hx).2,
        fun x hx hxs ↦ hx.2 (Finset.mem_filter.mpr ⟨hx.1, hxs⟩)⟩
    · rintro ⟨K, hPK, hSmem⟩
      have hinter : (fun k ↦ S k ∩ (F : Set ι)) = fun k ↦ ((K k).1 : Set ι) := by
        ext k x
        simp only [Set.mem_inter_iff, Finset.mem_coe]
        have hKF : (K k).1 ⊆ F := Finset.mem_powerset.mp (K k).2
        exact ⟨fun ⟨hxS, hxF⟩ ↦ by_contra fun hxK ↦ (hSmem k).2 x ⟨hxF, hxK⟩ hxS,
          fun hxK ↦ ⟨(hSmem k).1 x hxK, hKF hxK⟩⟩
      exact (hdep S).mpr (hinter ▸ hPK)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun K _ ↦ MeasurableSet.iInter fun k ↦ ?_
  refine (((K k).1.measurableSet_biInter fun x _ ↦ measurableSet_mem x).inter
    ((F \ (K k).1).measurableSet_biInter fun x _ ↦ (measurableSet_mem x).compl)).preimage
    (measurable_pi_apply k)

/-- Universal linear/capped lower bound $\min(k q, 1) / 2 \le 1 - (1 - q)^k$ for $q \in [0, 1]$
and $k \in \mathbb{N}$. -/
theorem one_sub_pow_ge_half_min (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    min ((k : ℝ) * q) 1 / 2 ≤ 1 - (1 - q) ^ k := by
  by_cases hkq : (k : ℝ) * q ≤ 1
  · have hquad : (1 - q) ^ k ≤ 1 - (k : ℝ) * q + ((k : ℝ) * q) ^ 2 / 2 := by
      clear hkq
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hq1)
        have hdiff : (1 - ((k + 1 : ℕ) : ℝ) * q + (((k + 1 : ℕ) : ℝ) * q) ^ 2 / 2) -
            (1 - (k : ℝ) * q + ((k : ℝ) * q) ^ 2 / 2) * (1 - q) =
            q ^ 2 / 2 + (k : ℝ) ^ 2 * q ^ 3 / 2 := by push_cast; ring
        have hnn : 0 ≤ q ^ 2 / 2 + (k : ℝ) ^ 2 * q ^ 3 / 2 := by positivity
        rw [pow_succ]; linarith
    have h0 : 0 ≤ (k : ℝ) * q := mul_nonneg (Nat.cast_nonneg k) hq0
    have hsq : ((k : ℝ) * q) ^ 2 ≤ (k : ℝ) * q := by nlinarith
    rw [min_eq_left hkq]
    linarith
  · have hkq_gt : 1 < (k : ℝ) * q := lt_of_not_ge hkq
    have hpow_exp : (1 - q) ^ k ≤ Real.exp (-((k : ℝ) * q)) := by
      calc
        (1 - q) ^ k ≤ (Real.exp (-q)) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.mpr hq1) (Real.one_sub_le_exp_neg q) k
        _ = Real.exp ((k : ℝ) * (-q)) := (Real.exp_nat_mul (-q) k).symm
        _ = Real.exp (-((k : ℝ) * q)) := by ring_nf
    have hexp1 : Real.exp (-((k : ℝ) * q)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos 1) zero_lt_two).mpr h2.le
    rw [min_eq_right hkq_gt.le]
    linarith

/-- Multiplicative Chernoff lower-tail bound on `setBer(Set.univ, p)` for a sum of indicators of
events supported on pairwise disjoint regions $V_a$. -/
theorem setBernoulli_real_sum_indicator_le_half_mean {ι α : Type*} (s : Finset α)
    (p : unitInterval) {V : α → Set ι} {E : α → Set (Set ι)}
    (hdisj : (s : Set α).PairwiseDisjoint V) (hmE : ∀ a ∈ s, MeasurableSet (E a))
    (hdep : ∀ a ∈ s, ∀ S : Set ι, S ∈ E a ↔ S ∩ V a ∈ E a)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ a ∈ s, q ≤ (setBer((Set.univ : Set ι), p)).real (E a)) :
    (setBer((Set.univ : Set ι), p)).real
        {S : Set ι | ∑ a ∈ s, (E a).indicator (1 : Set ι → ℝ) S ≤ (#s : ℝ) * q / 2} ≤
      Real.exp (-((#s : ℝ) * q) / 8) := by
  classical
  let μ := setBer((Set.univ : Set ι), p)
  let E' : s → Set (Set ι) := fun a ↦ E a.1
  have hmE' : ∀ a : s, MeasurableSet (E' a) := fun a ↦ hmE a.1 a.2
  have hdisj' : Pairwise (Function.onFun Disjoint (fun a : s ↦ V a.1)) := by
    intro a b hab
    exact hdisj a.2 b.2 (fun h ↦ hab (Subtype.ext h))
  have hindepSet : iIndepSet E' μ := by
    rw [iIndepSet_iff_meas_biInter hmE']
    intro t
    have hreal := setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p t
      (V := fun a : s ↦ V a.1) (A := E') (hdisj'.set_pairwise _)
      (fun a _ ↦ hmE' a) (fun a _ S ↦ hdep a.1 a.2 S)
    have hprod_nn : ∀ a ∈ t, 0 ≤ μ.real (E' a) := fun _ _ ↦ measureReal_nonneg
    calc
      μ (⋂ a ∈ t, E' a) = ENNReal.ofReal (μ.real (⋂ a ∈ t, E' a)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ = ENNReal.ofReal (∏ a ∈ t, μ.real (E' a)) := by rw [hreal]
      _ = ∏ a ∈ t, ENNReal.ofReal (μ.real (E' a)) := ENNReal.ofReal_prod_of_nonneg hprod_nn
      _ = ∏ a ∈ t, μ (E' a) := Finset.prod_congr rfl fun a _ ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  let Y : s → Set ι → ℝ := fun a ↦ (E' a).indicator (1 : Set ι → ℝ)
  have hindep : iIndepFun Y μ := hindepSet.iIndepFun_indicator
  have hY_meas : ∀ a ∈ (Finset.univ : Finset s), AEMeasurable (Y a) μ := fun a _ ↦
    (measurable_one.indicator (hmE' a)).aemeasurable
  have hY_01 : ∀ a ∈ (Finset.univ : Finset s), ∀ᵐ S ∂μ, Y a S ∈ Set.Icc (0 : ℝ) 1 :=
    fun a _ ↦ Eventually.of_forall fun S ↦ by
      dsimp only [Y]; by_cases hS : S ∈ E' a <;> simp [hS]
  have hch := hindep.measureReal_sum_le_one_sub_mul_le_exp hY_meas hY_01 (δ := 1 / 2) (by norm_num)
  have hmean : (#s : ℝ) * q ≤ ∑ a ∈ (Finset.univ : Finset s), μ[Y a] := by
    have hterm : ∀ a : s, q ≤ μ[Y a] := fun a ↦ by
      rw [show μ[Y a] = μ.real (E' a) from integral_indicator_one (hmE' a)]
      exact hq a.1 a.2
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset s)) fun a _ ↦ hterm a
    simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe] using hle
  have hsub :
      {S : Set ι | ∑ a ∈ s, (E a).indicator (1 : Set ι → ℝ) S ≤ (#s : ℝ) * q / 2} ⊆
        {S : Set ι | ∑ a ∈ (Finset.univ : Finset s), Y a S ≤
          (1 - 1 / 2) * ∑ a ∈ (Finset.univ : Finset s), μ[Y a]} := by
    intro S hS
    have hsum_eq : ∑ a ∈ (Finset.univ : Finset s), Y a S =
        ∑ a ∈ s, (E a).indicator (1 : Set ι → ℝ) S :=
      Finset.sum_coe_sort s fun a ↦ (E a).indicator (1 : Set ι → ℝ) S
    rw [Set.mem_ofPred_eq, hsum_eq]
    exact hS.trans (by linarith)
  have hmeas_le := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  refine hmeas_le.trans (hch.trans (Real.exp_le_exp.mpr ?_))
  have hmean_nn : 0 ≤ (#s : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0
  linarith

/-- Exponential upper bound for the all-miss event $\bigcap_{a \in s} E_a^c$ over events
supported on pairwise disjoint regions $V_a$. -/
theorem setBernoulli_real_all_notMem_le_exp {ι α : Type*} (s : Finset α) (p : unitInterval)
    {V : α → Set ι} {E : α → Set (Set ι)} (hdisj : (s : Set α).PairwiseDisjoint V)
    (hmE : ∀ a ∈ s, MeasurableSet (E a))
    (hdep : ∀ a ∈ s, ∀ S : Set ι, S ∈ E a ↔ S ∩ V a ∈ E a)
    {q : ℝ} (hq : ∀ a ∈ s, q ≤ (setBer((Set.univ : Set ι), p)).real (E a)) :
    (setBer((Set.univ : Set ι), p)).real {S : Set ι | ∀ a ∈ s, S ∉ E a} ≤
      Real.exp (-((#s : ℝ) * q)) := by
  let μ := setBer((Set.univ : Set ι), p)
  have heq : {S : Set ι | ∀ a ∈ s, S ∉ E a} = ⋂ a ∈ s, (E a)ᶜ := by
    ext S; simp
  have hmC : ∀ a ∈ s, MeasurableSet (E a)ᶜ := fun a ha ↦ (hmE a ha).compl
  have hCdep : ∀ a ∈ s, ∀ S : Set ι, S ∈ (E a)ᶜ ↔ S ∩ V a ∈ (E a)ᶜ := fun a ha S ↦ by
    simp only [Set.mem_compl_iff]
    exact not_congr (hdep a ha S)
  rw [heq, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p s hdisj hmC hCdep]
  have hterm : ∀ a ∈ s, μ.real (E a)ᶜ ≤ Real.exp (-q) := fun a ha ↦ by
    rw [probReal_compl_eq_one_sub (hmE a ha)]
    exact (by linarith [hq a ha] : 1 - μ.real (E a) ≤ 1 - q).trans (Real.one_sub_le_exp_neg q)
  calc
    ∏ a ∈ s, μ.real (E a)ᶜ ≤ ∏ _a ∈ s, Real.exp (-q) := by
      gcongr with a ha
      exact hterm a ha
    _ = (Real.exp (-q)) ^ #s := by simp
    _ = Real.exp ((#s : ℝ) * (-q)) := (Real.exp_nat_mul (-q) #s).symm
    _ = Real.exp (-((#s : ℝ) * q)) := by ring_nf

/-- One-coordinate conditioning on `Measure.pi`: if `Good` is independent of coordinate `idx` and
every `S ∈ Good` satisfies `μ.real {X | Function.update S idx X ∈ Bad} ≤ δ`, then
`P.real Bad ≤ P.real Goodᶜ + δ`. -/
theorem pi_measureReal_bad_le_compl_good_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {K : ℕ} (idx : Fin (K + 1))
    {Bad Good : Set (Fin (K + 1) → α)} (hmBad : MeasurableSet Bad) (hmGood : MeasurableSet Good)
    (hGood_indep : ∀ S : Fin (K + 1) → α, ∀ X : α, S ∈ Good ↔ Function.update S idx X ∈ Good)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hslice : ∀ S ∈ Good, μ.real {X : α | Function.update S idx X ∈ Bad} ≤ δ) :
    (Measure.pi (fun _ : Fin (K + 1) ↦ μ)).real Bad ≤
      (Measure.pi (fun _ : Fin (K + 1) ↦ μ)).real Goodᶜ + δ := by
  classical
  let P : Measure (Fin (K + 1) → α) := Measure.pi (fun _ : Fin (K + 1) ↦ μ)
  let PK : Measure (Fin K → α) := Measure.pi (fun _ : Fin K ↦ μ)
  let e : (Fin (K + 1) → α) ≃ᵐ α × (Fin K → α) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ α) idx
  have hmp : MeasurePreserving e P (μ.prod PK) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ μ) idx
  have hm_BG : MeasurableSet (Bad ∩ Good) := hmBad.inter hmGood
  have hP_split : P.real Bad ≤ P.real Goodᶜ + P.real (Bad ∩ Good) := by
    have hsub : Bad ⊆ Goodᶜ ∪ (Bad ∩ Good) := fun S hS ↦ by
      by_cases hG : S ∈ Good
      · exact Or.inr ⟨hS, hG⟩
      · exact Or.inl hG
    exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)).trans
      (measureReal_union_le Goodᶜ (Bad ∩ Good))
  have hpre : (μ.prod PK) (e.symm ⁻¹' (Bad ∩ Good)) ≤ ENNReal.ofReal δ := by
    have he_symm_update : ∀ (X₀ X : α) (S' : Fin K → α),
        e.symm (X, S') = Function.update (e.symm (X₀, S')) idx X := by
      intro X₀ X S'
      ext j
      change Fin.insertNth (α := fun _ ↦ α) idx X S' j =
        Function.update (Fin.insertNth (α := fun _ ↦ α) idx X₀ S') idx X j
      by_cases hj : j = idx
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [Fin.succAbove_ne idx k]
    have hprod_comm : (μ.prod PK) (e.symm ⁻¹' (Bad ∩ Good)) =
        (PK.prod μ) (Prod.swap ⁻¹' (e.symm ⁻¹' (Bad ∩ Good))) := by
      rw [← Measure.prod_swap (μ := PK) (ν := μ),
        Measure.map_apply measurable_swap (hm_BG.preimage e.symm.measurable)]
    rw [hprod_comm, Measure.prod_apply
      ((hm_BG.preimage e.symm.measurable).preimage measurable_swap)]
    have hlint : ∫⁻ S' : Fin K → α,
        μ (Prod.mk S' ⁻¹' (Prod.swap ⁻¹' (e.symm ⁻¹' (Bad ∩ Good)))) ∂PK ≤
        ∫⁻ _S' : Fin K → α, ENNReal.ofReal δ ∂PK := by
      refine lintegral_mono fun S' ↦ ?_
      by_cases hS' : ∃ X₀ : α, e.symm (X₀, S') ∈ Good
      · obtain ⟨X₀, hX₀⟩ := hS'
        have hslice_eq :
            Prod.mk S' ⁻¹' (Prod.swap ⁻¹' (e.symm ⁻¹' (Bad ∩ Good))) =
              {X : α | Function.update (e.symm (X₀, S')) idx X ∈ Bad} := by
          ext X
          simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_inter_iff, Set.mem_ofPred_eq]
          rw [he_symm_update X₀ X S']
          exact and_iff_left ((hGood_indep (e.symm (X₀, S')) X).mp hX₀)
        rw [hslice_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal (hslice _ hX₀)
      · have hemp : Prod.mk S' ⁻¹' (Prod.swap ⁻¹' (e.symm ⁻¹' (Bad ∩ Good))) = ∅ := by
          ext X
          simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_inter_iff,
            Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ hS' ⟨X, h.2⟩
        rw [hemp, measure_empty]
        exact bot_le
    refine hlint.trans ?_
    simp [lintegral_const, measure_univ]
  have hP_BG : P.real (Bad ∩ Good) ≤ δ := by
    have hmap := hmp.symm.map_eq
    have heq : P (Bad ∩ Good) = (μ.prod PK) (e.symm ⁻¹' (Bad ∩ Good)) := by
      rw [← hmap, Measure.map_apply e.symm.measurable hm_BG]
    calc
      P.real (Bad ∩ Good) = ((μ.prod PK) (e.symm ⁻¹' (Bad ∩ Good))).toReal := by
        rw [measureReal_def, heq]
      _ ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpre
      _ = δ := ENNReal.toReal_ofReal hδ
  linarith

end ProbabilityHelpers

end Papers.arxiv_2305_04378
