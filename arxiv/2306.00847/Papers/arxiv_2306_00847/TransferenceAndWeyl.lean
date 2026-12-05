module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taehyeong Kim, "On a Kurzweil type theorem
   via ubiquity", arXiv:2306.00847v2 (v1: 2023-06-01), https://arxiv.org/abs/2306.00847, DOI:
   https://doi.org/10.4064/aa230609-27-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2306_00847.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Weyl-Type Torus Equidistribution for Non-Singular Matrices

This module formalizes Subsection 3.3 of Taehyeong Kim, *On a Kurzweil type theorem via ubiquity*
(`arXiv:2306.00847v2`), establishing maximal transpose rank for non-singular matrices and Weyl-type
uniform distribution on the `m`-dimensional unit torus `UnitAddTorus (Fin m)`:

- **Maximal transpose rank (`HasMaximalTransposeRank`, `hasMaximalTransposeRank_of_not_singular`,
  `hasMaximalTransposeRank_of_isNonSingularMatrix`)**: proves that every non-singular matrix
  `A ∈ M_{m,n}(ℝ)` satisfies `rk_ℤ({}^t A ℤ^m + ℤ^n) = m + n` (i.e., `c · A ∉ ℚ^n` for every
  nonzero `c ∈ ℤ^m`).
- **Weyl exponential-sum decay (`weyl_exp_sum_tendsto_zero`)**: proves that under maximal transpose
  rank, the normalized exponential sums `(2N + 1)^(-n) ∑_{‖q‖ ≤ N} e^{2π i (c · A q)}` tend to `0`
  as `N → ∞` for every nonzero character `c ∈ ℤ^m \ {0}`.
- **Ball equidistribution (`weyl_uniform_distribution_ball`)**: deduces via trigonometric-polynomial
  density (`UnitAddTorus.span_mFourier_closure_eq_top`) and continuous tent approximations that
  the empirical proportion of `{A q mod 1 : ‖q‖ ≤ N}` in any open sup-norm ball `B(x₀, r)`
  converges to the normalized Haar measure of `B(x₀, r)` as `N → ∞`.

## Main declarations

- `Papers.arxiv_2306_00847.HasMaximalTransposeRank`,
  `Papers.arxiv_2306_00847.hasMaximalTransposeRank_def`,
  `Papers.arxiv_2306_00847.hasMaximalTransposeRank_iff_linearIndependent`: maximal `ℤ`-rank
  predicate `rk_ℤ({}^t A ℤ^m + ℤ^n) = m + n` and equivalence with `ℤ`-linear independence of the
  rows of `A` and standard basis vectors of `ℝⁿ`.
- `Papers.arxiv_2306_00847.hasMaximalTransposeRank_of_not_singular`,
  `Papers.arxiv_2306_00847.hasMaximalTransposeRank_of_isNonSingularMatrix`: non-singular matrices
  have maximal transpose rank.
- `Papers.arxiv_2306_00847.weyl_exp_sum_tendsto_zero`: Weyl exponential sum decay over boxes
  `[-N, N]^n` for nonzero characters `c : Fin m → ℤ`.
- `Papers.arxiv_2306_00847.weyl_uniform_distribution_ball`,
  `Papers.arxiv_2306_00847.weyl_uniform_distribution_ball'`: asymptotic equidistribution of
  `{A q mod 1 : ‖q‖ ≤ N}` in open balls of `UnitAddTorus (Fin m)`.

## Source correspondence

- `main.tex` (`\label{sec3}`, Subsection 3.3, lines 653–688):
  - Transpose-rank observation (lines 654–658): `HasMaximalTransposeRank`,
    `hasMaximalTransposeRank_iff_linearIndependent`,
    `hasMaximalTransposeRank_of_not_singular`, `hasMaximalTransposeRank_of_isNonSingularMatrix`.
  - `\label{prop_dist}`: `weyl_exp_sum_tendsto_zero`, `weyl_uniform_distribution_ball`,
    `weyl_uniform_distribution_ball'`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00847

open Filter MeasureTheory Topology
open scoped ENNReal Matrix Real

/-! ### Auxiliary Norm Helpers on `UnitAddCircle` and `UnitAddTorus` -/

private lemma norm_unitAddCircle_lt_iff {t r : ℝ} :
    ‖(t : UnitAddCircle)‖ < r ↔ ∃ k : ℤ, |t - (k : ℝ)| < r := by
  rw [QuotientAddGroup.norm_lt_iff]
  constructor
  · rintro ⟨x, hx, hxr⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    refine ⟨-k, ?_⟩
    have hk' : (k : ℝ) = x - t := by simpa [zsmul_eq_mul] using hk
    have htx : x = t - ((-k : ℤ) : ℝ) := by
      simp only [Int.cast_neg, sub_neg_eq_add]
      linarith
    rwa [htx, Real.norm_eq_abs] at hxr
  · rintro ⟨k, hk⟩
    refine ⟨t - (k : ℝ), ?_, by simpa [Real.norm_eq_abs] using hk⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, by simp [zsmul_eq_mul]⟩

private lemma norm_unitAddCircle_le_abs_sub_int (t : ℝ) (k : ℤ) :
    ‖(t : UnitAddCircle)‖ ≤ |t - (k : ℝ)| := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  exact norm_unitAddCircle_lt_iff.mpr ⟨k, lt_add_of_pos_right _ hε⟩

private lemma norm_unitAddCircle_le_half (t : ℝ) :
    ‖(t : UnitAddCircle)‖ ≤ 1 / 2 :=
  (norm_unitAddCircle_le_abs_sub_int t (round t)).trans (abs_sub_round t)

private lemma norm_unitAddTorus_lt_iff {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖(fun i ↦ (x i : UnitAddCircle) : UnitAddTorus (Fin m))‖ < r ↔
      ∀ i : Fin m, ∃ k : ℤ, |x i - (k : ℝ)| < r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [pi_norm_lt_iff hr]
  exact forall_congr' fun _ ↦ norm_unitAddCircle_lt_iff

/-! ### Subsection 3.3: Maximal Transpose Rank and Weyl Equidistribution -/

/-- The maximal transpose-rank condition
$\mathrm{rk}_{\mathbb{Z}}({}^t A \mathbb{Z}^m + \mathbb{Z}^n) = m + n$, expressed as
$\mathbb{Z}$-linear independence of the rows of $A$ together with the standard basis of
$\mathbb{R}^n$: if $c \in \mathbb{Z}^m$ and $d \in \mathbb{Z}^n$ satisfy ${}^t A c + d = 0$, then
$c = 0$ and $d = 0$. -/
def HasMaximalTransposeRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (c : Fin m → ℤ) (d : Fin n → ℤ),
    (∀ j : Fin n, ∑ i : Fin m, (c i : ℝ) * A i j + (d j : ℝ) = 0) → c = 0 ∧ d = 0

/-- Definitional unfolding of `HasMaximalTransposeRank`. -/
theorem hasMaximalTransposeRank_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    HasMaximalTransposeRank A ↔
      ∀ (c : Fin m → ℤ) (d : Fin n → ℤ),
        (∀ j : Fin n, ∑ i : Fin m, (c i : ℝ) * A i j + (d j : ℝ) = 0) → c = 0 ∧ d = 0 :=
  Iff.rfl

/-- Maximal transpose rank $\mathrm{rk}_{\mathbb{Z}}({}^t A \mathbb{Z}^m + \mathbb{Z}^n) = m + n$
holds if and only if the $m$ rows of $A$ together with the $n$ standard basis vectors
$e_1, \dots, e_n$ of $\mathbb{R}^n$ are $\mathbb{Z}$-linearly independent. -/
theorem hasMaximalTransposeRank_iff_linearIndependent {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    HasMaximalTransposeRank A ↔
      LinearIndependent ℤ
        (Sum.elim (fun i : Fin m ↦ fun j : Fin n ↦ A i j)
          (fun j : Fin n ↦ Pi.single j (1 : ℝ))) := by
  rw [Fintype.linearIndependent_iff, hasMaximalTransposeRank_def]
  have hsum_iff : ∀ g : Fin m ⊕ Fin n → ℤ,
      (∑ k : Fin m ⊕ Fin n, g k • Sum.elim (fun i : Fin m ↦ fun j : Fin n ↦ A i j)
        (fun j : Fin n ↦ Pi.single j (1 : ℝ)) k = 0) ↔
      (∀ j : Fin n, ∑ i : Fin m, (g (Sum.inl i) : ℝ) * A i j + (g (Sum.inr j) : ℝ) = 0) := by
    intro g
    rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    simp [Fintype.sum_sum_type, Pi.single_apply, zsmul_eq_mul]
  constructor
  · intro hA g hg
    obtain ⟨hc, hd⟩ := hA (fun i ↦ g (Sum.inl i)) (fun j ↦ g (Sum.inr j)) ((hsum_iff g).mp hg)
    rintro (i | j)
    · exact congr_fun hc i
    · exact congr_fun hd j
  · intro hli c d hrel
    let g : Fin m ⊕ Fin n → ℤ := Sum.elim c d
    have hg0 := hli g ((hsum_iff g).mpr hrel)
    exact ⟨funext fun i ↦ hg0 (Sum.inl i), funext fun j ↦ hg0 (Sum.inr j)⟩

/-- If $A \in M_{m, n}(\mathbb{R})$ ($m, n \ge 1$) is non-singular along a sequence of dyadic
scales $2^\ell$, then $G({}^t A) = {}^t A \mathbb{Z}^m + \mathbb{Z}^n$ has maximal rank $m + n$
over $\mathbb{Z}$. -/
theorem hasMaximalTransposeRank_of_not_singular {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (h_ns : ∃ ε > 0, ∀ L : ℕ, ∃ ℓ ≥ max L 1, ∀ q : Fin n → ℤ, q ≠ 0 →
      ‖q‖ < (2 : ℝ) ^ ℓ →
      ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) ≤
        ‖(fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m))‖) :
    HasMaximalTransposeRank A := by
  intro c d hrel
  suffices hc : c = 0 by
    refine ⟨hc, funext fun j ↦ ?_⟩
    have hj := hrel j
    simp only [hc, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Int.cast_eq_zero] at hj
    exact hj
  by_contra hc0
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ε, hε, hL_all⟩ := h_ns
  obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(c i : ℝ)|)
    Finset.univ_nonempty
  have hci₀_ne : c i₀ ≠ 0 := by
    intro h0
    apply hc0
    ext i
    have hle : |(c i : ℝ)| ≤ 0 := by simpa [h0] using hi₀_max i (Finset.mem_univ i)
    exact Int.cast_eq_zero.mp (abs_nonpos_iff.mp hle)
  set M : ℕ := (c i₀).natAbs
  have hM_pos : 0 < M := Int.natAbs_pos.mpr hci₀_ne
  set K : ℝ := |(c i₀ : ℝ)|
  have hK_eq_M : K = (M : ℝ) := by
    simp [K, M, Int.cast_abs]
  have hK : 1 ≤ K := by
    rw [hK_eq_M]
    exact Nat.one_le_cast.mpr hM_pos
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  -- Any integer vector `q` satisfies `∑ i, c_i * (A q)_i = -∑ j, d_j * q_j`.
  have hlin (q : Fin n → ℤ) :
      ∑ i : Fin m, (c i : ℝ) * (A *ᵥ (fun j ↦ (q j : ℝ))) i =
        ((-∑ j : Fin n, d j * q j : ℤ) : ℝ) := by
    push_cast
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hrel j
    have hmul : (∑ i : Fin m, (c i : ℝ) * A i j + (d j : ℝ)) * (q j : ℝ) = 0 := by
      rw [hj, zero_mul]
    rw [add_mul, Finset.sum_mul] at hmul
    have hassoc : (∑ i : Fin m, (c i : ℝ) * (A i j * (q j : ℝ))) =
        ∑ i : Fin m, (c i : ℝ) * A i j * (q j : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    linarith
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- Case `m = 1`: `A` has a single row, which is rational with denominator `M = |c 0|`.
    have hi₀_eq : i₀ = 0 := Subsingleton.elim i₀ 0
    subst hi₀_eq
    obtain ⟨L, hL⟩ := exists_nat_gt (M : ℝ)
    obtain ⟨ℓ, hℓ, hq_bound⟩ := hL_all L
    have hℓ_ge : L ≤ ℓ := le_trans (le_max_left L 1) hℓ
    have hM_lt : (M : ℝ) < (2 : ℝ) ^ ℓ := by
      calc (M : ℝ) < (L : ℝ) := hL
        _ ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ_ge
        _ < (2 : ℝ) ^ ℓ := by exact_mod_cast Nat.lt_two_pow_self
    set q : Fin n → ℤ := Pi.single ⟨0, hn⟩ (M : ℤ)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have := congr_fun hq0 ⟨0, hn⟩
      simp [q, hM_pos.ne'] at this
    have hq_norm : ‖q‖ < (2 : ℝ) ^ ℓ := by
      rw [pi_norm_lt_iff (by positivity)]
      intro j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj
        rw [Int.norm_eq_abs, show q ⟨0, hn⟩ = (M : ℤ) by simp [q], Int.cast_natCast,
          abs_of_nonneg (Nat.cast_nonneg M)]
        exact hM_lt
      · simp [q, hj, pow_pos (zero_lt_two (α := ℝ)) ℓ]
    have hAq_int : (A *ᵥ (fun j ↦ (q j : ℝ))) 0 =
        ((-(if 0 ≤ c 0 then d ⟨0, hn⟩ else -d ⟨0, hn⟩) : ℤ) : ℝ) := by
      have h0 := hrel ⟨0, hn⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      have hAq0 : (A *ᵥ (fun j ↦ (q j : ℝ))) 0 = A 0 ⟨0, hn⟩ * (M : ℝ) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
        · simp [q]
        · intro j _ hj
          simp [q, hj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hAq0]
      rcases le_or_gt 0 (c 0) with hc_nonneg | hc_neg
      · have hM_cast : (M : ℝ) = (c 0 : ℝ) := by
          rw [← hK_eq_M]
          exact abs_of_nonneg (by exact_mod_cast hc_nonneg)
        split_ifs with h
        · rw [hM_cast]
          push_cast
          linarith
        · exact absurd hc_nonneg h
      · have hM_cast : (M : ℝ) = -(c 0 : ℝ) := by
          rw [← hK_eq_M]
          exact abs_of_neg (by exact_mod_cast hc_neg)
        split_ifs with h
        · exact absurd h (not_le.mpr hc_neg)
        · rw [hM_cast]
          push_cast
          linarith
    have h_zero_torus :
        ‖(fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin 1))‖ = 0 := by
      rw [norm_eq_zero]
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [Pi.zero_apply, hAq_int, AddCircle.coe_eq_zero_iff]
      exact ⟨-(if 0 ≤ c 0 then d ⟨0, hn⟩ else -d ⟨0, hn⟩), by simp⟩
    have hpos_lb : 0 < ε * (2 : ℝ) ^ (-(n : ℝ) / (1 : ℝ) * (ℓ : ℝ)) := by positivity
    linarith [hq_bound q hq_ne hq_norm]
  · -- Case `m ≥ 2`: apply Dirichlet's theorem to the remaining `m - 1` rows.
    set ι := {i : Fin m // i ≠ i₀}
    have hι_card : Fintype.card ι = m - 1 := by
      simp [ι, Fintype.card_subtype_compl]
    have hm1_pos : 0 < m - 1 := by omega
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let A' : Matrix ι (Fin n) ℝ := fun i j ↦ A i.1 j
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm1R : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr hm1_pos
    have hexp_gap : 0 < (n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ) := by
      rw [sub_pos]
      exact div_lt_div_of_pos_left hnR hm1R (Nat.cast_lt.mpr (by omega))
    set C_ratio : ℝ := (2 * K) ^ ((n : ℝ) / ((m - 1 : ℕ) : ℝ)) *
      (((m - 1 : ℕ) : ℝ) * K) / ε
    have hC_pos : 0 < C_ratio := by positivity
    have hbase_lt_one : (2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hexp_gap)
    have htend : Tendsto (fun ℓ : ℕ ↦
        ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt_one
    have hev1 : ∀ᶠ ℓ : ℕ in atTop,
        ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ <
          (2 * C_ratio)⁻¹ :=
      htend.eventually (gt_mem_nhds (inv_pos.mpr (by positivity)))
    have hev2 : ∀ᶠ ℓ : ℕ in atTop, 4 * K ≤ (2 : ℝ) ^ ℓ :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (eventually_ge_atTop (4 * K))
    obtain ⟨L, hL_prop⟩ := (hev1.and hev2).exists
    obtain ⟨ℓ, hℓ_ge, hq_bound⟩ := hL_all L
    have hℓ_ge_L : L ≤ ℓ := le_trans (le_max_left L 1) hℓ_ge
    obtain ⟨h1_L, h2_L⟩ := hL_prop
    have h2_pow : 4 * K ≤ (2 : ℝ) ^ ℓ :=
      h2_L.trans (pow_le_pow_right₀ one_le_two hℓ_ge_L)
    have h1_pow :
        ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ <
          (2 * C_ratio)⁻¹ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hbase_lt_one.le hℓ_ge_L) h1_L
    set P : ℝ := ((2 : ℝ) ^ ℓ - 1) / K
    have hP_gt_one : 1 < P := by
      rw [lt_div_iff₀ hK_pos]
      linarith
    have hP_pos : 0 < P := zero_lt_one.trans hP_gt_one
    have hhalf_le_P : (2 * K)⁻¹ * (2 : ℝ) ^ ℓ ≤ P := by
      dsimp only [P]
      rw [le_div_iff₀ hK_pos]
      have h2K : (2 * K)⁻¹ * K = 1 / 2 := by field_simp [hK_pos.ne']
      calc (2 * K)⁻¹ * (2 : ℝ) ^ ℓ * K
          = ((2 * K)⁻¹ * K) * (2 : ℝ) ^ ℓ := by ring
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ := by rw [h2K]
        _ ≤ (2 : ℝ) ^ ℓ - 1 := by linarith
    set δ : ℝ := P ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ))
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hP_pos _
    have hδ_lt_one : δ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hP_gt_one
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hnR) hm1R)
    have hδ_le_two_pow : δ ≤ (2 * K) ^ ((n : ℝ) / ((m - 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ) * (ℓ : ℝ)) := by
      have hbase : P ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤
          ((2 * K)⁻¹ * (2 : ℝ) ^ ℓ) ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le_P
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnR.le) hm1R.le)
      refine hbase.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_div, neg_neg,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 2
      ring
    have hδ_small : (((m - 1 : ℕ) : ℝ) * K) * δ <
        ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
      have hm1K_pos : 0 < ((m - 1 : ℕ) : ℝ) * K := by positivity
      calc (((m - 1 : ℕ) : ℝ) * K) * δ
          ≤ (((m - 1 : ℕ) : ℝ) * K) * ((2 * K) ^ ((n : ℝ) / ((m - 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ) * (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le_two_pow hm1K_pos.le
        _ = (ε * C_ratio) * (2 : ℝ) ^ (-(n : ℝ) / ((m - 1 : ℕ) : ℝ) * (ℓ : ℝ)) := by
            simp only [C_ratio]
            field_simp [hε.ne']
        _ = ε * (C_ratio *
              ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ) *
              (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
              ← mul_assoc ε C_ratio, mul_assoc (ε * C_ratio), ← Real.rpow_add zero_lt_two]
            congr 2
            ring
        _ < ε * (1 / 2) * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
            have hC_lt : C_ratio *
                ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ <
                  1 / 2 := by
              calc C_ratio *
                    ((2 : ℝ) ^ (-((n : ℝ) / ((m - 1 : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)))) ^ ℓ
                  < C_ratio * (2 * C_ratio)⁻¹ := mul_lt_mul_of_pos_left h1_pow hC_pos
                _ = 1 / 2 := by field_simp [hC_pos.ne']
            gcongr
        _ < ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
            have : 0 < ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by positivity
            linarith
    have hvol : 1 ≤ P ^ Fintype.card (Fin n) * δ ^ Fintype.card ι := by
      rw [hι_card, Fintype.card_fin]
      refine le_of_eq ?_
      dsimp only [δ]
      rw [← Real.rpow_natCast P n, ← Real.rpow_natCast _ (m - 1), ← Real.rpow_mul hP_pos.le,
        ← Real.rpow_add hP_pos]
      have hexp0 : (n : ℝ) + -(n : ℝ) / ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) = 0 := by
        field_simp [hm1R.ne']
        ring
      rw [hexp0, Real.rpow_zero]
    obtain ⟨q₀, p', hq₀_ne, hq₀_le, hp'_le⟩ :=
      A'.exists_int_abs_sum_mul_sub_le hP_pos.le hδ_pos.le hδ_lt_one hvol
    -- Scale `q₀` by `M = |c i₀|` so that the linear relation determines `p i₀ ∈ ℤ` exactly.
    set q : Fin n → ℤ := (M : ℤ) • q₀
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hq₀_ne
      ext j
      have hj := congr_fun hq0 j
      simp only [q, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
      exact hj.resolve_left (Int.natCast_ne_zero.mpr hM_pos.ne')
    have hq_norm : ‖q‖ < (2 : ℝ) ^ ℓ := by
      rw [pi_norm_lt_iff (by positivity)]
      intro j
      calc ‖q j‖ = |(M : ℝ) * (q₀ j : ℝ)| := by simp [q, Int.norm_eq_abs]
        _ = K * |(q₀ j : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M), hK_eq_M]
        _ ≤ K * P := mul_le_mul_of_nonneg_left (hq₀_le j) hK_pos.le
        _ = (2 : ℝ) ^ ℓ - 1 := mul_div_cancel₀ _ hK_pos.ne'
        _ < (2 : ℝ) ^ ℓ := by linarith
    set sgn : ℤ := if 0 ≤ c i₀ then 1 else -1
    have hsgn_mul : sgn * c i₀ = (M : ℤ) := by
      rcases le_or_gt 0 (c i₀) with h | h
      · simp [sgn, h, M, Int.ofNat_natAbs_of_nonneg h]
      · simp [sgn, not_le.mpr h, M, Int.ofNat_natAbs_of_nonpos h.le]
    set N₀ : ℤ := -∑ j : Fin n, d j * q₀ j - ∑ i : ι, c i.1 * p' i
    set p₀ : ℤ := sgn * N₀
    have hcp₀ : c i₀ * p₀ = (M : ℤ) * N₀ := by
      calc c i₀ * p₀ = (sgn * c i₀) * N₀ := by dsimp [p₀]; ring
        _ = (M : ℤ) * N₀ := by rw [hsgn_mul]
    set p : Fin m → ℤ := fun i ↦ if h : i = i₀ then p₀ else (M : ℤ) * p' ⟨i, h⟩
    have hp_eq : ∀ i : Fin m,
        |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)| ≤ (((m - 1 : ℕ) : ℝ) * K) * δ := by
      intro i
      by_cases hi : i = i₀
      · subst i
        have hsum_split := Finset.add_sum_erase Finset.univ
          (fun k : Fin m ↦ (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ)))
          (Finset.mem_univ i₀)
        have hrel_p : ∑ k : Fin m, (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hlin q]
          have hint_zero : (-∑ j : Fin n, d j * q j - ∑ k : Fin m, c k * p k : ℤ) = 0 := by
            have hq_sum : ∑ j : Fin n, d j * q j = (M : ℤ) * ∑ j : Fin n, d j * q₀ j := by
              simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hp_split := Finset.add_sum_erase Finset.univ (fun k : Fin m ↦ c k * p k)
              (Finset.mem_univ i₀)
            have hp_erase : ∑ k ∈ Finset.univ.erase i₀, c k * p k =
                (M : ℤ) * ∑ k : ι, c k.1 * p' k := by
              rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
              have hcard : ∀ k : {x // x ∈ Finset.univ.erase i₀}, k.1 ≠ i₀ :=
                fun k ↦ (Finset.mem_erase.mp k.2).1
              let e : {x // x ∈ Finset.univ.erase i₀} ≃ ι :=
                { toFun := fun k ↦ ⟨k.1, hcard k⟩
                  invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              rw [Finset.mul_sum]
              refine Fintype.sum_equiv e _ _ fun k ↦ ?_
              have hpk : p k.1 = (M : ℤ) * p' ⟨k.1, hcard k⟩ := by
                simp only [p]
                split_ifs with h
                · exact absurd h (hcard k)
                · rfl
              simp only [hpk, e, Equiv.coe_fn_mk]
              ring
            have hpi₀ : p i₀ = p₀ := by simp [p]
            rw [hpi₀, hcp₀] at hp_split
            dsimp only [N₀] at hp_split
            linarith [hp_split, hp_erase, hq_sum]
          have : ((-∑ j : Fin n, d j * q j - ∑ k : Fin m, c k * p k : ℤ) : ℝ) = 0 := by
            exact_mod_cast hint_zero
          push_cast at this ⊢
          linarith
        have herase_bound :
            |∑ k ∈ Finset.univ.erase i₀,
              (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ))| ≤
              ((m - 1 : ℕ) : ℝ) * (K * (K * δ)) := by
          calc |∑ k ∈ Finset.univ.erase i₀,
                (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ))|
              ≤ ∑ k ∈ Finset.univ.erase i₀,
                  |(c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.univ.erase i₀, K * (K * δ) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
                rw [abs_mul]
                refine mul_le_mul (hi₀_max k (Finset.mem_univ k)) ?_ (abs_nonneg _) hK_pos.le
                have hpk : p k = (M : ℤ) * p' ⟨k, hkne⟩ := by
                  simp only [p]
                  split_ifs with h
                  · exact absurd h hkne
                  · rfl
                have hAqk : (A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ) =
                    (M : ℝ) * (∑ j : Fin n, A' ⟨k, hkne⟩ j * (q₀ j : ℝ) - (p' ⟨k, hkne⟩ : ℝ)) := by
                  simp only [Matrix.mulVec, dotProduct, q, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
                    Int.cast_natCast, hpk, A']
                  rw [mul_sub, Finset.mul_sum]
                  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring) rfl
                rw [hAqk, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), hK_eq_M]
                exact mul_le_mul_of_nonneg_left (hp'_le ⟨k, hkne⟩) (Nat.cast_nonneg M)
            _ = ((m - 1 : ℕ) : ℝ) * (K * (K * δ)) := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        have hci₀_eq :
            |(c i₀ : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) i₀ - (p i₀ : ℝ))| =
              |∑ k ∈ Finset.univ.erase i₀,
                (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ))| := by
          rw [← abs_neg]
          congr 1
          linarith [hsum_split, hrel_p]
        rw [abs_mul] at hci₀_eq
        have hmul_le : K * |(A *ᵥ (fun j ↦ (q j : ℝ))) i₀ - (p i₀ : ℝ)| ≤
            K * ((((m - 1 : ℕ) : ℝ) * K) * δ) := by
          calc K * |(A *ᵥ (fun j ↦ (q j : ℝ))) i₀ - (p i₀ : ℝ)|
              = |∑ k ∈ Finset.univ.erase i₀,
                  (c k : ℝ) * ((A *ᵥ (fun j ↦ (q j : ℝ))) k - (p k : ℝ))| := hci₀_eq
            _ ≤ ((m - 1 : ℕ) : ℝ) * (K * (K * δ)) := herase_bound
            _ = K * ((((m - 1 : ℕ) : ℝ) * K) * δ) := by ring
        exact le_of_mul_le_mul_left hmul_le hK_pos
      · have hpk : p i = (M : ℤ) * p' ⟨i, hi⟩ := by simp [p, hi]
        have hAqi : (A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ) =
            (M : ℝ) * (∑ j : Fin n, A' ⟨i, hi⟩ j * (q₀ j : ℝ) - (p' ⟨i, hi⟩ : ℝ)) := by
          simp only [Matrix.mulVec, dotProduct, q, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
            Int.cast_natCast, hpk, A']
          rw [mul_sub, Finset.mul_sum]
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring) rfl
        calc |(A *ᵥ (fun j ↦ (q j : ℝ))) i - (p i : ℝ)|
            = K * |∑ j : Fin n, A' ⟨i, hi⟩ j * (q₀ j : ℝ) - (p' ⟨i, hi⟩ : ℝ)| := by
              rw [hAqi, abs_mul, abs_of_nonneg (Nat.cast_nonneg M), hK_eq_M]
          _ ≤ K * δ := mul_le_mul_of_nonneg_left (hp'_le ⟨i, hi⟩) hK_pos.le
          _ ≤ (((m - 1 : ℕ) : ℝ) * K) * δ := by
              have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hm1_pos
              nlinarith [mul_pos hK_pos hδ_pos]
    have htorus_lt :
        ‖(fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m))‖ <
          ε * (2 : ℝ) ^ (-(n : ℝ) / (m : ℝ) * (ℓ : ℝ)) := by
      rw [norm_unitAddTorus_lt_iff hm _ (by positivity)]
      exact fun i ↦ ⟨p i, (hp_eq i).trans_lt hδ_small⟩
    exact not_le_of_gt htorus_lt (hq_bound q hq_ne hq_norm)

/-- Every non-singular matrix `A` (in the sense of `IsNonSingularMatrix`) satisfies the maximal
transpose-rank condition `rk_ℤ({}^t A ℤ^m + ℤ^n) = m + n`. -/
theorem hasMaximalTransposeRank_of_isNonSingularMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNonSingularMatrix A) :
    HasMaximalTransposeRank A := by
  obtain ⟨ε, hε, hinf⟩ := (isNonSingularMatrix_iff_exists_infinite_returnSet A).mp hA
  refine hasMaximalTransposeRank_of_not_singular (A := A) hm hn ⟨ε, hε, fun L ↦ ?_⟩
  obtain ⟨ℓ, hℓ_mem, hℓ_gt⟩ := Set.infinite_iff_exists_gt.mp hinf (max L 1)
  exact ⟨ℓ, by omega, hℓ_mem.2⟩

private lemma card_Icc_neg_natCast (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

/-- Weyl's exponential-sum decay along the box sequence $[-N, N]^n \subset \mathbb{Z}^n$:
if $G({}^t A) = {}^t A \mathbb{Z}^m + \mathbb{Z}^n$ has maximal rank $m + n$ over $\mathbb{Z}$,
then for every nonzero character $c \in \mathbb{Z}^m \setminus \{0\}$, the normalized Weyl
exponential sum $\frac{1}{(2N + 1)^n} \sum_{\|q\| \le N} e^{2\pi i (c \cdot A q)}$ converges to
$0$ as $N \to \infty$. -/
theorem weyl_exp_sum_tendsto_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    {c : Fin m → ℤ} (hc : c ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦
      (((Finset.Icc (-(N : ℤ)) N).card ^ n : ℂ)⁻¹) *
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
          UnitAddTorus.mFourier c
            (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)))
      Filter.atTop (nhds 0) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let α : Fin n → ℝ := fun j ↦ ∑ i : Fin m, (c i : ℝ) * A i j
  let z : Fin n → ℂ := fun j ↦ Complex.exp (2 * π * Complex.I * (α j : ℂ))
  have hz_norm : ∀ j : Fin n, ‖z j‖ = 1 := fun j ↦ by
    simp only [z]
    have : 2 * (π : ℂ) * Complex.I * (α j : ℂ) = ((2 * π * α j : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hz_ne_zero : ∀ j : Fin n, z j ≠ 0 := fun j ↦ Complex.exp_ne_zero _
  -- There exists at least one coordinate `j₀` where `α j₀ ∉ ℤ`, i.e., `z j₀ ≠ 1`.
  have hex_j₀ : ∃ j₀ : Fin n, z j₀ ≠ 1 := by
    by_contra! hall
    have hd_ex : ∀ j : Fin n, ∃ k : ℤ, α j + (k : ℝ) = 0 := fun j ↦ by
      have hj := hall j
      simp only [z, Complex.exp_eq_one_iff] at hj
      obtain ⟨k, hk⟩ := hj
      refine ⟨-k, ?_⟩
      have h2pi : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hα_eq : (α j : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
      have hα_real : α j = (k : ℝ) := by exact_mod_cast hα_eq
      push_cast
      linarith
    choose d hd using hd_ex
    exact hc (hA c d hd).1
  obtain ⟨j₀, hj₀_ne⟩ := hex_j₀
  have hdenom_pos : 0 < ‖z j₀ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hj₀_ne)
  -- Express each character evaluation as a product over `j : Fin n`.
  have hchar (q : Fin n → ℤ) :
      UnitAddTorus.mFourier c (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)) =
        ∏ j : Fin n, z j ^ q j := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]
    have hprod : ∏ j : Fin n, z j ^ q j =
        Complex.exp (∑ j : Fin n, 2 * (π : ℂ) * Complex.I * (α j : ℂ) * (q j : ℂ)) := by
      simp only [z, ← Complex.exp_int_mul, ← Complex.exp_sum]
      refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hprod]
    refine congrArg Complex.exp ?_
    change ∑ i : Fin m, (2 * (π : ℂ) * Complex.I * (c i : ℂ) *
      ((∑ j : Fin n, A i j * (q j : ℝ) : ℝ) : ℂ)) / 1 =
      ∑ j : Fin n, 2 * (π : ℂ) * Complex.I *
        ((∑ i : Fin m, (c i : ℤ) * A i j : ℝ) : ℂ) * (q j : ℂ)
    simp only [div_one]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  -- Bound the 1D exponential sum at `j₀` by `2 / ‖z j₀ - 1‖`.
  have h1d_bound (N : ℕ) :
      ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j₀ ^ k‖ ≤ 2 / ‖z j₀ - 1‖ := by
    have hshift : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j₀ ^ k =
        z j₀ ^ (-(N : ℤ)) * ∑ m ∈ Finset.range (2 * N + 1), z j₀ ^ m := by
      have hbij : Finset.Icc (-(N : ℤ)) N =
          (Finset.range (2 * N + 1)).map
            ⟨fun m : ℕ ↦ (m : ℤ) - (N : ℤ),
              sub_left_injective.comp Nat.cast_injective⟩ := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(k + N).toNat, by omega,
          by simp only [Function.Embedding.coeFn_mk]; omega⟩, ?_⟩
        rintro ⟨m, hm, rfl⟩
        simp only [Function.Embedding.coeFn_mk]
        have hm' : (m : ℤ) ≤ 2 * (N : ℤ) := by exact_mod_cast Nat.le_of_lt_succ hm
        exact ⟨by linarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)], by linarith⟩
      rw [hbij, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Function.Embedding.coeFn_mk, sub_eq_neg_add, zpow_add₀ (hz_ne_zero j₀), zpow_natCast]
    have hgeom : (z j₀ - 1) * ∑ m ∈ Finset.range (2 * N + 1), z j₀ ^ m =
        z j₀ ^ (2 * N + 1) - 1 :=
      mul_geom_sum _ _
    have hnorm_geom : ‖∑ m ∈ Finset.range (2 * N + 1), z j₀ ^ m‖ ≤ 2 / ‖z j₀ - 1‖ := by
      rw [le_div_iff₀ hdenom_pos, mul_comm, ← norm_mul, hgeom]
      calc ‖z j₀ ^ (2 * N + 1) - 1‖ ≤ ‖z j₀ ^ (2 * N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz_norm j₀, one_pow, norm_one]; norm_num
    rw [hshift, norm_mul, norm_zpow, hz_norm j₀, one_zpow, one_mul]
    exact hnorm_geom
  -- Combine coordinate-wise bounds into `O(1 / (2N + 1))`.
  have hnorm_bound (N : ℕ) :
      ‖(((Finset.Icc (-(N : ℤ)) N).card ^ n : ℂ)⁻¹) *
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
          UnitAddTorus.mFourier c
            (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))‖ ≤
        (2 / ‖z j₀ - 1‖) * ((2 * (N : ℝ) + 1)⁻¹) := by
    simp_rw [hchar]
    rw [← Finset.prod_univ_sum (f := fun j (a : ℤ) ↦ z j ^ a), norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast, norm_prod, card_Icc_neg_natCast]
    have h2N1_pos : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have herase_le : ∏ j ∈ Finset.univ.erase j₀, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j ^ k‖ ≤
        ((2 * N + 1 : ℕ) : ℝ) ^ (n - 1) := by
      calc ∏ j ∈ Finset.univ.erase j₀, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j ^ k‖
          ≤ ∏ _j ∈ Finset.univ.erase j₀, ((2 * N + 1 : ℕ) : ℝ) := by
            gcongr with j _
            calc ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j ^ k‖
                ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖z j ^ k‖ := norm_sum_le _ _
              _ = ((2 * N + 1 : ℕ) : ℝ) := by
                  simp only [norm_zpow, hz_norm j, one_zpow, Finset.sum_const,
                    card_Icc_neg_natCast, nsmul_eq_mul, mul_one]
        _ = ((2 * N + 1 : ℕ) : ℝ) ^ (n - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
    have hpow_split : ((2 * N + 1 : ℕ) : ℝ) ^ n =
        ((2 * N + 1 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    calc (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ *
          (‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j₀ ^ k‖ *
            ∏ j ∈ Finset.univ.erase j₀, ‖∑ k ∈ Finset.Icc (-(N : ℤ)) N, z j ^ k‖)
        ≤ (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ *
            ((2 / ‖z j₀ - 1‖) * ((2 * N + 1 : ℕ) : ℝ) ^ (n - 1)) := by
          gcongr
          exact h1d_bound N
      _ = (2 / ‖z j₀ - 1‖) * (((2 * N + 1 : ℕ) : ℝ)⁻¹) := by
          rw [hpow_split, mul_inv]
          field_simp [h2N1_pos.ne']
      _ = (2 / ‖z j₀ - 1‖) * ((2 * (N : ℝ) + 1)⁻¹) := by
          push_cast
          ring
  refine squeeze_zero_norm hnorm_bound ?_
  have htend_inv : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))
  simpa using htend_inv.const_mul (2 / ‖z j₀ - 1‖)

private noncomputable def empiricalAvg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (N : ℕ) (f : UnitAddTorus (Fin m) → ℂ) : ℂ :=
  (((Finset.Icc (-(N : ℤ)) N).card ^ n : ℂ)⁻¹) *
    ∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
      f (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))

private lemma norm_empiricalAvg_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (N : ℕ) (f : C(UnitAddTorus (Fin m), ℂ)) :
    ‖empiricalAvg A N f‖ ≤ ‖f‖ := by
  dsimp only [empiricalAvg]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < ((Finset.Icc (-(N : ℤ)) N).card : ℝ) ^ n := by
    rw [card_Icc_neg_natCast]
    positivity
  calc (((Finset.Icc (-(N : ℤ)) N).card : ℝ) ^ n)⁻¹ *
        ‖∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
          f (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle))‖
      ≤ (((Finset.Icc (-(N : ℤ)) N).card : ℝ) ^ n)⁻¹ *
          ∑ _q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N), ‖f‖ := by
        gcongr
        exact norm_sum_le_of_le _ fun q _ ↦ f.norm_coe_le_norm _
    _ = ‖f‖ := by
        rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ hcard_pos.ne']

private lemma integral_mFourier_eq_zero {m : ℕ} {c : Fin m → ℤ} (hc : c ≠ 0) :
    ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier c x = 0 := by
  have h1 : ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier c x =
      UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin m) ↦ (1 : ℂ)) (-c) := by
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [h1]
  have horth := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin m))) 0 c
  rw [ContinuousMap.inner_toLp, UnitAddTorus.mFourier_zero] at horth
  split_ifs at horth with h
  · exact absurd h.symm hc
  · simpa [UnitAddTorus.mFourierCoeff] using horth

private lemma tendsto_empiricalAvg_continuous {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    (f : C(UnitAddTorus (Fin m), ℂ)) :
    Tendsto (fun N : ℕ ↦ empiricalAvg A N f) atTop (nhds (∫ x : UnitAddTorus (Fin m), f x)) := by
  have hint_cont (g : C(UnitAddTorus (Fin m), ℂ)) :
      Integrable g (volume : Measure (UnitAddTorus (Fin m))) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have htrig : ∀ P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m))),
      Tendsto (fun N : ℕ ↦ empiricalAvg A N P) atTop
        (nhds (∫ x : UnitAddTorus (Fin m), P x)) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨c, rfl⟩ := hg
      by_cases hc : c = 0
      · subst hc
        have heq1 : ∀ N : ℕ, empiricalAvg A N (UnitAddTorus.mFourier 0) = 1 := fun N ↦ by
          dsimp only [empiricalAvg]
          have hcard_pos : (((2 * N + 1 : ℕ) ^ n : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by positivity)
          simp only [UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply,
            Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, card_Icc_neg_natCast, nsmul_eq_mul, mul_one, ← Nat.cast_pow,
            inv_mul_cancel₀ hcard_pos]
        have hint1 : ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier (0 : Fin m → ℤ) x = 1 := by
          simp [UnitAddTorus.mFourier_zero]
        simp_rw [heq1, hint1]
        exact tendsto_const_nhds
      · rw [integral_mFourier_eq_zero hc]
        exact weyl_exp_sum_tendsto_zero hm hn hA hc
    | zero =>
      simp only [empiricalAvg, ContinuousMap.coe_zero, Pi.zero_apply, Finset.sum_const_zero,
        mul_zero, integral_zero]
      exact tendsto_const_nhds
    | add u v _ _ ihu ihv =>
      have hlin1 : ∀ N : ℕ, empiricalAvg A N (u + v) =
          empiricalAvg A N u + empiricalAvg A N v := fun N ↦ by
        dsimp only [empiricalAvg]
        simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
      have hint_add : ∫ x : UnitAddTorus (Fin m), (u + v) x =
          (∫ x : UnitAddTorus (Fin m), u x) + (∫ x : UnitAddTorus (Fin m), v x) :=
        integral_add (hint_cont u) (hint_cont v)
      rw [hint_add]
      exact (ihu.add ihv).congr fun N ↦ (hlin1 N).symm
    | smul a u _ ihu =>
      have hlin1 : ∀ N : ℕ, empiricalAvg A N (a • u) = a * empiricalAvg A N u := fun N ↦ by
        dsimp only [empiricalAvg]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      have hint_smul : ∫ x : UnitAddTorus (Fin m), (a • u) x =
          a * ∫ x : UnitAddTorus (Fin m), u x :=
        integral_const_mul a (u : UnitAddTorus (Fin m) → ℂ)
      rw [hint_smul]
      exact (ihu.const_mul a).congr fun N ↦ (hlin1 N).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf_mem : f ∈
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨P, hP_span, hP_dist⟩ :=
    Metric.mem_closure_iff.mp hf_mem (ε / 3) (by positivity)
  rw [dist_comm] at hP_dist
  have hP_ev := (Metric.tendsto_nhds.mp (htrig P hP_span)) (ε / 3) (by positivity)
  filter_upwards [hP_ev] with N hN
  have h1 : dist (empiricalAvg A N f) (empiricalAvg A N P) ≤ ‖f - P‖ := by
    rw [dist_eq_norm]
    have hdiff : empiricalAvg A N f - empiricalAvg A N P = empiricalAvg A N (f - P) := by
      dsimp only [empiricalAvg]
      simp [Finset.sum_sub_distrib, mul_sub]
    rw [hdiff]
    exact norm_empiricalAvg_le A N (f - P)
  have h2 : dist (∫ x, P x) (∫ x, f x) ≤ ‖f - P‖ := by
    rw [dist_eq_norm, ← integral_sub (hint_cont P) (hint_cont f)]
    calc ‖∫ x, (P - f) x‖ ≤ ∫ x, ‖(P - f) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : UnitAddTorus (Fin m), ‖f - P‖ := by
          refine integral_mono (hint_cont (P - f)).norm (integrable_const _) fun x ↦ ?_
          rw [ContinuousMap.sub_apply, norm_sub_rev]
          exact (f - P).norm_coe_le_norm x
      _ = ‖f - P‖ := by simp
  have hdist_norm : ‖f - P‖ < ε / 3 := by
    rw [dist_eq_norm, norm_sub_rev] at hP_dist
    exact hP_dist
  calc dist (empiricalAvg A N f) (∫ x, f x)
      ≤ dist (empiricalAvg A N f) (empiricalAvg A N P) +
          dist (empiricalAvg A N P) (∫ x, P x) +
          dist (∫ x, P x) (∫ x, f x) := dist_triangle4 _ _ _ _
    _ ≤ ‖f - P‖ + dist (empiricalAvg A N P) (∫ x, P x) + ‖f - P‖ := by gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendsto_empiricalAvg_real {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    (g : C(UnitAddTorus (Fin m), ℝ)) :
    Tendsto (fun N : ℕ ↦
      (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ *
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
          g (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)))
      atTop (nhds (∫ x : UnitAddTorus (Fin m), g x)) := by
  let gC : C(UnitAddTorus (Fin m), ℂ) :=
    ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hC := tendsto_empiricalAvg_continuous hm hn hA gC
  have hre : Tendsto (fun N : ℕ ↦ (empiricalAvg A N gC).re) atTop
      (nhds (∫ x : UnitAddTorus (Fin m), gC x).re) :=
    (Complex.continuous_re.tendsto _).comp hC
  have hlhs : (fun N : ℕ ↦ (empiricalAvg A N gC).re) = fun N : ℕ ↦
      (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ *
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N),
          g (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)) := by
    ext N
    dsimp only [empiricalAvg, gC, ContinuousMap.coe_mk]
    rw [card_Icc_neg_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs : (∫ x : UnitAddTorus (Fin m), gC x).re = ∫ x : UnitAddTorus (Fin m), g x := by
    have hint_g : Integrable g (volume : Measure (UnitAddTorus (Fin m))) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    change (∫ x : UnitAddTorus (Fin m), Complex.ofRealCLM (g x)).re = _
    rw [Complex.ofRealCLM.integral_comp_comm hint_g]
    rfl
  rwa [hlhs, hrhs] at hre

private noncomputable def tentLower {m : ℕ} (x₀ : UnitAddTorus (Fin m)) (r δ : ℝ) :
    C(UnitAddTorus (Fin m), ℝ) where
  toFun x := ∏ i : Fin m, max 0 (min 1 ((r - dist (x i) (x₀ i)) / δ))
  continuous_toFun := by fun_prop

private noncomputable def tentUpper {m : ℕ} (x₀ : UnitAddTorus (Fin m)) (r δ : ℝ) :
    C(UnitAddTorus (Fin m), ℝ) where
  toFun x := ∏ i : Fin m, max 0 (min 1 ((r + δ - dist (x i) (x₀ i)) / δ))
  continuous_toFun := by fun_prop

private lemma prod_le_one_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
        ≤ 1 * ∏ i ∈ s, f i :=
          mul_le_mul_of_nonneg_right (h1 a (Finset.mem_insert_self a s)) hprod_nonneg
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hprod_le

private lemma tentLower_nonneg {m : ℕ} (x₀ : UnitAddTorus (Fin m)) (r δ : ℝ)
    (x : UnitAddTorus (Fin m)) : 0 ≤ tentLower x₀ r δ x := by
  change 0 ≤ ∏ i : Fin m, max 0 (min 1 ((r - dist (x i) (x₀ i)) / δ))
  exact Finset.prod_nonneg fun _ _ ↦ le_max_left _ _

private lemma tentLower_le_indicator {m : ℕ} (hm : 1 ≤ m) (x₀ : UnitAddTorus (Fin m))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x : UnitAddTorus (Fin m)) :
    tentLower x₀ r δ x ≤ (Metric.ball x₀ r).indicator (1 : UnitAddTorus (Fin m) → ℝ) x := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_cases hx : x ∈ Metric.ball x₀ r
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    change ∏ i : Fin m, max 0 (min 1 ((r - dist (x i) (x₀ i)) / δ)) ≤ 1
    exact prod_le_one_finset Finset.univ (fun _ _ ↦ le_max_left _ _)
      (fun _ _ ↦ max_le zero_le_one (min_le_left _ _))
  · rw [Set.indicator_of_notMem hx]
    rw [Metric.mem_ball, dist_pi_lt_iff hr, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have hle : (r - dist (x i) (x₀ i)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hi]) hδ.le
    have hfactor : max 0 (min 1 ((r - dist (x i) (x₀ i)) / δ)) = 0 :=
      max_eq_left ((min_le_right _ _).trans hle)
    change ∏ i : Fin m, max 0 (min 1 ((r - dist (x i) (x₀ i)) / δ)) ≤ 0
    exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) hfactor)

private lemma indicator_le_tentUpper {m : ℕ} (hm : 1 ≤ m) (x₀ : UnitAddTorus (Fin m))
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x : UnitAddTorus (Fin m)) :
    (Metric.ball x₀ r).indicator (1 : UnitAddTorus (Fin m) → ℝ) x ≤ tentUpper x₀ r δ x := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_cases hx : x ∈ Metric.ball x₀ r
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
    change 1 ≤ ∏ i : Fin m, max 0 (min 1 ((r + δ - dist (x i) (x₀ i)) / δ))
    refine le_of_eq (Finset.prod_eq_one fun i _ ↦ ?_).symm
    have h1 : 1 ≤ (r + δ - dist (x i) (x₀ i)) / δ := by
      rw [le_div_iff₀ hδ]
      linarith [hx i]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hx]
    change 0 ≤ ∏ i : Fin m, max 0 (min 1 ((r + δ - dist (x i) (x₀ i)) / δ))
    exact Finset.prod_nonneg fun _ _ ↦ le_max_left _ _

private lemma tentUpper_le_one {m : ℕ} (x₀ : UnitAddTorus (Fin m)) (r δ : ℝ)
    (x : UnitAddTorus (Fin m)) : tentUpper x₀ r δ x ≤ 1 := by
  change ∏ i : Fin m, max 0 (min 1 ((r + δ - dist (x i) (x₀ i)) / δ)) ≤ 1
  exact prod_le_one_finset Finset.univ (fun _ _ ↦ le_max_left _ _)
    (fun _ _ ↦ max_le zero_le_one (min_le_left _ _))

private lemma measure_dist_eq_zero_unitAddCircle (y₀ : UnitAddCircle) (r : ℝ) :
    AddCircle.haarAddCircle {y : UnitAddCircle | dist y y₀ = r} = 0 := by
  have hsub : {y : UnitAddCircle | dist y y₀ = r} ⊆
      {y₀ + (r : UnitAddCircle), y₀ - (r : UnitAddCircle)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, dist_eq_norm] at hy
    have hr_nonneg : 0 ≤ r := hy ▸ norm_nonneg _
    by_cases hr_half : r ≤ 1 / 2
    · obtain ⟨s₀, hs₀, hs₀_eq⟩ := AddCircle.eq_coe_Ioc (y - y₀)
      set s : ℝ := if s₀ ≤ 1 / 2 then s₀ else s₀ - 1
      have hs_mem : s ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
        dsimp only [s]
        split_ifs with h
        · exact ⟨by linarith [hs₀.1], h⟩
        · exact ⟨by linarith [not_le.mp h], by linarith [hs₀.2]⟩
      have habs_le : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
      have hs_eq : (s : UnitAddCircle) = y - y₀ := by
        dsimp only [s]
        split_ifs with h
        · exact hs₀_eq
        · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hs₀_eq]
      have hnorm_s : ‖(s : UnitAddCircle)‖ = |s| := by
        refine le_antisymm ((norm_unitAddCircle_le_abs_sub_int s 0).trans (by simp)) ?_
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        by_contra! hlt
        have hlt' : ‖(s : UnitAddCircle)‖ < |s| := by linarith
        obtain ⟨k, hk⟩ := norm_unitAddCircle_lt_iff.mp hlt'
        have hk0 : k = 0 := by
          rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
            have := abs_lt.mp hk
            linarith [hs_mem.1]
          · rfl
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            have := abs_lt.mp hk
            linarith [hs_mem.2]
        subst hk0
        simp only [Int.cast_zero, sub_zero] at hk
        linarith
      rw [← hs_eq, hnorm_s] at hy
      have hy_eq : y = y₀ + (s : UnitAddCircle) := by
        rw [hs_eq, add_sub_cancel]
      rcases abs_eq hr_nonneg |>.mp hy with hs_r | hs_nr
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        rw [hy_eq, hs_r]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        rw [hy_eq, hs_nr, AddCircle.coe_neg, ← sub_eq_add_neg]
    · exfalso
      have hhalf : ‖y - y₀‖ ≤ 1 / 2 := by
        obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y - y₀)
        rw [← ht]
        exact norm_unitAddCircle_le_half t
      linarith
  refine measure_mono_null hsub ?_
  have hsingle (z : UnitAddCircle) : AddCircle.haarAddCircle {z} = 0 := by
    have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol_eq]
    have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
    have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' {z} ∩ Set.Ioc 0 (0 + 1) =
        {(AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)} := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hz, ht⟩
        have h1 : AddCircle.equivIoc (1 : ℝ) 0 z = ⟨t, ht⟩ := by
          rw [← hz]
          exact AddCircle.equivIoc_coe_eq ht
        exact congrArg Subtype.val h1.symm
      · rintro rfl
        exact ⟨AddCircle.coe_equivIoc, (AddCircle.equivIoc (1 : ℝ) 0 z).2⟩
    have hsing : MeasurableSet ({z} : Set (AddCircle (1 : ℝ))) :=
      isClosed_singleton.measurableSet
    have hmk_meas :
        MeasurableSet ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ⁻¹' {z}) :=
      hsing.preimage (AddCircle.continuous_mk' (1 : ℝ)).measurable
    have hm1 := hmp.measure_preimage hsing.nullMeasurableSet
    rw [← hm1, Measure.restrict_apply hmk_meas, hpre, Real.volume_singleton]
  have hzero : AddCircle.haarAddCircle {y₀ + (r : UnitAddCircle)} +
      AddCircle.haarAddCircle {y₀ - (r : UnitAddCircle)} = 0 := by simp [hsingle]
  exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq hzero)

private lemma ae_ne_dist_unitAddTorus {m : ℕ} (x₀ : UnitAddTorus (Fin m)) (r : ℝ) :
    ∀ᵐ x : UnitAddTorus (Fin m), ∀ i : Fin m, dist (x i) (x₀ i) ≠ r := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin m) ↦ x i) volume
      AddCircle.haarAddCircle := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact measurePreserving_eval (fun _ : Fin m ↦ AddCircle.haarAddCircle) i
  have hmeas : MeasurableSet {y : UnitAddCircle | dist y (x₀ i) = r} :=
    isClosed_eq (continuous_id.dist continuous_const) continuous_const |>.measurableSet
  have hnull : volume {x : UnitAddTorus (Fin m) | dist (x i) (x₀ i) = r} = 0 := by
    change volume
      ((fun x : UnitAddTorus (Fin m) ↦ x i) ⁻¹' {y : UnitAddCircle | dist y (x₀ i) = r}) = 0
    rw [hmp.measure_preimage hmeas.nullMeasurableSet]
    exact measure_dist_eq_zero_unitAddCircle (x₀ i) r
  exact ae_iff.mpr (by simpa [Classical.not_not] using hnull)

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 1)) :
    Tendsto (fun k : ℕ ↦ ∏ i ∈ s, f i k) atTop (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_integral_tentLower {m : ℕ} (hm : 1 ≤ m) (x₀ : UnitAddTorus (Fin m))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ ∫ x : UnitAddTorus (Fin m), tentLower x₀ r (r / (k + 2)) x)
      atTop (nhds ((volume : Measure (UnitAddTorus (Fin m))).real (Metric.ball x₀ r))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← integral_indicator_one Metric.isOpen_ball.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun k ↦ (tentLower x₀ r (r / (k + 2))).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (1 : ℝ)) ?_
  · rw [Real.norm_of_nonneg (tentLower_nonneg x₀ r _ x)]
    exact (tentLower_le_indicator hm x₀ hr (by positivity) x).trans
      (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
  · filter_upwards [ae_ne_dist_unitAddTorus x₀ r] with x hx
    by_cases hxB : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxB, Pi.one_apply]
      rw [Metric.mem_ball, dist_pi_lt_iff hr] at hxB
      have hfactor : ∀ i : Fin m,
          Tendsto (fun k : ℕ ↦
            max 0 (min 1 ((r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2)))))
            atTop (nhds 1) := fun i ↦ by
        have hpos : 0 < r - dist (x i) (x₀ i) := sub_pos.mpr (hxB i)
        have htend_div : Tendsto (fun k : ℕ ↦
            (r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2))) atTop atTop := by
          have heq : (fun k : ℕ ↦ (r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2))) =
              fun k : ℕ ↦ ((r - dist (x i) (x₀ i)) / r) * ((k : ℝ) + 2) := by
            ext k; field_simp [hr.ne']
          rw [heq]
          exact Tendsto.const_mul_atTop (div_pos hpos hr)
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        have hev1 : ∀ᶠ k : ℕ in atTop,
            max 0 (min 1 ((r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2)))) = 1 := by
          filter_upwards [htend_div.eventually (eventually_ge_atTop 1)] with k hk
          rw [min_eq_left hk, max_eq_right zero_le_one]
        exact tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm)
      change Tendsto (fun k : ℕ ↦
        ∏ i : Fin m, max 0 (min 1 ((r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2))))) atTop (nhds 1)
      exact tendsto_prod_finset Finset.univ fun i _ ↦ hfactor i
    · rw [Set.indicator_of_notMem hxB]
      rw [Metric.mem_ball, dist_pi_lt_iff hr, not_forall] at hxB
      obtain ⟨i, hi⟩ := hxB
      have hgt : r < dist (x i) (x₀ i) := lt_of_le_of_ne (not_lt.mp hi) (hx i).symm
      have hev0 : ∀ᶠ k : ℕ in atTop, tentLower x₀ r (r / ((k : ℝ) + 2)) x = 0 := by
        refine Eventually.of_forall fun k ↦ ?_
        have hδ : 0 < r / ((k : ℝ) + 2) := by positivity
        have hle : (r - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        change ∏ j : Fin m, max 0 (min 1 ((r - dist (x j) (x₀ j)) / (r / ((k : ℝ) + 2)))) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (max_eq_left ((min_le_right _ _).trans hle))
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

private lemma tendsto_integral_tentUpper {m : ℕ} (hm : 1 ≤ m) (x₀ : UnitAddTorus (Fin m))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ ∫ x : UnitAddTorus (Fin m), tentUpper x₀ r (r / (k + 2)) x)
      atTop (nhds ((volume : Measure (UnitAddTorus (Fin m))).real (Metric.ball x₀ r))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [← integral_indicator_one Metric.isOpen_ball.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun k ↦ (tentUpper x₀ r (r / (k + 2))).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const (1 : ℝ)) ?_
  · rw [Real.norm_of_nonneg
      (by change 0 ≤ ∏ i : Fin m, _; exact Finset.prod_nonneg fun _ _ ↦ le_max_left _ _)]
    exact tentUpper_le_one x₀ r _ x
  · filter_upwards [ae_ne_dist_unitAddTorus x₀ r] with x hx
    by_cases hxB : x ∈ Metric.ball x₀ r
    · rw [Set.indicator_of_mem hxB, Pi.one_apply]
      have hev1 : ∀ᶠ k : ℕ in atTop, tentUpper x₀ r (r / ((k : ℝ) + 2)) x = 1 :=
        Eventually.of_forall fun k ↦ by
          have := indicator_le_tentUpper hm x₀ hr (by positivity : 0 < r / ((k : ℝ) + 2)) x
          rw [Set.indicator_of_mem hxB, Pi.one_apply] at this
          exact le_antisymm (tentUpper_le_one x₀ r _ x) this
      exact tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm)
    · rw [Set.indicator_of_notMem hxB]
      rw [Metric.mem_ball, dist_pi_lt_iff hr, not_forall] at hxB
      obtain ⟨i, hi⟩ := hxB
      have hgt : r < dist (x i) (x₀ i) := lt_of_le_of_ne (not_lt.mp hi) (hx i).symm
      have hev0 : ∀ᶠ k : ℕ in atTop, tentUpper x₀ r (r / ((k : ℝ) + 2)) x = 0 := by
        have htend_δ : Tendsto (fun k : ℕ ↦ r / ((k : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        filter_upwards [htend_δ.eventually (gt_mem_nhds (sub_pos.mpr hgt))] with k hk
        have hδ : 0 < r / ((k : ℝ) + 2) := by positivity
        have hle : (r + r / ((k : ℝ) + 2) - dist (x i) (x₀ i)) / (r / ((k : ℝ) + 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
        change ∏ j : Fin m, max 0 (min 1 ((r + r / ((k : ℝ) + 2) - dist (x j) (x₀ j)) /
          (r / ((k : ℝ) + 2)))) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (max_eq_left ((min_le_right _ _).trans hle))
      exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)

/-- Weyl-type uniform distribution on the `m`-dimensional unit torus `UnitAddTorus (Fin m)`:
if $G({}^t A) = {}^t A \mathbb{Z}^m + \mathbb{Z}^n$ has maximal rank $m + n$ over $\mathbb{Z}$,
then for every open sup-norm ball $B(x_0, r) \subset \mathbb{T}^m$ ($r > 0$), the proportion of
points $A q \bmod 1$ with $q \in [-N, N]^n$ landing in $B(x_0, r)$ converges to the Haar
probability measure of $B(x_0, r)$ as $N \to \infty$. -/
theorem weyl_uniform_distribution_ball {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    (x₀ : UnitAddTorus (Fin m)) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun N : ℕ ↦
      (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
        (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
          Metric.ball x₀ r}).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ n)
      Filter.atTop
      (nhds ((Measure.pi (fun _ : Fin m ↦ AddCircle.haarAddCircle)).real (Metric.ball x₀ r))) := by
  classical
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ :=
    ((Metric.tendsto_nhds.mp (tendsto_integral_tentLower hm x₀ hr) (ε / 2) (by positivity)).and
     (Metric.tendsto_nhds.mp (tendsto_integral_tentUpper hm x₀ hr) (ε / 2) (by positivity))).exists
  let δ : ℝ := r / ((k₀ : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  have hN_lo := (Metric.tendsto_nhds.mp
    (tendsto_empiricalAvg_real hm hn hA (tentLower x₀ r δ)) (ε / 2) (by positivity))
  have hN_hi := (Metric.tendsto_nhds.mp
    (tendsto_empiricalAvg_real hm hn hA (tentUpper x₀ r δ)) (ε / 2) (by positivity))
  filter_upwards [hN_lo, hN_hi] with N hlo hhi
  let box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N)
  let xq : (Fin n → ℤ) → UnitAddTorus (Fin m) :=
    fun q i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle)
  have hncard_eq :
      (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
        (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
          Metric.ball x₀ r}).ncard : ℝ) =
        ((box.filter (fun q ↦ xq q ∈ Metric.ball x₀ r)).card : ℝ) := by
    have hset :
        {q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ r} =
          ((box.filter (fun q ↦ xq q ∈ Metric.ball x₀ r) : Finset (Fin n → ℤ)) :
            Set (Fin n → ℤ)) := by
      ext q
      simp [box, xq, Pi.le_def, forall_and]
    rw [hset, Set.ncard_coe_finset]
  have hdenom_pos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) ^ n := by positivity
  have hcard_eq :
      ((box.filter (fun q ↦ xq q ∈ Metric.ball x₀ r)).card : ℝ) =
        ∑ q ∈ box, (Metric.ball x₀ r).indicator (1 : UnitAddTorus (Fin m) → ℝ) (xq q) := by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp
  have hsand_lo :
      (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ * ∑ q ∈ box, tentLower x₀ r δ (xq q) ≤
        ((box.filter (fun q ↦ xq q ∈ Metric.ball x₀ r)).card : ℝ) /
          ((2 * N + 1 : ℕ) : ℝ) ^ n := by
    rw [div_eq_inv_mul, hcard_eq]
    gcongr with q _
    exact tentLower_le_indicator hm x₀ hr hδ (xq q)
  have hsand_hi :
      ((box.filter (fun q ↦ xq q ∈ Metric.ball x₀ r)).card : ℝ) /
        ((2 * N + 1 : ℕ) : ℝ) ^ n ≤
        (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ * ∑ q ∈ box, tentUpper x₀ r δ (xq q) := by
    rw [div_eq_inv_mul, hcard_eq]
    gcongr with q _
    exact indicator_le_tentUpper hm x₀ hr hδ (xq q)
  have hlo' : volume.real (Metric.ball x₀ r) - ε <
      (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ * ∑ q ∈ box, tentLower x₀ r δ (xq q) := by
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hk₀_lo)).1
    have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hlo)).1
    push_cast at h2 ⊢
    linarith
  have hhi' : (((2 * N + 1 : ℕ) : ℝ) ^ n)⁻¹ * ∑ q ∈ box, tentUpper x₀ r δ (xq q) <
      volume.real (Metric.ball x₀ r) + ε := by
    have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hk₀_hi)).2
    have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hhi)).2
    push_cast at h2 ⊢
    linarith
  rw [hncard_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Exact quotient form of Weyl-type uniform distribution on open balls of `UnitAddTorus (Fin m)`:
under `HasMaximalTransposeRank A`, the proportion of integer vectors $q \in \mathbb{Z}^n$ with
$\|q\| \le N$ such that $A q \bmod 1 \in B(x_0, r)$ converges to
$\mu_{\mathbb{T}^m}(B(x_0, r))$ as $N \to \infty$. -/
theorem weyl_uniform_distribution_ball' {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasMaximalTransposeRank A)
    (x₀ : UnitAddTorus (Fin m)) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun N : ℕ ↦
      ({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧
        torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r}.ncard : ℝ) /
      ({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ)}.ncard : ℝ))
      Filter.atTop
      (nhds ((torusMeasure m).real (Metric.ball x₀ r))) := by
  have hmain := weyl_uniform_distribution_ball hm hn hA x₀ hr
  have hbox_eq (N : ℕ) :
      {q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ)} =
        (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc,
      pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N), Int.norm_eq_abs, abs_le]
    refine forall_congr' fun j ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hfun_eq :
      (fun N : ℕ ↦
        ({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧
          torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r}.ncard : ℝ) /
        ({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ)}.ncard : ℝ)) =
      (fun N : ℕ ↦
        (({q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ r}).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ n) := by
    ext N
    have hnum_set :
        {q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ) ∧
          torusProj (A *ᵥ (fun j ↦ (q j : ℝ))) ∈ Metric.ball x₀ r} =
        {q ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) N) : Set (Fin n → ℤ)) |
          (fun i ↦ ((A *ᵥ (fun j ↦ (q j : ℝ))) i : UnitAddCircle) : UnitAddTorus (Fin m)) ∈
            Metric.ball x₀ r} := by
      ext q
      simp only [Set.mem_ofPred_eq, ← hbox_eq N]
      rfl
    have hden :
        ({q : Fin n → ℤ | ‖q‖ ≤ (N : ℝ)}.ncard : ℝ) = ((2 * N + 1 : ℕ) : ℝ) ^ n := by
      rw [hbox_eq N, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, card_Icc_neg_natCast, Nat.cast_pow]
    rw [hnum_set, hden]
  rw [hfun_eq]
  exact hmain

end Papers.arxiv_2306_00847
