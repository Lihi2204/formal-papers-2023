module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan Van Vu, Tomotaka Kuwahara, Keiji Saito,
   "Optimal light cone for macroscopic particle transport in long-range systems: A quantum speed
   limit approach", arXiv:2307.01059 (v1), https://arxiv.org/abs/2307.01059, DOI:
   https://doi.org/10.22331/q-2024-09-25-1483. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01059.Defs
public import Papers.arxiv_2307_01059.OptimalTransport
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Optimal Speed Limit and Bosonic Transport Probability Bounds

Formalization of the integer lattice shell bound, zeta shell sum bounds, site-concentration and
Mott-probability von Neumann flow equations, Theorems 1 and 2, macroscopic probability and Markov
derivations, and a joint interacting non-vacuity witness from `arXiv:2307.01059v1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `intLatticePoint`, `intLatticeBox`, `isUnitSpacedLattice_subset_intLattice`,
  `hasShellBound_intLattice`, `exists_hasShellBound_intLattice`: $\mathbb{Z}^D$ embedding and
  explicit shell bound for integer lattice boxes.
- `zeta_shell_sum_bound`, `exists_pos_gamma_of_disjoint`: Riemann zeta bound over unit-spaced
  lattice shells.
- `siteConc`, `siteFlow`, `mottProb`, `mottFlow`: von Neumann time-derivative equations and
  Cauchy--Schwarz flux bounds.
- `theorem1_transport_speed_limit`, `theorem1_linear_regime`, `theorem1_sublinear_regime`:
  Theorem 1 (`thm:tran.velo`) and its linear and sublinear light-cone regimes.
- `theorem2_probability_bound`, `theorem2_macroscopic_prob_bound`,
  `markov_region_prob_lower_bound`, `theorem2_markov_derivation`: Theorem 2 (`thm:prob.bound`) and
  its macroscopic probability and Markov speed-limit corollaries.
- `nonvacuity_theorem1_theorem2_witness`: explicit interacting $D = 1$, $N = 3$ witness jointly
  inhabiting Theorems 1 and 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.01059v1`), Theorems 1--2, Eqs. (4)--(8), and Appendix
`\label{app:method}`.

## Formalization Notes

See `README.md#formalization-notes` (Eq. `\label{eq:gamma.def}` at $r = 0$ for $D \ge 2$ is
repaired via integer shells $\ell \ge 1$).
-/

public section

noncomputable section

open Complex Filter Set MeasureTheory
open scoped BigOperators ComplexOrder Matrix Topology

namespace Papers.arxiv_2307_01059

/-! ### 1. Integer Lattice Shell Bound -/

section IntLattice

/-- Embed an integer lattice vector `z : Fin D → ℤ` into `EuclideanSpace ℝ (Fin D)`. -/
def intLatticePoint (D : ℕ) : (Fin D → ℤ) ↪ EuclideanSpace ℝ (Fin D) where
  toFun z := (EuclideanSpace.equiv (Fin D) ℝ).symm (fun k ↦ (z k : ℝ))
  inj' _ _ h := funext fun k ↦ Int.cast_inj.1 <|
    congr_fun ((EuclideanSpace.equiv (Fin D) ℝ).symm.injective h) k
lemma intLatticePoint_def (D : ℕ) (z : Fin D → ℤ) :
    intLatticePoint D z = (EuclideanSpace.equiv (Fin D) ℝ).symm (fun k ↦ (z k : ℝ)) := by rfl
@[simp] lemma intLatticePoint_apply (D : ℕ) (z : Fin D → ℤ) (k : Fin D) :
    intLatticePoint D z k = (z k : ℝ) := by rfl
/-- Finite box `[-R, R]^D ∩ ℤ^D` embedded in `EuclideanSpace ℝ (Fin D)`. -/
def intLatticeBox (D R : ℕ) : Finset (EuclideanSpace ℝ (Fin D)) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)).map (intLatticePoint D)
lemma intLatticeBox_def (D R : ℕ) : intLatticeBox D R = (Fintype.piFinset fun _ : Fin D ↦
    Finset.Icc (-(R : ℤ)) (R : ℤ)).map (intLatticePoint D) := by rfl
@[simp] lemma mem_intLatticeBox_iff {D R : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ intLatticeBox D R ↔ ∃ z : Fin D → ℤ, (∀ k, -(R : ℤ) ≤ z k ∧ z k ≤ (R : ℤ)) ∧
      intLatticePoint D z = x := by simp [intLatticeBox_def]

/-- Any finite subset of `intLatticeBox D R` is unit-spaced (`‖i - j‖ ≥ 1` for `i ≠ j`). -/
theorem isUnitSpacedLattice_subset_intLattice {D R : ℕ}
    {Λ : Finset (EuclideanSpace ℝ (Fin D))} (hΛ : Λ ⊆ intLatticeBox D R) :
    IsUnitSpacedLattice Λ := by
  rw [isUnitSpacedLattice_iff]; intro i hi j hj hij
  obtain ⟨zi, -, rfl⟩ := mem_intLatticeBox_iff.1 (hΛ hi)
  obtain ⟨zj, -, rfl⟩ := mem_intLatticeBox_iff.1 (hΛ hj)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h ↦ hij (congrArg (intLatticePoint D) h)
  have h1 : (1 : ℝ) ≤ |(zi k : ℝ) - (zj k : ℝ)| := mod_cast Int.one_le_abs (sub_ne_zero.2 hk)
  have hsq := (EuclideanSpace.dist_sq_eq (intLatticePoint D zi) (intLatticePoint D zj)).symm ▸
    Finset.single_le_sum (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)
  simp only [intLatticePoint_apply, Real.dist_eq] at hsq
  nlinarith [dist_nonneg (x := intLatticePoint D zi) (y := intLatticePoint D zj)]
private def shellDiffs (D ℓ : ℕ) : Finset (Fin D → ℤ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).filter fun d ↦
    ℓ ^ 2 ≤ (∑ k : Fin D, (d k).natAbs ^ 2) ∧ (∑ k : Fin D, (d k).natAbs ^ 2) < (ℓ + 1) ^ 2
private lemma shellDiffs_card_fiber_le {D ℓ : ℕ} (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ) (k₀ : Fin D)
    (S : Finset (Fin D → ℤ)) (hS : S ⊆ shellDiffs D ℓ)
    (hdom : ∀ d ∈ S, ℓ ^ 2 ≤ D * (d k₀).natAbs ^ 2) :
    S.card ≤ 4 * D * (2 * ℓ + 1) ^ (D - 1) := by
  let B := Fintype.piFinset fun k : Fin D ↦
    if k = k₀ then ({0} : Finset ℤ) else Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)
  have hfiber r (_ : r ∈ B) : (S.filter fun d ↦ Function.update d k₀ 0 = r).card ≤ 4 * D := by
    let F := S.filter fun d ↦ Function.update d k₀ 0 = r
    rcases F.eq_empty_or_nonempty with hF | hF; · simp [F, hF]
    let M := F.image fun d ↦ (d k₀).natAbs; let m₀ := M.min' (hF.image _)
    obtain ⟨d₀, hd₀F, hd₀m⟩ := Finset.mem_image.1 (Finset.min'_mem M (hF.image _))
    have hs d (hd : d ∈ F) : ∑ k, (d k).natAbs ^ 2 = (d k₀).natAbs ^ 2 +
        ∑ k ∈ Finset.univ.erase k₀, (r k).natAbs ^ 2 := (Finset.add_sum_erase _ _
      (Finset.mem_univ k₀)).symm.trans <| congrArg _ <| Finset.sum_congr rfl fun k hk ↦ by
      rw [← (Finset.mem_filter.1 hd).2, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    refine (Finset.card_le_card_of_injOn (fun d ↦ (decide (0 ≤ d k₀), (d k₀).natAbs)) (s := F)
      (t := (Finset.univ : Finset Bool) ×ˢ Finset.Ico m₀ (m₀ + 2 * D)) (fun d hd ↦
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Ico.2 ⟨Finset.min'_le M _
          (Finset.mem_image_of_mem _ hd), by
            by_contra hge; dsimp only at hge; push Not at hge
            have h1 := hs d₀ hd₀F ▸ (Finset.mem_filter.1 (hS (Finset.mem_filter.1 hd₀F).1)).2.1
            have h2 := hs d hd ▸ (Finset.mem_filter.1 (hS (Finset.mem_filter.1 hd).1)).2.2
            rw [hd₀m] at h1; have hlt : 4 * D * m₀ < 3 * ℓ := by
              nlinarith [Nat.one_le_pow 2 D hD, Nat.pow_le_pow_left hge 2]
            nlinarith [Nat.one_le_pow 2 ℓ hℓ, Nat.mul_le_mul_left 16 (hd₀m ▸ hdom d₀
              (Finset.mem_filter.1 hd₀F).1), Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)]⟩⟩)
      fun d₁ hd₁ d₂ hd₂ heq ↦ funext fun k ↦ by
        rcases eq_or_ne k k₀ with rfl | hk
        · have h0 := Prod.mk.inj heq; simp only [decide_eq_decide] at h0; omega
        · simpa [Function.update_of_ne hk] using congr_fun
            ((Finset.mem_filter.1 hd₁).2.trans (Finset.mem_filter.1 hd₂).2.symm) k).trans
      (by simp; omega)
  have hrest : B.card = (2 * ℓ + 1) ^ (D - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      Finset.prod_congr rfl fun k hk ↦ show (if k = k₀ then ({0} : Finset ℤ) else
        Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ)).card = 2 * ℓ + 1 from by
        simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, Int.card_Icc]; omega]; simp
  refine ((Finset.card_eq_sum_card_fiberwise (f := fun d ↦ Function.update d k₀ 0) fun d hd ↦
    Fintype.mem_piFinset.2 fun k ↦ by by_cases hk : k = k₀ <;> simp [hk, Fintype.mem_piFinset.1
      (Finset.mem_filter.1 (hS hd)).1 k]).trans_le (Finset.sum_le_sum hfiber)).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, hrest]; ring)
private lemma shellDiffs_card_le {D ℓ : ℕ} (hD : 1 ≤ D) (hℓ : 1 ≤ ℓ) :
    (shellDiffs D ℓ).card ≤ 4 * D ^ 2 * 5 ^ (D - 1) * ℓ ^ (D - 1) := by
  have hcov : shellDiffs D ℓ ⊆ Finset.univ.biUnion fun k₀ : Fin D ↦
      (shellDiffs D ℓ).filter fun d ↦ ℓ ^ 2 ≤ D * (d k₀).natAbs ^ 2 := fun d hd ↦ by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin D, ℓ ^ 2 ≤ D * (d k₀).natAbs ^ 2 := by
      by_contra hno; push Not at hno
      have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hD⟩, Finset.mem_univ _⟩ fun k _ ↦ hno k
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hlt
      have := Nat.mul_le_mul_left D (Finset.mem_filter.1 hd).2.1; omega
    exact Finset.mem_biUnion.2 ⟨k₀, Finset.mem_univ k₀, Finset.mem_filter.2 ⟨hd, hk₀⟩⟩
  refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans <| (Finset.sum_le_sum
    fun k₀ _ ↦ shellDiffs_card_fiber_le hD hℓ k₀ _ (Finset.filter_subset _ _) fun _ h ↦
      (Finset.mem_filter.1 h).2).trans ?_
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← mul_assoc, mul_left_comm D 4 D, ← sq]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 * ℓ + 1 ≤ 5 * ℓ by omega) _)).trans_eq
    (by rw [mul_pow]; ring)

/-- Explicit shell bound on any finite subset `Λ ⊆ intLatticeBox D R`. -/
theorem hasShellBound_intLattice (D R : ℕ) {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ : Λ ⊆ intLatticeBox D R) :
    HasShellBound Λ D (if 1 ≤ D then 4 * (D : ℝ) ^ 2 * (5 : ℝ) ^ (D - 1) else 1) := by
  rw [hasShellBound_iff]; intro i hi ℓ hℓ; by_cases hD : 1 ≤ D
  · simp only [hD, ↓reduceIte]; obtain ⟨z₀, -, rfl⟩ := mem_intLatticeBox_iff.1 (hΛ hi)
    let sh : (Fin D → ℤ) ↪ EuclideanSpace ℝ (Fin D) := ⟨fun d ↦ intLatticePoint D fun k ↦
      z₀ k + d k, fun _ _ h ↦ funext fun k ↦ Int.add_left_cancel
        (congr_fun ((intLatticePoint D).injective h) k)⟩
    have hsub : siteShell Λ (intLatticePoint D z₀) (ℓ : ℝ) ⊆ (shellDiffs D ℓ).map sh := by
      intro j hj; rw [mem_siteShell_iff] at hj
      obtain ⟨z, -, rfl⟩ := mem_intLatticeBox_iff.1 (hΛ hj.1)
      have hdsq : dist (intLatticePoint D z₀) (intLatticePoint D z) ^ 2 =
          ((∑ k : Fin D, (z k - z₀ k).natAbs ^ 2 : ℕ) : ℝ) := by
        rw [EuclideanSpace.dist_sq_eq]; push_cast; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [intLatticePoint_apply, intLatticePoint_apply, Real.dist_eq, abs_sub_comm,
            ← Int.cast_sub, sq_abs, ← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow]; rfl
      have hlt : ∑ k, (z k - z₀ k).natAbs ^ 2 < (ℓ + 1) ^ 2 := by
        exact_mod_cast hdsq ▸ pow_lt_pow_left₀ hj.2.2 (by positivity) (by decide)
      refine Finset.mem_map.2 ⟨fun k ↦ z k - z₀ k, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2
        fun k ↦ Finset.mem_Icc.2 (have := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).1 <|
          (Finset.single_le_sum (f := fun m : Fin D ↦ (z m - z₀ m).natAbs ^ 2)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_lt hlt; ⟨by omega, by omega⟩),
        (by exact_mod_cast hdsq ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) hj.2.1 2), hlt⟩,
        congrArg (intLatticePoint D) (funext fun k ↦ by ring)⟩
    exact mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_map sh)).trans
      (shellDiffs_card_le hD hℓ) |>.trans_eq (by ring)
  · obtain rfl : D = 0 := by omega
    simp only [Nat.zero_sub, pow_zero, mul_one, hD, ↓reduceIte]
    rw [show siteShell Λ i (ℓ : ℝ) = ∅ from Finset.eq_empty_iff_forall_notMem.2 fun j hj ↦ by
      linarith [(mem_siteShell_iff.1 hj).2.1, (by exact_mod_cast hℓ : (1 : ℝ) ≤ ℓ),
        show dist i j = 0 from sq_eq_zero_iff.1 (by rw [EuclideanSpace.dist_sq_eq]; simp)]]; simp

/-- Every dimension `D` admits a positive constant `γ > 0` satisfying the shell bound uniformly
over all boxes `intLatticeBox D R` and subsets `Λ ⊆ intLatticeBox D R`. -/
theorem exists_hasShellBound_intLattice (D : ℕ) :
    ∃ γ > 0, ∀ R (Λ : Finset (EuclideanSpace ℝ (Fin D))),
      Λ ⊆ intLatticeBox D R → HasShellBound Λ D γ := by
  refine ⟨_, ?_, fun R Λ hΛ ↦ hasShellBound_intLattice D R hΛ⟩
  by_cases hD : 1 ≤ D
  · simp only [hD, ↓reduceIte]; have : (0 : ℝ) < D := Nat.cast_pos.2 hD; positivity
  · simp [hD]
end IntLattice

/-! ### 2. Zeta Shell Sum Bound -/

section ZetaShellBound

/-- Real part of `riemannZeta (s : ℂ)` equals `∑' n, (n + 1) ^ (-s)` for `1 < s`. -/
theorem riemannZeta_re_eq_tsum {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (s : ℂ)) (by simpa using hs)
  simp_rw [show ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ) = ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)
    from fun n ↦ by rw [show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), one_div, ← Complex.ofReal_inv,
      Real.rpow_neg (Nat.cast_nonneg _)], ← Complex.ofReal_tsum] at hz; rw [hz, Complex.ofReal_re]

/-- Zeta shell sum bound: for `s > D` and `i : Λ`,
`∑ j : Λ with i ≠ j, dist i.1 j.1 ^ (-s) ≤ γ * (riemannZeta ((s - D + 1 : ℝ) : ℂ)).re`. -/
theorem zeta_shell_sum_bound {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ)
    {s : ℝ} (hs : (D : ℝ) < s) (i : Λ) :
    ∑ j : Λ with i ≠ j, dist i.1 j.1 ^ (-s) ≤ γ * (riemannZeta ((s - D + 1 : ℝ) : ℂ)).re := by
  have hunit := (isUnitSpacedLattice_iff Λ).1 hΛ_unit
  have hshell := (hasShellBound_iff Λ γ).1 hΛ_shell; have hp : 1 < s - D + 1 := by linarith
  have hγ_nn : 0 ≤ γ := le_trans (Nat.cast_nonneg _) (by simpa using hshell i.1 i.2 1 le_rfl)
  by_cases hD : D = 0
  · subst hD; rw [show (Finset.univ.filter fun j : Λ ↦ i ≠ j) = ∅ from
      Finset.eq_empty_iff_forall_notMem.2 fun j hj ↦ by
        linarith [hunit i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.2 (Finset.mem_filter.1 hj).2),
          show dist i.1 j.1 = 0 from sq_eq_zero_iff.1 (by rw [EuclideanSpace.dist_sq_eq]; simp)],
      Finset.sum_empty]; exact mul_nonneg hγ_nn (riemannZeta_re_pos_of_one_lt hp).le
  · have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.2 hD
    let R := ∑ j : Λ, Nat.ceil (dist i.1 j.1); let S := Finset.univ.filter fun j : Λ ↦ i ≠ j
    have hpart j (hj : j ∈ S) : Nat.floor (dist i.1 j.1) ∈ Finset.Icc 1 R := Finset.mem_Icc.2
      ⟨Nat.le_floor (by simpa using hunit i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.2
        (Finset.mem_filter.1 hj).2)), ((Nat.cast_le (α := ℝ)).1 ((Nat.floor_le
        dist_nonneg).trans (Nat.le_ceil _))).trans (Finset.single_le_sum (f := fun k : Λ ↦
          Nat.ceil (dist i.1 k.1)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))⟩
    rw [show (∑ j : Λ with i ≠ j, dist i.1 j.1 ^ (-s)) = ∑ j ∈ S, dist i.1 j.1 ^ (-s) from rfl,
      ← Finset.sum_fiberwise_of_maps_to hpart]
    have hshell_le ℓ (hℓ : ℓ ∈ Finset.Icc 1 R) : (∑ j ∈ S.filter (fun j ↦ Nat.floor (dist i.1 j.1)
        = ℓ), dist i.1 j.1 ^ (-s)) ≤ γ * (ℓ : ℝ) ^ (-(s - D + 1)) := by
      have hℓ1 := (Finset.mem_Icc.1 hℓ).1; have hℓp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have hcard : (S.filter fun j ↦ Nat.floor (dist i.1 j.1) = ℓ).card ≤
          (siteShell Λ i.1 (ℓ : ℝ)).card := Finset.card_le_card_of_injOn Subtype.val
        (fun j hj ↦ mem_siteShell_iff.2 ⟨j.2, (Finset.mem_filter.1 hj).2 ▸ Nat.floor_le
          dist_nonneg, (Finset.mem_filter.1 hj).2 ▸ Nat.lt_floor_add_one _⟩)
        fun _ _ _ _ h ↦ Subtype.ext h
      refine ((Finset.sum_le_sum fun j hj ↦ Real.rpow_le_rpow_of_nonpos hℓp ((Finset.mem_filter.1
        hj).2 ▸ Nat.floor_le dist_nonneg) (by linarith)).trans_eq (by rw [Finset.sum_const,
        nsmul_eq_mul])).trans <| (mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).2
        hcard).trans (hshell i.1 i.2 ℓ hℓ1)) (Real.rpow_nonneg hℓp.le _)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_natCast (ℓ : ℝ) (D - 1), ← Real.rpow_add hℓp]
      congr 2; rw [Nat.cast_sub hD1, Nat.cast_one]; ring
    have hsumm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s - D + 1))) :=
      (Real.summable_nat_rpow_inv.2 hp).comp_injective Nat.succ_injective |>.congr fun n ↦ by
        dsimp [Function.comp_def]; push_cast; rw [Real.rpow_neg (by positivity)]
    refine (Finset.sum_le_sum hshell_le).trans ?_; rw [← Finset.mul_sum, show Finset.Icc 1 R =
      (Finset.range R).map ⟨Nat.succ, Nat.succ_injective⟩ from by
        ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩,
      Finset.sum_map]
    exact (mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum _ fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _) hγ_nn).trans_eq (by rw [riemannZeta_re_eq_tsum hp])

/-- Disjoint nonempty `X, Y ⊆ Λ` force `1 ≤ D`, `0 < γ`, and
`0 < (riemannZeta (s - D + 1)).re`. -/
theorem exists_pos_gamma_of_disjoint {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ)
    {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y)
    {s : ℝ} (hs : (D : ℝ) < s) :
    1 ≤ D ∧ 0 < γ ∧ 0 < (riemannZeta ((s - D + 1 : ℝ) : ℂ)).re := by
  obtain ⟨i, hi⟩ := hX; obtain ⟨j, hj⟩ := hY
  have hge1 := (isUnitSpacedLattice_iff Λ).1 hΛ_unit i.1 i.2 j.1 j.2
    (Subtype.coe_ne_coe.2 fun h ↦ Finset.disjoint_left.1 hdisj hi (h ▸ hj))
  have hD : 1 ≤ D := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; linarith [show dist i.1 j.1 = 0 from
      sq_eq_zero_iff.1 (by rw [EuclideanSpace.dist_sq_eq]; simp)]
  let ℓ := Nat.floor (dist i.1 j.1); have hℓ : 1 ≤ ℓ := Nat.le_floor (by simpa using hge1)
  exact ⟨hD, pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one ((Nat.one_le_cast.2 <|
    Finset.card_pos.2 ⟨j.1, mem_siteShell_iff.2 ⟨j.2, Nat.floor_le dist_nonneg,
      Nat.lt_floor_add_one _⟩⟩).trans ((hasShellBound_iff Λ γ).1 hΛ_shell i.1 i.2 ℓ hℓ)))
    (pow_pos (by exact_mod_cast hℓ) _).le, riemannZeta_re_pos_of_one_lt (by linarith)⟩
end ZetaShellBound

/-! ### 3. Concentrations, Mott Probabilities, and Von Neumann Equations -/

section ConcentrationsAndMottFlow
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}

/-- Site boson concentration `x_i(ρ) = ⟨n_i / N⟩_ρ = quantumExp ρ (concentrationOp {i})`. -/
def siteConc (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (i : Λ) : ℝ :=
  quantumExp ρ (concentrationOp {i})
lemma siteConc_def (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (i : Λ) :
    siteConc ρ i = quantumExp ρ (concentrationOp {i}) := by rfl
lemma siteConc_eq_inv_mul_sum (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (i : Λ) :
    siteConc ρ i = (N : ℝ)⁻¹ * ∑ v : FockConfig Λ N, (v.occ i : ℝ) * (ρ v v).re := by
  rw [siteConc_def, quantumExp_def, concentrationOp_def, regionNumber_def, Finset.sum_singleton,
    bosonNumber_eq_diagonal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.re_sum]
lemma siteConc_nonneg {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hρ : ρ.IsDensityMatrix) (i : Λ) : 0 ≤ siteConc ρ i := (siteConc_eq_inv_mul_sum ρ i) ▸
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Complex.le_def.1 hρ.posSemidef.diag_nonneg).1)
lemma sum_siteConc_eq_one (hN : 0 < N) {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ i : Λ, siteConc ρ i = 1 := by
  simp_rw [siteConc_eq_inv_mul_sum, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, show ∀ v : FockConfig Λ N, (∑ i : Λ, (v.occ i : ℝ)) = N from
    fun v ↦ mod_cast v.sum_eq, ← Finset.mul_sum, ← Complex.re_sum,
    show (∑ v : FockConfig Λ N, ρ v v).re = 1 by simpa [Matrix.trace] using hρ.re_trace]
  rw [mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne')]
lemma regionConc_eq_sum (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (Z : Finset Λ) :
    quantumExp ρ (concentrationOp Z) = ∑ i ∈ Z, siteConc ρ i := by
  rw [quantumExp_def, concentrationOp_def, regionNumber_def, Finset.smul_sum, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [siteConc_def, quantumExp_def, concentrationOp_def, regionNumber_def, Finset.sum_singleton]

/-- Antisymmetric site-to-site boson probability current
`φ_{ij}(t) = 2 J_{ij}(t) N⁻¹ Im tr(b_i† b_j ρ_t)`. -/
def siteFlow (model : LongRangeBoseHubbard Λ N)
    (ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (t : ℝ) (i j : Λ) : ℝ :=
  2 * model.hopping t i j * (N : ℝ)⁻¹ * (Matrix.trace (bosonHop i j * ρ t)).im
lemma siteFlow_def (model : LongRangeBoseHubbard Λ N)
    (ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (t : ℝ) (i j : Λ) : siteFlow model ρ t
      i j = 2 * model.hopping t i j * (N : ℝ)⁻¹ * (Matrix.trace (bosonHop i j * ρ t)).im := by rfl
private lemma trace_bosonHop_conj (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ)
    (hρ : ρ.IsHermitian) (i j : Λ) :
    Matrix.trace (bosonHop j i * ρ) = star (Matrix.trace (bosonHop i j * ρ)) := by
  rw [show bosonHop j i * ρ = (ρ * bosonHop i j)ᴴ by rw [Matrix.conjTranspose_mul,
    conjTranspose_bosonHop, hρ.eq], Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
lemma siteFlow_antisymm (model : LongRangeBoseHubbard Λ N)
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {t : ℝ} (hρ : (ρ t).IsHermitian)
    (i j : Λ) : siteFlow model ρ t i j = -siteFlow model ρ t j i := by
  rw [siteFlow_def, siteFlow_def, model.hopping_symm t i j, trace_bosonHop_conj (ρ t) hρ i j]
  simp only [Complex.star_def, Complex.conj_im]; ring
private lemma commutator_bosonNumber_hamiltonian (model : LongRangeBoseHubbard Λ N) (t : ℝ)
    (i : Λ) : bosonNumber i * model.hamiltonian t - model.hamiltonian t * bosonNumber i =
      ∑ j ∈ Finset.univ.erase i, (model.hopping t i j : ℂ) • (bosonHop i j - bosonHop j i) := by
  rw [model.hamiltonian_def, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm,
    (by rw [bosonNumber_eq_diagonal]; exact (model.interaction_diag t).commute_diagonal _ :
      Commute (model.interaction t) (bosonNumber i)).eq, sub_self, add_zero, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.filter_ne,
    Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
    rw [commutator_bosonNumber_bosonHop i (Finset.ne_of_mem_erase hb).symm, smul_sub]]
  simp_rw [smul_sub, Finset.sum_sub_distrib]; congr 1
  · rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp only [↓reduceIte]
  · rw [Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.filter_ne, Finset.sum_filter]]
    rw [Finset.sum_comm, Finset.sum_eq_single i
      (fun b _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h), ← Finset.sum_filter, Finset.filter_ne']
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [↓reduceIte, model.hopping_symm t j i]

/-- Von Neumann time derivative of site concentration `x_i(t)`. -/
lemma hasDerivAt_siteConc {model : LongRangeBoseHubbard Λ N}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ}
    (hvn : IsVonNeumannEvolution model ρ τ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (i : Λ) :
    HasDerivAt (fun s ↦ siteConc (ρ s) i)
      (∑ j ∈ Finset.univ.erase i, siteFlow model ρ t i j) t := by
  let C := model.hamiltonian t * ρ t - ρ t * model.hamiltonian t
  have hconc := (HasDerivAt.fun_sum (u := Finset.univ) fun v _ ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hvn.hasDeriv t ht) v) v)).const_mul (v.occ i : ℝ)).const_mul (N : ℝ)⁻¹
  dsimp only [Function.comp_def, Complex.reCLM_apply] at hconc
  rw [show (fun s ↦ (N : ℝ)⁻¹ * ∑ v, (v.occ i : ℝ) * (ρ s v v).re) = fun s ↦ siteConc (ρ s) i
    from funext fun s ↦ (siteConc_eq_inv_mul_sum (ρ s) i).symm] at hconc
  refine hconc.congr_deriv ?_
  rw [show (N : ℝ)⁻¹ * ∑ v : FockConfig Λ N, (v.occ i : ℝ) * ((-Complex.I • C) v v).re =
      (N : ℝ)⁻¹ * (-Complex.I * Matrix.trace (bosonNumber i * C)).re from congrArg _ <| by
    rw [bosonNumber_eq_diagonal]; simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      Finset.mul_sum, Complex.re_sum, Matrix.smul_apply, smul_eq_mul, Complex.mul_re],
    show Matrix.trace (bosonNumber i * C) = Matrix.trace ((bosonNumber i * model.hamiltonian t -
      model.hamiltonian t * bosonNumber i) * ρ t) from by
      simp_rw [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (bosonNumber i * ρ t) (model.hamiltonian t), ← Matrix.mul_assoc],
    commutator_bosonNumber_hamiltonian, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul, Matrix.trace_sub,
    trace_bosonHop_conj (ρ t) (hvn.density t ht).isHermitian i j, siteFlow_def]
  simp [Complex.mul_re, Complex.mul_im]; ring
private lemma rho_entry_cont {model : LongRangeBoseHubbard Λ N}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ}
    (hvn : IsVonNeumannEvolution model ρ τ) (u v : FockConfig Λ N) :
    ContinuousOn (fun t ↦ ρ t u v) (Set.Icc 0 τ) := fun t ht ↦
  (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hvn.hasDeriv t ht) u) v).continuousAt.continuousWithinAt
lemma siteFlow_continuousOn {model : LongRangeBoseHubbard Λ N}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ}
    (hvn : IsVonNeumannEvolution model ρ τ) (i j : Λ) :
    ContinuousOn (fun t ↦ siteFlow model ρ t i j) (Set.Icc 0 τ) := by
  simp_rw [siteFlow_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact ((continuousOn_const.mul (hvn.hopping_cont i j)).mul continuousOn_const).mul
    (Complex.continuous_im.comp_continuousOn <| continuousOn_finsetSum _ fun u _ ↦
      continuousOn_finsetSum _ fun v _ ↦ continuousOn_const.mul (rho_entry_cont hvn v u))

/-- Cauchy--Schwarz bound on site probability current. -/
lemma abs_siteFlow_le (model : LongRangeBoseHubbard Λ N)
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {t : ℝ}
    (hρ : (ρ t).IsDensityMatrix) (i j : Λ) :
    |siteFlow model ρ t i j| ≤ |model.hopping t i j| * (siteConc (ρ t) i + siteConc (ρ t) j) := by
  rw [siteFlow_def, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show |(N : ℝ)⁻¹| = (N : ℝ)⁻¹ from abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hinv k : (N : ℝ)⁻¹ * quantumExp (ρ t) (bosonNumber k) = siteConc (ρ t) k := by
    rw [siteConc_def, quantumExp_def, quantumExp_def, concentrationOp_def, regionNumber_def,
      Finset.sum_singleton, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]; simp [Complex.mul_re]
  have h2ab : 2 * ((N : ℝ)⁻¹ * Real.sqrt (quantumExp (ρ t) (bosonNumber i) *
      quantumExp (ρ t) (bosonNumber j))) ≤ siteConc (ρ t) i + siteConc (ρ t) j := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (Nat.cast_nonneg N)), ← Real.sqrt_mul (sq_nonneg _),
      show (N : ℝ)⁻¹ ^ 2 * _ = siteConc (ρ t) i * siteConc (ρ t) j by
        rw [← hinv i, ← hinv j]; ring, Real.sqrt_mul (siteConc_nonneg hρ i), ← mul_assoc]
    exact (two_mul_le_add_sq _ _).trans_eq
      (by rw [Real.sq_sqrt (siteConc_nonneg hρ i), Real.sq_sqrt (siteConc_nonneg hρ j)])
  exact ((mul_le_mul_of_nonneg_left (densityMatrix_bosonHop_cauchySchwarz hρ i j)
    (by positivity)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left h2ab (abs_nonneg _))

/-- Mott occupation probability `p_v(ρ) = ⟨Π_v⟩_ρ = Re(ρ_{v,v})`. -/
def mottProb (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (v : FockConfig Λ N) : ℝ :=
  quantumExp ρ (mottProj v)
lemma mottProb_def (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (v : FockConfig Λ N) :
    mottProb ρ v = quantumExp ρ (mottProj v) := by rfl
@[simp, grind =] lemma mottProb_eq_re (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ)
    (v : FockConfig Λ N) : mottProb ρ v = (ρ v v).re := by rw [mottProb_def, quantumExp_mottProj]
lemma mottProb_nonneg {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} (hρ : ρ.IsDensityMatrix)
    (v : FockConfig Λ N) : 0 ≤ mottProb ρ v :=
  (mottProb_eq_re ρ v) ▸ (Complex.le_def.1 hρ.posSemidef.diag_nonneg).1
lemma sum_mottProb_eq_one {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    (hρ : ρ.IsDensityMatrix) : ∑ v : FockConfig Λ N, mottProb ρ v = 1 := by
  simp_rw [mottProb_eq_re, ← Complex.re_sum]; change (ρ.trace).re = 1; simpa using hρ.re_trace
private lemma quantumExp_concentrationOp_eq_sum (ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ)
    (Z : Finset Λ) : quantumExp ρ (concentrationOp Z) =
      ∑ v : FockConfig Λ N, ((v.regionOcc Z : ℝ) / (N : ℝ)) * mottProb ρ v := by
  rw [quantumExp_def, concentrationOp_def, regionNumber_eq_diagonal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mottProb_eq_re, div_eq_mul_inv]; ring

/-- Antisymmetric Mott probability flow
`φ_{vw}(t) = Re(-i (H_{vw}(t) ρ_{wv}(t) - ρ_{vw}(t) H_{wv}(t)))`. -/
def mottFlow (model : LongRangeBoseHubbard Λ N)
    (ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (t : ℝ)
    (v w : FockConfig Λ N) : ℝ :=
  (-Complex.I * (model.hamiltonian t v w * ρ t w v - ρ t v w * model.hamiltonian t w v)).re
lemma mottFlow_def (model : LongRangeBoseHubbard Λ N)
    (ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ) (t : ℝ) (v w : FockConfig Λ N) :
    mottFlow model ρ t v w = (-Complex.I * (model.hamiltonian t v w * ρ t w v -
      ρ t v w * model.hamiltonian t w v)).re := by rfl
lemma mottFlow_antisymm (model : LongRangeBoseHubbard Λ N)
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {t : ℝ} (hρ : (ρ t).IsHermitian)
    (v w : FockConfig Λ N) : mottFlow model ρ t v w = -mottFlow model ρ t w v := by
  rw [mottFlow_def, mottFlow_def, ← (model.hamiltonian_isHermitian t).apply v w, ← hρ.apply w v]
  simp [Complex.mul_re]; ring
@[simp] lemma mottFlow_self (model : LongRangeBoseHubbard Λ N) (ρ : ℝ → Matrix (FockConfig Λ N)
    (FockConfig Λ N) ℂ) (t : ℝ) (v : FockConfig Λ N) : mottFlow model ρ t v v = 0 := by
  rw [mottFlow_def, mul_comm (ρ t v v), sub_self, mul_zero, Complex.zero_re]
lemma hasDerivAt_mottProb {model : LongRangeBoseHubbard Λ N}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ}
    (hvn : IsVonNeumannEvolution model ρ τ) {t : ℝ} (ht : t ∈ Set.Icc 0 τ)
    (v : FockConfig Λ N) :
    HasDerivAt (fun s ↦ mottProb (ρ s) v) (∑ w : FockConfig Λ N, mottFlow model ρ t v w) t := by
  simpa [Function.comp_def, mottProb_eq_re] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hvn.hasDeriv t ht) v) v)).congr_deriv (by
      change ((-Complex.I • (model.hamiltonian t * ρ t - ρ t * model.hamiltonian t)) v v).re =
        ∑ w : FockConfig Λ N, mottFlow model ρ t v w
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Complex.re_sum]; rfl)
private lemma hamiltonian_apply_ne (model : LongRangeBoseHubbard Λ N) (t : ℝ)
    {v w : FockConfig Λ N} (hvw : v ≠ w) : model.hamiltonian t v w =
      ∑ i : Λ, ∑ j ∈ Finset.univ.erase i, (model.hopping t i j : ℂ) * bosonHop i j v w := by
  obtain ⟨_, hf⟩ := (isDiagonalInMottBasis_iff _).1 (model.interaction_diag t)
  rw [model.hamiltonian_def, Matrix.add_apply, hf, Matrix.diagonal_apply_ne _ hvw, add_zero,
    Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.sum_apply, Finset.filter_ne]; rfl
lemma mottFlow_continuousOn {model : LongRangeBoseHubbard Λ N}
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ}
    (hvn : IsVonNeumannEvolution model ρ τ) (v w : FockConfig Λ N) :
    ContinuousOn (fun t ↦ mottFlow model ρ t v w) (Set.Icc 0 τ) := by
  by_cases hvw : v = w; · subst hvw; simp_rw [mottFlow_self]; exact continuousOn_const
  have hH {a b} (hab : a ≠ b) : ContinuousOn (fun t ↦ model.hamiltonian t a b) (Set.Icc 0 τ) := by
    simp_rw [hamiltonian_apply_ne model _ hab]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      (Complex.continuous_ofReal.comp_continuousOn (hvn.hopping_cont i j)).mul continuousOn_const
  simp_rw [mottFlow_def]; exact Complex.continuous_re.comp_continuousOn <| continuousOn_const.mul
    (((hH hvw).mul (rho_entry_cont hvn w v)).sub
      ((rho_entry_cont hvn v w).mul (hH (Ne.symm hvw))))
private lemma sum_dist_rpow_mul_abs_hopping_le {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    {model : LongRangeBoseHubbard Λ N} {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) (t : ℝ) {z : ℝ} (hz_lt : (D : ℝ) < α - z) (i : Λ) :
    ∑ j ∈ Finset.univ.erase i, dist i.1 j.1 ^ z * |model.hopping t i j| ≤
      J * γ * (riemannZeta ((α - z - D + 1 : ℝ) : ℂ)).re := by
  have hz := zeta_shell_sum_bound hΛ_unit hΛ_shell hz_lt i; rw [Finset.filter_ne] at hz
  refine (Finset.sum_le_sum fun j hj ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans
    ((mul_le_mul_of_nonneg_left hz hJ.le).trans_eq (by ring)))
  have hij := (Finset.ne_of_mem_erase hj).symm; have hd := lt_of_lt_of_le zero_lt_one
    ((isUnitSpacedLattice_iff Λ).1 hΛ_unit i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.2 hij))
  refine (mul_le_mul_of_nonneg_left ((model.hasPowerLawHopping_iff J α).1 hpow t i j hij)
    (Real.rpow_nonneg dist_nonneg _)).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.rpow_neg hd.le, mul_left_comm, ← Real.rpow_add hd]; congr 2; ring
private lemma sum_hopConfig_occ_le (i j : Λ) (hij : i ≠ j) {g : FockConfig Λ N → ℝ}
    (hg : ∀ v, 0 ≤ g v) : (∑ w : FockConfig Λ N, if hw : 0 < w.occ j then
      g (FockConfig.hopConfig w i j hij hw) else 0) ≤ ∑ v : FockConfig Λ N, g v := by
  let S := Finset.univ.filter fun w : FockConfig Λ N ↦ 0 < w.occ j
  let f (w : FockConfig Λ N) := if hw : 0 < w.occ j then FockConfig.hopConfig w i j hij hw else w
  refine ((Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ dite_eq_right fun h ↦
    hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).symm.trans (Finset.sum_congr rfl fun w hw ↦
      by simp [f, (Finset.mem_filter.1 hw).2])).trans_le ((Finset.sum_image (g := f) fun w₁ hw₁
        w₂ hw₂ h ↦ by
      simp only [f, (Finset.mem_filter.1 hw₁).2, (Finset.mem_filter.1 hw₂).2, ↓reduceDIte] at h
      simpa [FockConfig.hopConfig_hopConfig] using congrArg (fun u : FockConfig Λ N ↦
        if hu : 0 < u.occ i then FockConfig.hopConfig u j i hij.symm hu else u) h).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg hg))
private lemma sum_erase_symm_add {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ)
    (hw : ∀ i j, w i j = w j i) (g : ι → ℝ) : (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      w i j * (g i + g j) = ∑ i : ι, g i * ∑ j ∈ Finset.univ.erase i, w i j := by
  have hswap : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * g j =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * g i := by
    simp_rw [← Finset.filter_ne, Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      by_cases hab : a = b <;> simp [hab, Ne.symm, hw]
  simp_rw [mul_add, Finset.sum_add_distrib, hswap, ← two_mul, show (∑ i : ι, ∑ j ∈
    Finset.univ.erase i, w i j * g i) = ∑ i : ι, g i * ∑ j ∈ Finset.univ.erase i, w i j from
    Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; simp [mul_comm]]; ring
private lemma sum_vw_fock_hop_le {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))} {N : ℕ}
    (model : LongRangeBoseHubbard Λ N) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {t : ℝ} (hρ : (ρ t).IsDensityMatrix) (z : ℝ) {i j : Λ} (hij : i ≠ j) :
    ∑ w : FockConfig Λ N, ∑ v : FockConfig Λ N, fockPathDist z v w *
        |2 * model.hopping t i j * (bosonHop i j v w * ρ t w v).im| ≤
      dist i.1 j.1 ^ z * |model.hopping t i j| * ((∑ v : FockConfig Λ N, (v.occ i : ℝ) *
        mottProb (ρ t) v) + (∑ v : FockConfig Λ N, (v.occ j : ℝ) * mottProb (ρ t) v)) := by
  have hp := mottProb_nonneg hρ; let c := dist i.1 j.1 ^ z * |model.hopping t i j|
  have hrow : ∀ w : FockConfig Λ N,
      ∑ v : FockConfig Λ N, fockPathDist z v w *
        |2 * model.hopping t i j * (bosonHop i j v w * ρ t w v).im| ≤
      c * ((if hw : 0 < w.occ j then
          ((FockConfig.hopConfig w i j hij hw).occ i : ℝ) *
            mottProb (ρ t) (FockConfig.hopConfig w i j hij hw)
        else 0) + (w.occ j : ℝ) * mottProb (ρ t) w) := by
    intro w
    by_cases hw : 0 < w.occ j
    · simp only [eq_true hw, ↓reduceDIte]; let v₀ := FockConfig.hopConfig w i j hij hw
      rw [Finset.sum_eq_single v₀ (fun v _ hv ↦ by simp [bosonHop_apply_ne hij, hw,
          show v ≠ FockConfig.hopConfig w i j hij hw from hv])
        (fun h ↦ absurd (Finset.mem_univ v₀) h), bosonHop_apply_ne hij]
      simp only [eq_true hw, ↓reduceDIte, ↓reduceIte, v₀]
      let r := |((Real.sqrt ((w.occ i + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt (w.occ j : ℝ) : ℂ) *
        ρ t w v₀).im|
      have hcs : r ≤ (Real.sqrt (v₀.occ i : ℝ) * Real.sqrt (mottProb (ρ t) v₀)) *
          (Real.sqrt (w.occ j : ℝ) * Real.sqrt (mottProb (ρ t) w)) :=
        (Complex.abs_im_le_norm _).trans <| by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            show v₀.occ i = w.occ i + 1 by simp [v₀], mottProb_eq_re]
          exact (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
            (densityMatrix_offDiag_cauchySchwarz hρ w v₀)) (by positivity)).trans_eq
            (by rw [Real.sqrt_mul (by simpa [mottProb_eq_re] using hp w)]; ring)
      have h2ab : 2 * r ≤
          (v₀.occ i : ℝ) * mottProb (ρ t) v₀ + (w.occ j : ℝ) * mottProb (ρ t) w := by
        calc 2 * r
            ≤ 2 * ((Real.sqrt (v₀.occ i : ℝ) * Real.sqrt (mottProb (ρ t) v₀)) *
                (Real.sqrt (w.occ j : ℝ) * Real.sqrt (mottProb (ρ t) w))) := by gcongr
          _ = 2 * (Real.sqrt (v₀.occ i : ℝ) * Real.sqrt (mottProb (ρ t) v₀)) *
                (Real.sqrt (w.occ j : ℝ) * Real.sqrt (mottProb (ρ t) w)) := (mul_assoc _ _ _).symm
          _ ≤ (Real.sqrt (v₀.occ i : ℝ) * Real.sqrt (mottProb (ρ t) v₀)) ^ 2 +
                (Real.sqrt (w.occ j : ℝ) * Real.sqrt (mottProb (ρ t) w)) ^ 2 :=
              two_mul_le_add_sq _ _
          _ = (v₀.occ i : ℝ) * mottProb (ρ t) v₀ + (w.occ j : ℝ) * mottProb (ρ t) w := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
                Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hp v₀), Real.sq_sqrt (hp w)]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        show 2 * |model.hopping t i j| * r = |model.hopping t i j| * (2 * r) by ring]
      exact (mul_le_mul (fockPathDist_hop_le' z w i j hij hw)
        (mul_le_mul_of_nonneg_left h2ab (abs_nonneg _)) (by positivity)
        (Real.rpow_nonneg dist_nonneg _)).trans_eq (by dsimp [c]; ring)
    · rw [Finset.sum_eq_zero fun v _ ↦ by simp [bosonHop_apply_ne hij, hw]]
      have hw0 : w.occ j = 0 := Nat.eq_zero_of_not_pos hw
      simp [hw0]
  refine (Finset.sum_le_sum fun w _ ↦ hrow w).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (sum_hopConfig_occ_le i j hij (g := fun v ↦ (v.occ i : ℝ) * mottProb (ρ t) v)
      fun v ↦ mul_nonneg (Nat.cast_nonneg _) (hp v)) le_rfl) (by positivity)

lemma sum_fockPathDist_mul_abs_mottFlow_le {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    {model : LongRangeBoseHubbard Λ N} {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {t : ℝ} (hρ : (ρ t).IsDensityMatrix) {z : ℝ} (hz_lt : (D : ℝ) < α - z) :
    (1 / 2 : ℝ) * ∑ v : FockConfig Λ N, ∑ w : FockConfig Λ N,
        fockPathDist z v w * |mottFlow model ρ t v w| ≤
      (N : ℝ) * J * γ * (riemannZeta ((α - z - D + 1 : ℝ) : ℂ)).re := by
  let wfn i j : ℝ := dist i.1 j.1 ^ z * |model.hopping t i j|
  let T (v w : FockConfig Λ N) (i j : Λ) :=
    fockPathDist z v w * |2 * model.hopping t i j * (bosonHop i j v w * ρ t w v).im|
  have hvw_le v w : fockPathDist z v w * |mottFlow model ρ t v w| ≤
      ∑ i : Λ, ∑ j ∈ Finset.univ.erase i, T v w i j := by
    by_cases hvw : v = w; · subst hvw; simp [T, fockPathDist_self]
    have hm : mottFlow model ρ t v w = 2 * (model.hamiltonian t v w * ρ t w v).im := by
      rw [mottFlow_def, ← hρ.isHermitian.apply v w, ← (model.hamiltonian_isHermitian t).apply w v]
      simp [Complex.mul_re]; ring
    rw [hm, hamiltonian_apply_ne model t hvw, Finset.sum_mul, Complex.im_sum, Finset.mul_sum]
    simp_rw [Finset.sum_mul, Complex.im_sum, Finset.mul_sum, mul_assoc, Complex.im_ofReal_mul]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) (fockPathDist_nonneg z v w)).trans_eq ?_
    simp_rw [Finset.mul_sum, T, ← mul_assoc]
  have hswap : (∑ v, ∑ w, ∑ i : Λ, ∑ j ∈ Finset.univ.erase i, T v w i j) =
      ∑ i : Λ, ∑ j ∈ Finset.univ.erase i, ∑ w, ∑ v, T v w i j := by
    conv_lhs => arg 2; ext v; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum_occ : ∑ i : Λ, ∑ v : FockConfig Λ N, (v.occ i : ℝ) * mottProb (ρ t) v = (N : ℝ) := by
    rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul Finset.univ _
      _).symm.trans (congrArg (· * mottProb (ρ t) v) (show (∑ i : Λ, (v.occ i : ℝ)) = N from
        mod_cast v.sum_eq))).trans (by rw [← Finset.mul_sum, sum_mottProb_eq_one hρ, mul_one])
  refine ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦
    hvw_le v w).trans_eq hswap) (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
        sum_vw_fock_hop_le model hρ z (Finset.ne_of_mem_erase hj).symm) (by norm_num))).trans ?_
  rw [sum_erase_symm_add wfn (fun i j ↦ by simp [wfn, dist_comm, model.hopping_symm t i j])]
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (sum_dist_rpow_mul_abs_hopping_le hΛ_unit hΛ_shell hJ hpow t hz_lt i)
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (mottProb_nonneg hρ v))).trans_eq
    (by rw [← Finset.sum_mul, hsum_occ]; ring)
end ConcentrationsAndMottFlow

/-! ### 4. Main Theorems and Joint Non-Vacuity Witness -/

section MainTheorems

private lemma integral_half_sum_le {ι : Type*} [Fintype ι] (B : ι → Finset ι) (c : ι → ι → ℝ)
    (f : ℝ → ι → ι → ℝ) {τ C : ℝ} (hτ : 0 ≤ τ) (hcont : ∀ i j, ContinuousOn (f · i j)
      (Set.Icc 0 τ)) (hpt : ∀ t ∈ Set.Icc 0 τ, (1 / 2 : ℝ) * ∑ i, ∑ j ∈ B i, c i j * |f t i j|
      ≤ C) : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..τ, ∑ i : ι, ∑ j ∈ B i, c i j * |f t i j| ≤ τ * C :=
  (intervalIntegral.integral_const_mul _ _).symm.trans_le <| (intervalIntegral.integral_mono_on
    hτ ((continuousOn_const.mul <| continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _
      fun j _ ↦ continuousOn_const.mul (hcont i j).abs).intervalIntegrable_of_Icc hτ)
    intervalIntegrable_const hpt).trans_eq (by simp)
private lemma mottProb_eq_zero_of_regionLe {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} (hρ : ρ.IsDensityMatrix) (Z : Finset Λ)
    (N₀ : ℕ) (hinit : quantumExp ρ (regionNumberLeProj Z N₀) = 1) {v : FockConfig Λ N}
    (hv : ¬ v.regionOcc Z ≤ N₀) : mottProb ρ v = 0 := by
  have h1 : ∑ u : FockConfig Λ N with u.regionOcc Z ≤ N₀, mottProb ρ u = 1 := by
    simpa [mottProb_eq_re] using (quantumExp_regionNumberLeProj Z N₀).symm.trans hinit
  linarith [mottProb_nonneg hρ v, sum_mottProb_eq_one hρ, Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun u : FockConfig Λ N ↦ u.regionOcc Z ≤ N₀) (mottProb ρ), Finset.single_le_sum
      (f := mottProb ρ) (fun u _ ↦ mottProb_nonneg hρ u) (Finset.mem_filter.2
        ⟨Finset.mem_univ v, hv⟩ : v ∈ Finset.univ.filter fun u : FockConfig Λ N ↦
          ¬ u.regionOcc Z ≤ N₀)]

/-- **Theorem 1 (Transport Speed Limit)**: if an excess fraction `μ` (in particular `μ ∈ (0, 1]`,
while `0 < ε < α - D` already ensures `D < α`) is transported from `X` to a disjoint region `Y`
over `[0, τ]`, then `κ₁ * d_{XY} ^ αε ≤ τ` with `αε = min 1 (α - D - ε)` and
`κ₁ = (J * γ * ζ(α - αε - D + 1))⁻¹ * μ`. -/
theorem theorem1_transport_speed_limit {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (hN : 0 < N) (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) {μ : ℝ}
    (hmass : quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) + μ ≤
      quantumExp (ρ τ) (concentrationOp Y)) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < α - D) :
    let αε : ℝ := min 1 (α - D - ε)
    let κ₁ : ℝ := (J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re)⁻¹ * μ
    κ₁ * regionDist X Y hX hY ^ αε ≤ τ := by
  intro αε κ₁; have hαε : 0 < αε := lt_min zero_lt_one (by linarith)
  have hz : (D : ℝ) < α - αε := by linarith [min_le_right 1 (α - D - ε)]
  obtain ⟨_, hγ, hzeta⟩ := exists_pos_gamma_of_disjoint hΛ_unit hΛ_shell hX hY hdisj hz
  let c (i j : Λ) : ℝ := dist i.1 j.1 ^ αε; let B (i : Λ) := Finset.univ.erase i
  let x t (i : Λ) := siteConc (ρ t) i; have hx t ht i := siteConc_nonneg (hvn.density t ht) i
  have hsl := (unified_speed_limit_integral B (fun _ _ ↦ by simp [B, ne_comm]) c (fun _ ↦ by
    simp [c, hαε.ne']) (fun _ _ ↦ by simp [c, dist_comm]) (fun i j k ↦ dist_rpow_triangle hαε.le
    (min_le_left _ _) i.1 j.1 k.1) x (siteFlow model ρ) hτ (hx 0 ⟨le_rfl, hτ⟩) (hx τ ⟨hτ, le_rfl⟩)
    (fun t ht ↦ siteFlow_antisymm model (hvn.density t ht).isHermitian)
    (fun t ht ↦ hasDerivAt_siteConc hvn ht) (siteFlow_continuousOn hvn)).2
  have hd1 := one_le_regionDist hΛ_unit hX hY hdisj
  have hd_nn : 0 ≤ regionDist X Y hX hY ^ αε := Real.rpow_nonneg (by linarith) _
  have hW := region_transfer_le_wassersteinDist (fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
    (hx 0 ⟨le_rfl, hτ⟩) (hx τ ⟨hτ, le_rfl⟩) ((sum_siteConc_eq_one hN (hvn.density 0
      ⟨le_rfl, hτ⟩)).trans (sum_siteConc_eq_one hN (hvn.density τ ⟨hτ, le_rfl⟩)).symm) X Y hd_nn
    fun i hi j hj ↦ Real.rpow_le_rpow (by linarith)
      (by simpa [dist_comm] using regionDist_le hX hY hj hi) hαε.le
  have hint := integral_half_sum_le B c (siteFlow model ρ) hτ (siteFlow_continuousOn hvn) fun t
    ht ↦ have hρt := hvn.density t ht; ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (abs_siteFlow_le model hρt i j)
      (Real.rpow_nonneg dist_nonneg _)).trans_eq (mul_assoc _ _ _).symm) (by norm_num)).trans_eq
      (sum_erase_symm_add (fun i j ↦ c i j * |model.hopping t i j|) (fun i j ↦ by simp [c,
      dist_comm, model.hopping_symm t i j]) (x t))).trans ((Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (sum_dist_rpow_mul_abs_hopping_le hΛ_unit hΛ_shell hJ hpow t hz i)
      (hx t ht i)).trans_eq (by rw [← Finset.sum_mul, sum_siteConc_eq_one hN hρt, one_mul]))
  rw [show κ₁ * regionDist X Y hX hY ^ αε = (μ * regionDist X Y hX hY ^ αε) /
    (J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re) by dsimp [κ₁]; ring]
  exact (div_le_iff₀ (by positivity)).2 (((mul_comm μ _ ▸ mul_le_mul_of_nonneg_left (by
    rw [← regionConc_eq_sum (ρ τ) Y, ← regionConc_eq_sum (ρ 0) (Finset.univ \ X)]
    linarith : μ ≤ ∑ i ∈ Y, x τ i - ∑ j ∈ Finset.univ \ X, x 0 j) hd_nn).trans hW).trans
    (hsl.trans hint))

/-- Linear light-cone regime (`α > D + 1`): `[J γ ζ(α - D)]⁻¹ μ d_{XY} ≤ τ`. -/
theorem theorem1_linear_regime {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (hN : 0 < N) (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hα_lin : (D : ℝ) + 1 < α) (hpow : model.HasPowerLawHopping J α)
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdisj : Disjoint X Y) {μ : ℝ} (hmass : quantumExp (ρ 0)
      (concentrationOp (Finset.univ \ X)) + μ ≤ quantumExp (ρ τ) (concentrationOp Y)) :
    (J * γ * (riemannZeta ((α - D : ℝ) : ℂ)).re)⁻¹ * μ * regionDist X Y hX hY ≤ τ := by
  simpa [min_eq_left (by linarith : 1 ≤ α - (D : ℝ) - (α - D - 1)), show α - 1 - (D : ℝ) + 1 =
    α - D by ring, Real.rpow_one] using theorem1_transport_speed_limit hΛ_unit hΛ_shell hN model
    hJ hpow hτ hvn hX hY hdisj hmass (ε := α - D - 1) (by linarith) (by linarith)

/-- Sublinear light-cone regime (`D < α ≤ D + 1`, via `0 < ε < α - D`):
`[J γ ζ(1 + ε)]⁻¹ μ d_{XY} ^ (α - D - ε) ≤ τ`. -/
theorem theorem1_sublinear_regime {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (hN : 0 < N) (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hα_hi : α ≤ (D : ℝ) + 1) (hpow : model.HasPowerLawHopping J α)
    {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hdisj : Disjoint X Y) {μ : ℝ} (hmass : quantumExp (ρ 0)
      (concentrationOp (Finset.univ \ X)) + μ ≤ quantumExp (ρ τ) (concentrationOp Y))
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < α - D) :
    (J * γ * (riemannZeta ((1 + ε : ℝ) : ℂ)).re)⁻¹ * μ * regionDist X Y hX hY ^ (α - D - ε) ≤
      τ := by
  simpa [min_eq_right (by linarith : α - (D : ℝ) - ε ≤ 1), show α - (α - (D : ℝ) - ε) - D + 1 =
    1 + ε by ring] using theorem1_transport_speed_limit hΛ_unit hΛ_shell hN model hJ hpow hτ hvn hX
    hY hdisj hmass hε0 hε_lt

/-- **Theorem 2 (Bosonic Transport Probability Bound)**: if initially at most `N₀` bosons lie
outside `X`, then `⟨P_{n_Y ≥ N₀ + ΔN₀}⟩_{ρ_τ} ≤ (κ₂ * N / ΔN₀) * (τ / d_{XY} ^ αε)`. Holds for all
`N : ℕ` (including `N = 0`) and `0 < ε < α - D`. -/
theorem theorem2_probability_bound {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) {N₀ ΔN₀ : ℕ} (hΔ : 0 < ΔN₀)
    (hinit : quantumExp (ρ 0) (regionNumberLeProj (Finset.univ \ X) N₀) = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < α - D) :
    let αε : ℝ := min 1 (α - D - ε)
    let κ₂ : ℝ := J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re
    quantumExp (ρ τ) (regionNumberGeProj Y (N₀ + ΔN₀)) ≤
      (κ₂ * (N : ℝ) / (ΔN₀ : ℝ)) * (τ / regionDist X Y hX hY ^ αε) := by
  intro αε κ₂; have hαε : 0 < αε := lt_min zero_lt_one (by linarith)
  have hz : (D : ℝ) < α - αε := by linarith [min_le_right 1 (α - D - ε)]
  let B : FockConfig Λ N → Finset (FockConfig Λ N) := fun _ ↦ Finset.univ
  let p t v := mottProb (ρ t) v; have hp t ht v := mottProb_nonneg (hvn.density t ht) v
  let T := Finset.univ.filter fun v : FockConfig Λ N ↦ N₀ + ΔN₀ ≤ v.regionOcc Y
  have hsl := (unified_speed_limit_integral B (fun _ _ ↦ by simp [B]) (fockPathDist αε)
    (fockPathDist_self αε) (fockPathDist_symm αε) (fockPathDist_triangle αε) p (mottFlow model ρ)
    hτ (hp 0 ⟨le_rfl, hτ⟩) (hp τ ⟨hτ, le_rfl⟩) (fun t ht ↦ mottFlow_antisymm model
      (hvn.density t ht).isHermitian) (fun t ht ↦ hasDerivAt_mottProb hvn ht)
    (mottFlow_continuousOn hvn)).2
  have hW := subset_support_le_wassersteinDist (S₀ := Finset.univ.filter fun v : FockConfig Λ N ↦
      v.regionOcc (Finset.univ \ X) ≤ N₀) (T := T) (d := (ΔN₀ : ℝ) * regionDist X Y hX hY ^ αε)
    (fockPathDist_nonneg αε) (hp 0 ⟨le_rfl, hτ⟩) (hp τ ⟨hτ, le_rfl⟩) ((sum_mottProb_eq_one
      (hvn.density 0 ⟨le_rfl, hτ⟩)).trans (sum_mottProb_eq_one (hvn.density τ ⟨hτ, le_rfl⟩)).symm)
    (fun v hv ↦ mottProb_eq_zero_of_regionLe (hvn.density 0 ⟨le_rfl, hτ⟩) _ N₀ hinit
      fun hle ↦ hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, hle⟩))
    fun u hu v hv ↦ fockPathDist_symm αε u v ▸ fockPathDist_transfer_lower_bound hαε.le
      (min_le_left _ _) hX hY hdisj (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hu).2
  have hint := integral_half_sum_le (C := (N : ℝ) * κ₂) B (fockPathDist αε) (mottFlow model ρ)
    hτ (mottFlow_continuousOn hvn) fun t ht ↦ (sum_fockPathDist_mul_abs_mottFlow_le hΛ_unit
      hΛ_shell hJ hpow (hvn.density t ht) hz).trans_eq (by dsimp [κ₂]; ring)
  rw [show (κ₂ * (N : ℝ) / (ΔN₀ : ℝ)) * (τ / regionDist X Y hX hY ^ αε) =
    (τ * ((N : ℝ) * κ₂)) / ((ΔN₀ : ℝ) * regionDist X Y hX hY ^ αε) by ring]
  refine (le_div_iff₀ (mul_pos (by exact_mod_cast hΔ) (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (one_le_regionDist hΛ_unit hX hY hdisj)) αε))).2 ?_
  rw [mul_comm, ← show ∑ u ∈ T, p τ u = quantumExp (ρ τ) (regionNumberGeProj Y (N₀ + ΔN₀)) by
    simp [T, p, mottProb_eq_re, quantumExp_regionNumberGeProj]]; exact hW.trans (hsl.trans hint)

/-- Macroscopic probability bound in terms of `μ := ΔN₀ / N` and
threshold `ξ := (N₀ + ΔN₀) / N`. -/
theorem theorem2_macroscopic_prob_bound {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (hN : 0 < N) (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) {N₀ ΔN₀ : ℕ} (hΔ : 0 < ΔN₀)
    (hinit : quantumExp (ρ 0) (regionNumberLeProj (Finset.univ \ X) N₀) = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < α - D) :
    let αε : ℝ := min 1 (α - D - ε)
    let κ₂ : ℝ := J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re
    let μ : ℝ := (ΔN₀ : ℝ) / (N : ℝ)
    let ξ : ℝ := ((N₀ + ΔN₀ : ℕ) : ℝ) / (N : ℝ)
    regionNumberGeProj Y (N₀ + ΔN₀) = Matrix.diagonal (fun v : FockConfig Λ N ↦
        if ξ ≤ (v.regionOcc Y : ℝ) / (N : ℝ) then (1 : ℂ) else 0) ∧
      quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) + μ ≤ ξ ∧
      quantumExp (ρ τ) (regionNumberGeProj Y (N₀ + ΔN₀)) ≤
        κ₂ * μ⁻¹ * τ * (regionDist X Y hX hY ^ αε)⁻¹ := by
  intro αε κ₂ μ ξ; have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hρ0 := hvn.density 0 ⟨le_rfl, hτ⟩
  have hproj : regionNumberGeProj Y (N₀ + ΔN₀) = Matrix.diagonal (fun v : FockConfig Λ N ↦
      if ξ ≤ (v.regionOcc Y : ℝ) / (N : ℝ) then (1 : ℂ) else 0) := by
    rw [regionNumberGeProj_def]; congr 1; funext v
    have hiff : N₀ + ΔN₀ ≤ v.regionOcc Y ↔ ξ ≤ (v.regionOcc Y : ℝ) / (N : ℝ) := by
      dsimp [ξ]; rw [div_le_div_iff_of_pos_right hNpos]; exact_mod_cast Iff.rfl
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (hiff.1 h1) h2 | exact absurd (hiff.2 h2) h1
  have hx0_le : quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) ≤ (N₀ : ℝ) / (N : ℝ) := by
    rw [quantumExp_concentrationOp_eq_sum]; refine (Finset.sum_le_sum fun v _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, sum_mottProb_eq_one hρ0, mul_one])
    by_cases hv : v.regionOcc (Finset.univ \ X) ≤ N₀
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.2 hv) hNpos.le)
        (mottProb_nonneg hρ0 v)
    · rw [mottProb_eq_zero_of_regionLe hρ0 _ N₀ hinit hv, mul_zero, mul_zero]
  refine ⟨hproj, by dsimp [μ, ξ] at *; push_cast; linarith [add_div (N₀ : ℝ) ΔN₀ N],
    (show (κ₂ * (N : ℝ) / (ΔN₀ : ℝ)) * (τ / regionDist X Y hX hY ^ αε) =
      κ₂ * μ⁻¹ * τ * (regionDist X Y hX hY ^ αε)⁻¹ by dsimp [μ]; rw [inv_div]; ring) ▸
      theorem2_probability_bound hΛ_unit hΛ_shell model hJ hpow hτ hvn hX hY hdisj hΔ hinit hε0
        hε_lt⟩

/-- Markov inequality lower bound on the region occupation tail probability. -/
theorem markov_region_prob_lower_bound {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {N : ℕ}
    (hN : 0 < N) {ρ : Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ} (hρ : ρ.IsDensityMatrix)
    (Y : Finset Λ) {a : ℝ} (ha : a < 1) :
    quantumExp ρ (Matrix.diagonal fun v : FockConfig Λ N ↦
        if (v.regionOcc Y : ℝ) / (N : ℝ) ≤ a then (1 : ℂ) else 0) ≤
      (1 - quantumExp ρ (concentrationOp Y)) / (1 - a) ∧
    (quantumExp ρ (concentrationOp Y) - a) / (1 - a) ≤
      quantumExp ρ (Matrix.diagonal fun v : FockConfig Λ N ↦
        if a ≤ (v.regionOcc Y : ℝ) / (N : ℝ) then (1 : ℂ) else 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN; have h1a : 0 < 1 - a := by linarith
  have hdiag (p : FockConfig Λ N → Prop) [DecidablePred p] : quantumExp ρ (Matrix.diagonal fun v ↦
      if p v then (1 : ℂ) else 0) = ∑ v : FockConfig Λ N with p v, mottProb ρ v := by
    simp [quantumExp_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
      apply_ite Complex.re, Complex.re_sum, mottProb_eq_re, Finset.sum_filter]
  have hmarkov : (∑ v : FockConfig Λ N with (v.regionOcc Y : ℝ) / (N : ℝ) ≤ a, mottProb ρ v) ≤
      (1 - quantumExp ρ (concentrationOp Y)) / (1 - a) := by
    rw [le_div_iff₀ h1a, mul_comm, show 1 - quantumExp ρ (concentrationOp Y) =
      ∑ v : FockConfig Λ N, (1 - (v.regionOcc Y : ℝ) / (N : ℝ)) * mottProb ρ v from by
      conv_lhs => rw [← sum_mottProb_eq_one hρ, quantumExp_concentrationOp_eq_sum]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.mul_sum]
    exact (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right (by linarith
      [(Finset.mem_filter.1 hv).2]) (mottProb_nonneg hρ v)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ mul_nonneg
        (by linarith [(div_le_one hNpos).2 (Nat.cast_le.2 (v.regionOcc_le Y))])
        (mottProb_nonneg hρ v))
  have hsum1 : 1 ≤ (∑ v : FockConfig Λ N with (v.regionOcc Y : ℝ) / (N : ℝ) ≤ a, mottProb ρ v) +
      ∑ v : FockConfig Λ N with a ≤ (v.regionOcc Y : ℝ) / (N : ℝ), mottProb ρ v := by
    rw [← sum_mottProb_eq_one hρ, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ by have hp := mottProb_nonneg hρ v; split_ifs <;> linarith
  refine ⟨(hdiag _).trans_le hmarkov, ?_⟩; rw [hdiag]
  linarith [show 1 - (1 - quantumExp ρ (concentrationOp Y)) / (1 - a) =
    (quantumExp ρ (concentrationOp Y) - a) / (1 - a) by field_simp [h1a.ne']; ring]

/-- Derivation of the qualitative speed limit from `theorem2_probability_bound` and
`markov_region_prob_lower_bound`. Makes explicit `x_{X_c}(0) = N₀ / N` (`hx0_eq`) and
`μ' = ΔN₀ / N < μ` so Eq. `eq:thm2.cor` follows directly from Theorem 2 (`eq:prob.bound`), whereas
`theorem1_transport_speed_limit` holds unconditionally for arbitrary initial states without
`hx0_eq`. -/
theorem theorem2_markov_derivation {D : ℕ} {Λ : Finset (EuclideanSpace ℝ (Fin D))}
    (hΛ_unit : IsUnitSpacedLattice Λ) {γ : ℝ} (hΛ_shell : HasShellBound Λ D γ) {N : ℕ}
    (hN : 0 < N) (model : LongRangeBoseHubbard Λ N) {J α : ℝ} (hJ : 0 < J)
    (hpow : model.HasPowerLawHopping J α) {ρ : ℝ → Matrix (FockConfig Λ N) (FockConfig Λ N) ℂ}
    {τ : ℝ} (hτ : 0 ≤ τ) (hvn : IsVonNeumannEvolution model ρ τ) {X Y : Finset Λ}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hdisj : Disjoint X Y) {μ : ℝ} (hμ0 : 0 < μ)
    (hmass : quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) + μ ≤
      quantumExp (ρ τ) (concentrationOp Y)) {N₀ ΔN₀ : ℕ} (hΔ : 0 < ΔN₀)
    (hinit : quantumExp (ρ 0) (regionNumberLeProj (Finset.univ \ X) N₀) = 1)
    (hx0_eq : quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) = (N₀ : ℝ) / (N : ℝ))
    (hμ'_lt : (ΔN₀ : ℝ) / (N : ℝ) < μ) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < α - D) :
    let αε : ℝ := min 1 (α - D - ε)
    let κ₁ : ℝ := (J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re)⁻¹ * μ
    let xXc0 : ℝ := quantumExp (ρ 0) (concentrationOp (Finset.univ \ X))
    let μ' : ℝ := (ΔN₀ : ℝ) / (N : ℝ)
    ((quantumExp (ρ τ) (concentrationOp Y) - xXc0 - μ') / (1 - xXc0 - μ') ≤
        quantumExp (ρ τ) (regionNumberGeProj Y (N₀ + ΔN₀))) ∧
      (μ' * (μ - μ') / (μ * (1 - xXc0 - μ'))) * κ₁ * regionDist X Y hX hY ^ αε ≤ τ := by
  intro αε κ₁ xXc0 μ'
  have hxY_le1 : quantumExp (ρ τ) (concentrationOp Y) ≤ 1 := regionConc_eq_sum (ρ τ) Y ▸
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ siteConc_nonneg (hvn.density τ ⟨hτ, le_rfl⟩)
      i).trans_eq (sum_siteConc_eq_one hN (hvn.density τ ⟨hτ, le_rfl⟩))
  have ha_lt1 : xXc0 + μ' < 1 := by dsimp [xXc0, μ'] at *; linarith
  have h1a_pos : 0 < 1 - xXc0 - μ' := by linarith
  have heq : xXc0 + μ' = ((N₀ + ΔN₀ : ℕ) : ℝ) / (N : ℝ) := by
    change quantumExp (ρ 0) (concentrationOp (Finset.univ \ X)) + (ΔN₀ : ℝ) / (N : ℝ) = _
    rw [hx0_eq]; push_cast; ring
  obtain ⟨hproj, -, h2⟩ := theorem2_macroscopic_prob_bound hΛ_unit hΛ_shell hN model hJ hpow hτ
    hvn hX hY hdisj hΔ hinit hε0 hε_lt
  have hprob_lb := (markov_region_prob_lower_bound hN (hvn.density τ ⟨hτ, le_rfl⟩) Y ha_lt1).2
  rw [heq, ← hproj] at hprob_lb; simp only [← heq, sub_add_eq_sub_sub] at hprob_lb
  obtain ⟨_, hγ, hzeta⟩ := exists_pos_gamma_of_disjoint hΛ_unit hΛ_shell hX hY hdisj
    (by linarith [min_le_right 1 (α - D - ε)] : (D : ℝ) < α - αε)
  have hκ₂_pos : 0 < J * γ * (riemannZeta ((α - αε - D + 1 : ℝ) : ℂ)).re := by positivity
  have hd_pos := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_regionDist hΛ_unit hX hY
    hdisj)) αε
  have hμ'_pos : 0 < μ' := by dsimp [μ']; positivity
  refine ⟨hprob_lb, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (sub_le_sub_right
    (le_sub_iff_add_le'.2 hmass) μ') h1a_pos.le).trans (hprob_lb.trans h2))
    (mul_nonneg (mul_nonneg hμ'_pos.le hd_pos.le) (inv_nonneg.2 hκ₂_pos.le))
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · dsimp only [κ₁]; field_simp [hμ0.ne', h1a_pos.ne', hκ₂_pos.ne']
  · dsimp only [αε] at hzeta hκ₂_pos hd_pos; dsimp only [αε, μ']
    field_simp [hzeta.ne', hκ₂_pos.ne', hμ'_pos.ne', hd_pos.ne']

section NonVacuityHelpers
open scoped Matrix.Norms.Operator
private def nvP0 := intLatticePoint 1 (fun _ ↦ 0)
private def nvP1 := intLatticePoint 1 (fun _ ↦ 1)
private def nvLat : Finset (EuclideanSpace ℝ (Fin 1)) := {nvP0, nvP1}
private lemma nvLat_sub : nvLat ⊆ intLatticeBox 1 1 := fun _ hx ↦ mem_intLatticeBox_iff.2 <|
  (Finset.mem_insert.1 hx).elim (fun h ↦ ⟨_, fun _ ↦ by norm_num, h.symm⟩)
    fun h ↦ ⟨_, fun _ ↦ by norm_num, (Finset.mem_singleton.1 h).symm⟩
private def nvS0 : nvLat := ⟨nvP0, Finset.mem_insert_self nvP0 _⟩
private def nvS1 : nvLat := ⟨nvP1, Finset.mem_insert_of_mem (Finset.mem_singleton_self nvP1)⟩
private lemma nvS_ne : nvS0 ≠ nvS1 := fun h ↦ by
  simpa using congr_fun ((intLatticePoint 1).injective (congrArg Subtype.val h)) 0
private lemma nvUniv : (Finset.univ : Finset nvLat) = {nvS0, nvS1} := by
  ext k; simpa using
    (Finset.mem_insert.1 k.2).imp Subtype.ext (Subtype.ext ∘ Finset.mem_singleton.1)
private def nvModel : LongRangeBoseHubbard nvLat 3 := ⟨fun _ i j ↦ if i ≠ j then 1 else 0,
  fun _ i j ↦ by by_cases h : i = j <;> simp [h, Ne.symm], fun _ ↦ Matrix.diagonal fun v ↦
    (((∑ k : nvLat, v.occ k * (v.occ k - 1) : ℕ) : ℝ) : ℂ),
  fun _ ↦ (isDiagonalInMottBasis_iff _).2 ⟨_, rfl⟩⟩
private lemma nvModel_pow : nvModel.HasPowerLawHopping 1 3 := by
  have hd : dist nvS0.1 nvS1.1 = 1 := by
    have : dist nvS0.1 nvS1.1 ^ 2 = 1 := (EuclideanSpace.dist_sq_eq _ _).trans <| by
      rw [Fin.sum_univ_one]; simp [nvS0, nvS1, nvP0, nvP1, Real.dist_eq]
    nlinarith [dist_nonneg (x := nvS0.1) (y := nvS1.1)]
  rw [nvModel.hasPowerLawHopping_iff]; intro _ i j hij
  rcases Finset.mem_insert.1 (nvUniv ▸ Finset.mem_univ i) with rfl | hi <;> rcases
    Finset.mem_insert.1 (nvUniv ▸ Finset.mem_univ j) with rfl | hj <;>
    simp_all [nvModel, nvS_ne, nvS_ne.symm, dist_comm]
private def nvV0 : FockConfig nvLat 3 := FockConfig.singleSite nvS0 3
private def nvTraj (t : ℝ) : Matrix (FockConfig nvLat 3) (FockConfig nvLat 3) ℂ :=
  let U := NormedSpace.exp (t • (-Complex.I • nvModel.hamiltonian 0)); U * mottProj nvV0 * Uᴴ
private lemma nvTraj_hasDerivAt (s : ℝ) : HasDerivAt nvTraj
    (-Complex.I • (nvModel.hamiltonian 0 * nvTraj s - nvTraj s * nvModel.hamiltonian 0)) s := by
  let H := nvModel.hamiltonian 0; have hH := nvModel.hamiltonian_isHermitian 0
  let F : ℝ → Matrix (FockConfig nvLat 3) (FockConfig nvLat 3) ℂ := fun r ↦
    NormedSpace.exp (r • (-Complex.I • H)) * mottProj nvV0 * NormedSpace.exp (r • (Complex.I • H))
  have hop : HasDerivAt F (-Complex.I • (H * F s - F s * H)) s :=
    (((hasDerivAt_exp_smul_const' (-Complex.I • H) s).mul_const _).mul
      (hasDerivAt_exp_smul_const (Complex.I • H) s)).congr_deriv (by
        simp only [F, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_sub,
          neg_smul, sub_neg_eq_add]; ext a b; rfl)
  rw [show nvTraj = F from funext fun r ↦ by
    dsimp [nvTraj, F]; congr 1
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      show Hᴴ = H from hH.eq]; simp]
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_iff_tendsto.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hasDerivAt_iff_tendsto.mp hop)
      (fun _ ↦ by positivity) fun r ↦ mul_le_mul_of_nonneg_left
        (Matrix.norm_apply_le_linfty_opNorm (F r - F s - (r - s) • _) i j) (by positivity)
end NonVacuityHelpers

/-- **Joint intended-domain non-vacuity witness**: an explicit interacting `D = 1` two-site
lattice with `N = 3` bosons, nonzero hopping `J = 1`, power exponent `α = 3`, nonzero diagonal
Hubbard interaction, and unitary von Neumann trajectory witnessing all hypotheses and conclusions
of `theorem1_transport_speed_limit` and `theorem2_probability_bound` simultaneously at a
positive time `τ > 0` with `x_Y(τ) > μ > 0`. -/
theorem nonvacuity_theorem1_theorem2_witness :
    ∃ (Λ : Finset (EuclideanSpace ℝ (Fin 1))) (γ : ℝ) (model : LongRangeBoseHubbard Λ 3)
      (ρ : ℝ → Matrix (FockConfig Λ 3) (FockConfig Λ 3) ℂ) (τ μ : ℝ) (X Y : Finset Λ)
      (hX : X.Nonempty) (hY : Y.Nonempty), IsUnitSpacedLattice Λ ∧ HasShellBound Λ 1 γ ∧
      model.HasPowerLawHopping 1 3 ∧ model.interaction 0 ≠ 0 ∧ 0 < τ ∧
      IsVonNeumannEvolution model ρ τ ∧ Disjoint X Y ∧ 0 < μ ∧ μ ≤ 1 ∧
      μ < quantumExp (ρ τ) (concentrationOp Y) ∧ quantumExp (ρ 0) (concentrationOp
        (Finset.univ \ X)) + μ ≤ quantumExp (ρ τ) (concentrationOp Y) ∧ quantumExp (ρ 0)
        (regionNumberLeProj (Finset.univ \ X) 0) = 1 ∧ (1 * γ * (riemannZeta ((3 - min 1
        (3 - (1 : ℝ) - 1) - 1 + 1 : ℝ) : ℂ)).re)⁻¹ * μ * regionDist X Y hX hY ^ min 1
        (3 - (1 : ℝ) - 1) ≤ τ ∧ quantumExp (ρ τ) (regionNumberGeProj Y (0 + 1)) ≤ ((1 * γ *
        (riemannZeta ((3 - min 1 (3 - (1 : ℝ) - 1) - 1 + 1 : ℝ) : ℂ)).re) * (3 : ℝ) / (1 : ℝ)) *
        (τ / regionDist X Y hX hY ^ min 1 (3 - (1 : ℝ) - 1)) := by
  let H := nvModel.hamiltonian 0; have hH := nvModel.hamiltonian_isHermitian 0
  have hρ_dens t : (nvTraj t).IsDensityMatrix := (Matrix.isDensityMatrix_iff.2
    ⟨mottProj_def nvV0 ▸ Matrix.posSemidef_diagonal_iff.2 fun _ ↦ by split_ifs <;> simp,
      by rw [mottProj_def, Matrix.trace_diagonal]; simp⟩).conj_of_conjTranspose_mul_self <| by
    rw [← Matrix.exp_conjTranspose, show (t • (-Complex.I • H))ᴴ = -(t • (-Complex.I • H)) by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, show Hᴴ = H from hH.eq]; ext
      simp, Matrix.exp_neg_mul_exp]
  let w₁ := FockConfig.hopConfig nvV0 nvS1 nvS0 nvS_ne.symm (by simp [nvV0])
  have hw₁_ne : w₁ ≠ nvV0 := fun h ↦ by simpa [w₁, nvV0, nvS_ne] using congrArg (·.occ nvS0) h
  have hρ0_eq : nvTraj 0 = mottProj nvV0 := by simp [nvTraj]
  obtain ⟨τ, hτ_pos, hgτ⟩ : ∃ τ > 0, (nvTraj τ w₁ nvV0).im < 0 := by
    have hHw₁ : H w₁ nvV0 = (Real.sqrt 3 : ℂ) := by
      rw [show H w₁ nvV0 = nvModel.hamiltonian 0 w₁ nvV0 from rfl, hamiltonian_apply_ne _ _
        hw₁_ne, nvUniv, Finset.sum_pair nvS_ne, Finset.erase_insert (by simpa using nvS_ne),
        show ({nvS0, nvS1} : Finset nvLat).erase nvS1 = {nvS0} from by
          ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx, fun hx ↦ ⟨hx ▸ nvS_ne, Or.inl hx⟩⟩]
      simp [nvModel, nvS_ne, nvS_ne.symm, w₁, nvV0, bosonHop_apply_ne]
    have hder : HasDerivAt (fun t ↦ (nvTraj t w₁ nvV0).im) (-Real.sqrt 3) 0 := (by
      rw [hρ0_eq, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mottProj_def,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hHw₁]; simp [hw₁_ne] :
      ((-Complex.I • (H * nvTraj 0 - nvTraj 0 * H)) w₁ nvV0).im = -Real.sqrt 3) ▸
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mp (hasDerivAt_pi.mp
        (nvTraj_hasDerivAt 0) w₁) _)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 <| eventually_nhdsWithin_iff.1 <| by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.1 hder).eventually
        (gt_mem_nhds (neg_lt_zero.2 (Real.sqrt_pos.2 (by norm_num))))
    have hlt := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]; linarith)
      (half_pos hδ0).ne'
    rw [hρ0_eq, mottProj_def, Matrix.diagonal_apply_ne _ hw₁_ne, Complex.zero_im, sub_zero] at hlt
    exact ⟨δ / 2, half_pos hδ0, by nlinarith [mul_inv_cancel₀ (half_pos hδ0).ne']⟩
  let X : Finset nvLat := {nvS0}; let Y : Finset nvLat := {nvS1}
  have hxY_pos : 0 < quantumExp (nvTraj τ) (concentrationOp Y) := by
    have hp_w₁ : 0 < (nvTraj τ w₁ w₁).re := by
      nlinarith [densityMatrix_offDiag_cauchySchwarz (hρ_dens τ) w₁ nvV0, pow_le_pow_left₀
        (abs_nonneg _) (Complex.abs_im_le_norm (nvTraj τ w₁ nvV0)) 2, sq_abs (nvTraj τ w₁
        nvV0).im, sq_pos_of_neg hgτ, mottProb_eq_re (nvTraj τ) nvV0 ▸ mottProb_nonneg
        (hρ_dens τ) nvV0, mottProb_eq_re (nvTraj τ) w₁ ▸ mottProb_nonneg (hρ_dens τ) w₁]
    rw [regionConc_eq_sum, Finset.sum_singleton, siteConc_eq_inv_mul_sum]
    have ht := Finset.single_le_sum (fun v _ ↦ mul_nonneg (Nat.cast_nonneg (v.occ nvS1))
      (mottProb_eq_re (nvTraj τ) v ▸ mottProb_nonneg (hρ_dens τ) v)) (Finset.mem_univ w₁)
    simp only [show w₁.occ nvS1 = 1 by simp [w₁, nvV0, nvS_ne.symm], Nat.cast_one, one_mul] at ht
    norm_num; linarith
  let μ := min 1 (quantumExp (nvTraj τ) (concentrationOp Y) / 2)
  have hμ1 : μ ≤ 1 := min_le_left _ _; have hμ0 : 0 < μ := lt_min zero_lt_one (by positivity)
  have hμ_lt_Y : μ < quantumExp (nvTraj τ) (concentrationOp Y) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hocc0 : nvV0.regionOcc (Finset.univ \ X) = 0 := by
    rw [FockConfig.regionOcc_def]; exact Finset.sum_eq_zero fun k hk ↦ by simp [nvV0,
      show k ≠ nvS0 from fun h ↦ (Finset.mem_sdiff.1 hk).2 (Finset.mem_singleton.2 h)]
  have hmass : quantumExp (nvTraj 0) (concentrationOp (Finset.univ \ X)) + μ ≤
      quantumExp (nvTraj τ) (concentrationOp Y) := by
    rw [hρ0_eq, quantumExp_concentrationOp_eq_sum, Finset.sum_eq_single nvV0 (fun _ _ h ↦ by
      simp [h]) (fun h ↦ absurd (Finset.mem_univ nvV0) h), hocc0]; simpa using hμ_lt_Y.le
  have hinit : quantumExp (nvTraj 0) (regionNumberLeProj (Finset.univ \ X) 0) = 1 := by
    rw [hρ0_eq, quantumExp_regionNumberLeProj, Finset.sum_eq_single nvV0 (fun _ _ h ↦ by simp [h])
      fun hv ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ nvV0, hocc0.le⟩) hv]; simp
  have hdisj := Finset.disjoint_singleton.2 nvS_ne; have hX := Finset.singleton_nonempty nvS0
  have hY := Finset.singleton_nonempty nvS1
  have hΛ_unit := isUnitSpacedLattice_subset_intLattice nvLat_sub
  have hΛ_shell : HasShellBound nvLat 1 4 := by simpa using hasShellBound_intLattice 1 1 nvLat_sub
  have hvn : IsVonNeumannEvolution nvModel nvTraj τ := ⟨fun t _ ↦ hρ_dens t, fun t _ ↦ by
    simpa only [show nvModel.hamiltonian t = H from by
      simp only [H, LongRangeBoseHubbard.hamiltonian_def]; rfl] using nvTraj_hasDerivAt t,
    fun _ _ ↦ continuousOn_const⟩
  exact ⟨nvLat, 4, nvModel, nvTraj, τ, μ, X, Y, hX, hY, hΛ_unit, hΛ_shell, nvModel_pow,
    (fun h ↦ by have hv := congrArg (· nvV0 nvV0) h; simp [nvModel, nvV0] at hv), hτ_pos,
    hvn, hdisj, hμ0, hμ1, hμ_lt_Y, hmass, hinit, by
      simpa using theorem1_transport_speed_limit hΛ_unit hΛ_shell (by decide : 0 < 3) nvModel
        zero_lt_one nvModel_pow hτ_pos.le hvn hX hY hdisj hmass (ε := 1) zero_lt_one (by norm_num),
    by
      simpa using theorem2_probability_bound hΛ_unit hΛ_shell nvModel zero_lt_one nvModel_pow
        hτ_pos.le hvn hX hY hdisj (N₀ := 0) (ΔN₀ := 1) zero_lt_one hinit (ε := 1) zero_lt_one
        (by norm_num)⟩
end MainTheorems

end Papers.arxiv_2307_01059
