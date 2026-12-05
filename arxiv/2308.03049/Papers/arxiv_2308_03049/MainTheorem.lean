module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03049.InductiveConstruction
public import Papers.arxiv_2308_03049.LatticeDynamics

import Mathlib.Analysis.Real.Cardinality

/-!
# Theorem 1, Table of Norms, Corollaries 1–3, and Propositions 2 & 3/4

Assembles the main results of Alon Agin's *Constructing Displacement Vectors*
(`main.tex`), deducing Theorem 1 from Theorem 2 via Cauchy limit
passage and the scaling reduction `proposition_two`, together with Table `(4)`, Remark 1,
Remark 3 (`remark_three_necessity`), Corollaries 1–3, `proposition_four`, and a concrete
intended-domain witness.

## Main declarations

- **Core property and propositions**: `TheoremOneProperty`, `theoremOneProperty_def`,
  `theoremOneProperty_iff`, `theoremOneProperty_nnreal_smul_iff`, `proposition_two`,
  `proposition_four`.
- **Main theorem & Table `(4)`**: `theorem_one_of_fst_eq_one`, `theorem_one`,
  `theorem_one_table`.
- **Remarks and Corollaries 1–3**: `bestEllipsoidVal_le_uniformDirichletConst`,
  `corollary_one`, `corollary_one_diagQuad`, `corollary_one_diagQuad_self`, `corollary_two`,
  `corollary_three_pos`, `corollary_three_zero`, `IsIntLatticeBasis3.exists_linear_recurrence`,
  `remark_three_necessity`.
- **Concrete witness**: `theorem_one_concrete_witness`.

## Source correspondence

- `main.tex`, lines 163–218 (`Theorem 1`, eq. `(4)`):
  `TheoremOneProperty`, `theorem_one`, `theorem_one_table`.
- `main.tex`, lines 220–224 (`Remark 1`):
  `bestEllipsoidVal_le_uniformDirichletConst`, `corollary_one_diagQuad_self`.
- `main.tex`, lines 228–229 (`Remark 3`):
  `IsIntLatticeBasis3.exists_linear_recurrence`, `remark_three_necessity`.
- `main.tex`, lines 231–234 (`Corollary 1`):
  `corollary_one`, `corollary_one_diagQuad`, `corollary_one_diagQuad_self`.
- `main.tex`, lines 236–238 (`Corollary 2`):
  `corollary_two`.
- `main.tex`, lines 252–290 (`Corollary 3`):
  `corollary_three_pos`, `corollary_three_zero`.
- `main.tex`, lines 321–327 (`Proposition 2`):
  `proposition_two`.
- `main.tex`, lines 333–348 (`\label{Proposition4}`, Proposition 3):
  `proposition_four`.
- `main.tex`, lines 442–496
  (`Proof of Theorem 1 assuming Theorem 2`): `theorem_one_of_fst_eq_one`, `theorem_one`.

-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped Cardinal MatrixGroups NNReal

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Core Predicate, Criterion (`\label{Proposition4}`), and Scaling (`Proposition 2`)
-/

section PredicateAndPropositions

/-- Target property for a vector `v : Fin 2 → ℝ`: `v` is irrational, not badly approximable with
respect to `N`, and admits a best approximation sequence `(q, p)` whose long displacements have
norms in `I n`, directions in `coneRegion θ δ` alternating in opposite quadrants across
consecutive indices, denominators satisfying `q n ≡ z n [MOD m]` (`1 ≤ n`), and consecutive
triples forming `ℤ³`-bases for `n ≥ 2`. -/
def TheoremOneProperty (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ)
    (m : ℕ) (z : ℕ → ℕ) (v : Fin 2 → ℝ) : Prop :=
  v ∉ TauCeti.ratVecSet 2 ∧
  ¬ TauCeti.IsBadlyApproximableVec N v ∧
  ∃ (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ),
    TauCeti.IsBestApproxSeq N v q p ∧
    (∀ n : ℕ, N (TauCeti.longDisplacement 2 v q p n) ∈ I n) ∧
    (∀ n : ℕ, TauCeti.longDisplacement 2 v q p n ∈ coneRegion θ δ) ∧
    (∀ n : ℕ, InOppositeQuadrants (TauCeti.longDisplacement 2 v q p n)
      (TauCeti.longDisplacement 2 v q p (n + 1))) ∧
    (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
        (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n)))

/-- Definitional unfolding of `TheoremOneProperty`. -/
theorem theoremOneProperty_def (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ)
    (m : ℕ) (z : ℕ → ℕ) (v : Fin 2 → ℝ) :
    TheoremOneProperty N θ δ I m z v =
      (v ∉ TauCeti.ratVecSet 2 ∧
      ¬ TauCeti.IsBadlyApproximableVec N v ∧
      ∃ (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ),
        TauCeti.IsBestApproxSeq N v q p ∧
        (∀ n : ℕ, N (TauCeti.longDisplacement 2 v q p n) ∈ I n) ∧
        (∀ n : ℕ, TauCeti.longDisplacement 2 v q p n ∈ coneRegion θ δ) ∧
        (∀ n : ℕ, InOppositeQuadrants (TauCeti.longDisplacement 2 v q p n)
          (TauCeti.longDisplacement 2 v q p (n + 1))) ∧
        (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
        (∀ n : ℕ, 2 ≤ n →
          IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
            (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n)))) := rfl

/-- Characterization of `TheoremOneProperty`. -/
@[simp, grind =]
theorem theoremOneProperty_iff (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ)
    (m : ℕ) (z : ℕ → ℕ) (v : Fin 2 → ℝ) :
    TheoremOneProperty N θ δ I m z v ↔
      v ∉ TauCeti.ratVecSet 2 ∧
      ¬ TauCeti.IsBadlyApproximableVec N v ∧
      ∃ (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ),
        TauCeti.IsBestApproxSeq N v q p ∧
        (∀ n : ℕ, N (TauCeti.longDisplacement 2 v q p n) ∈ I n) ∧
        (∀ n : ℕ, TauCeti.longDisplacement 2 v q p n ∈ coneRegion θ δ) ∧
        (∀ n : ℕ, InOppositeQuadrants (TauCeti.longDisplacement 2 v q p n)
          (TauCeti.longDisplacement 2 v q p (n + 1))) ∧
        (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
        (∀ n : ℕ, 2 ≤ n →
          IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
            (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n))) := Iff.rfl

/-- Positive norm scaling `N ↦ r • N` (`0 < r`) preserves `TheoremOneProperty` with scaled
target sets `(fun t ↦ (r : ℝ) * t) '' I n`. -/
theorem theoremOneProperty_nnreal_smul_iff (N : Seminorm ℝ (Fin 2 → ℝ)) {r : ℝ≥0} (hr : 0 < r)
    (θ δ : ℝ) (I : ℕ → Set ℝ) (m : ℕ) (z : ℕ → ℕ) (v : Fin 2 → ℝ) :
    TheoremOneProperty (r • N) θ δ (fun n ↦ (fun t : ℝ ↦ (r : ℝ) * t) '' I n) m z v ↔
      TheoremOneProperty N θ δ I m z v := by
  simp only [theoremOneProperty_iff, TauCeti.isBadlyApproximableVec_nnreal_smul_iff N hr,
    TauCeti.isBestApproxSeq_nnreal_smul_iff N hr,
    nnreal_smul_longDisplacement_mem_image_iff N hr]

/-- Cylinder criterion characterizing best approximation sequences on `ℝ²` via strictly
increasing denominators, strictly decreasing approximation errors, and integer-free interior
cylinders. -/
theorem proposition_four {N : Seminorm ℝ (Fin 2 → ℝ)} {v : Fin 2 → ℝ}
    {q : ℕ → ℕ} {p : ℕ → Fin 2 → ℤ} (hq0 : q 0 = 1) (hq_lt : ∀ n : ℕ, q n < q (n + 1))
    (hdec : ∀ n : ℕ, 1 ≤ n →
      N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) <
        N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)))
    (hdisj : ∀ n : ℕ, 1 ≤ n →
      Disjoint (interior (TauCeti.bestApproxCylinder N v q p n)) (Set.range intVecToCyl)) :
    v ∉ TauCeti.ratVecSet 2 ∧ TauCeti.IsBestApproxSeq N v q p := by
  refine TauCeti.isBestApproxSeq_of_disjoint_interior_bestApproxCylinder hq0 hq_lt hdec ?_
  intro n hn
  simpa only [range_intVecToCyl] using hdisj n hn

/-- Positive-rescaling reduction of continuum realizability of `TheoremOneProperty`: if continuum
many vectors realize `TheoremOneProperty` for every norm admitting a best ellipsoid with first
weight `a' = 1`, the same holds for every definite seminorm `N` on `ℝ²`. -/
theorem proposition_two {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_closed : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z)
    (h_fst_one : ∀ (N' : Seminorm ℝ (Fin 2 → ℝ)) {c' D' : ℝ},
      IsBestEllipsoid N' 1 c' D' →
      ∀ (θ' : ℝ) {δ' : ℝ}, 0 < δ' → ∀ (I' : ℕ → Set ℝ),
        (∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I' n = Set.Icc a b) →
        (∀ n : ℕ, I' n ⊆ Set.Icc 0 (bestEllipsoidVal N')) →
        ∀ {m' : ℕ}, 0 < m' → ∀ (z' : ℕ → ℕ), IsCongrRecurrence m' z' →
        #({v : Fin 2 → ℝ | TheoremOneProperty N' θ' δ' I' m' z' v}) = 𝔠) :
    #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠 := by
  obtain ⟨r, c', D', hr_pos, hBest'⟩ := exists_scale_isBestEllipsoid_fst_eq_one hN
  let I' : ℕ → Set ℝ := fun n ↦ (fun t : ℝ ↦ (r : ℝ) * t) '' I n
  have hrR : (0 : ℝ) < r := hr_pos
  have hI'_closed : ∀ n : ℕ, ∃ a' b' : ℝ, a' < b' ∧ I' n = Set.Icc a' b' := fun n ↦ by
    obtain ⟨a, b, hab, hIn⟩ := hI_closed n
    refine ⟨(r : ℝ) * a, (r : ℝ) * b, mul_lt_mul_of_pos_left hab hrR, ?_⟩
    rw [show I' n = (fun t : ℝ ↦ (r : ℝ) * t) '' I n from rfl, hIn]
    ext y
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨mul_le_mul_of_nonneg_left ht1 hrR.le, mul_le_mul_of_nonneg_left ht2 hrR.le⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨y / (r : ℝ), ⟨(le_div_iff₀' hrR).mpr hy1, (div_le_iff₀' hrR).mpr hy2⟩,
        mul_div_cancel₀ y hrR.ne'⟩
  have hI'_sub : ∀ n : ℕ, I' n ⊆ Set.Icc 0 (bestEllipsoidVal (r • N)) := fun n ↦
    image_mul_subset_Icc_bestEllipsoidVal N r (hI_sub n)
  have heq_set : {v : Fin 2 → ℝ | TheoremOneProperty (r • N) θ δ I' m z v} =
      {v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v} := by
    ext v
    exact theoremOneProperty_nnreal_smul_iff N hr_pos θ δ I m z v
  rw [← heq_set]
  exact h_fst_one (r • N) hBest' θ hδ I' hI'_closed hI'_sub hm z hz_rec

end PredicateAndPropositions

/-! ### Section 2: Proof of Theorem 1 from Theorem 2, and Table `(4)` -/

section TheoremOneAndTable

private lemma seminorm_continuous_local {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have htri (a b : Fin d → ℝ) : N a - N b ≤ N (a - b) := by
    have h := map_add_le_add N (a - b) b; rw [sub_add_cancel] at h; linarith
  have habs : |N x - N y| ≤ N (x - y) :=
    abs_sub_le_iff.mpr ⟨htri x y, by rw [map_sub_rev N x y]; exact htri y x⟩
  refine habs.trans ?_
  have hx : x - y = ∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N (x - y) = N (∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N ((x - y) i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |(x - y) i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x - y‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (x - y) i) (apply_nonneg N _)
    _ = C * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma abs_sub_le_half_of_dyadic (x : ℕ → ℝ) (j : ℕ)
    (hstep : ∀ k : ℕ, j < k → |x k - x (k - 1)| ≤ (1 / (2 : ℝ) ^ (k - j + 1)) * |x j|) :
    ∀ k : ℕ, j ≤ k → |x k - x j| ≤ (1 / 2 : ℝ) * |x j| := by
  have hdiff (d : ℕ) : |x (j + d) - x j| ≤ (1 / 2 - (1 / 2 : ℝ) ^ (d + 1)) * |x j| := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc |x (j + (d + 1)) - x j|
          = |(x (j + (d + 1)) - x (j + d)) + (x (j + d) - x j)| := by ring_nf
        _ ≤ |x (j + (d + 1)) - x (j + d)| + |x (j + d) - x j| := abs_add_le _ _
        _ ≤ (1 / (2 : ℝ) ^ ((j + (d + 1)) - j + 1)) * |x j| +
              (1 / 2 - (1 / 2 : ℝ) ^ (d + 1)) * |x j| := by
            refine add_le_add ?_ ih
            simpa [show j + (d + 1) - 1 = j + d by omega] using hstep (j + (d + 1)) (by omega)
        _ = (1 / 2 - (1 / 2 : ℝ) ^ (d + 1 + 1)) * |x j| := by
            rw [show j + (d + 1) - j + 1 = d + 1 + 1 by omega]
            have hpow : (1 / (2 : ℝ) ^ (d + 1 + 1)) = (1 / 2 : ℝ) ^ (d + 1 + 1) := by simp
            rw [hpow, pow_succ (1 / 2 : ℝ) (d + 1)]
            ring
  intro k hk
  rw [← Nat.add_sub_cancel' hk]
  refine (hdiff (k - j)).trans ?_
  have h12 : 1 / 2 - (1 / 2 : ℝ) ^ (k - j + 1) ≤ 1 / 2 := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k - j + 1)]
  exact mul_le_mul_of_nonneg_right h12 (abs_nonneg _)

private lemma mul_pos_of_abs_sub_le_half {a b : ℝ} (h : |a - b| ≤ (1 / 2 : ℝ) * |b|) (hb : b ≠ 0) :
    0 < a * b := by
  have hmul : |a * b - b ^ 2| ≤ (1 / 2 : ℝ) * b ^ 2 := by
    calc |a * b - b ^ 2| = |(a - b) * b| := by ring_nf
      _ = |a - b| * |b| := abs_mul _ _
      _ ≤ ((1 / 2 : ℝ) * |b|) * |b| := mul_le_mul_of_nonneg_right h (abs_nonneg b)
      _ = (1 / 2 : ℝ) * |b| ^ 2 := by ring
      _ = (1 / 2 : ℝ) * b ^ 2 := by rw [sq_abs]
  have hlo := (abs_le.mp hmul).1
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  linarith

private lemma neg_mul_of_sign_chain {a b c d e : ℝ}
    (hab : 0 < a * b) (hcb : 0 < c * b) (hcd : c * d < 0) (hed : 0 < e * d) :
    a * e < 0 := by
  have hneg : ((a * b) * (c * b)) * ((c * d) * (e * d)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hab hcb) (mul_neg_of_neg_of_pos hcd hed)
  have heq : ((a * b) * (c * b)) * ((c * d) * (e * d)) = (a * e) * (b * c * d) ^ 2 := by ring
  rw [heq] at hneg
  by_contra hle
  have hnn : 0 ≤ (a * e) * (b * c * d) ^ 2 := mul_nonneg (not_lt.mp hle) (sq_nonneg _)
  linarith

private lemma mk_finTwo_real_eq_continuum : #(Fin 2 → ℝ) = 𝔠 := by
  have h2 : (𝔠 : Cardinal) ^ (2 : Cardinal) = 𝔠 := by
    rw [show (2 : Cardinal) = 1 + 1 by norm_num, Cardinal.power_add, Cardinal.power_one,
      Cardinal.continuum_mul_self]
  simpa [Cardinal.mk_real] using h2

private lemma exists_limit_of_strong_tree_seq {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (hcauchy : ∀ n : ℕ, 1 ≤ n →
      N (approxVec q p n - approxVec q p (n - 1)) < (2 : ℝ) ^ (-(n : ℤ))) :
    ∃ v : Fin 2 → ℝ, Tendsto (approxVec q p) atTop (𝓝 v) := by
  obtain ⟨c₀, _, hc₀, _, hle⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)) hN
  have hgeom : ∀ n : ℕ,
      dist (approxVec q p n) (approxVec q p (n + 1)) ≤ c₀⁻¹ * ((1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [dist_comm, dist_eq_norm]
    have hsub := hcauchy (n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at hsub
    have hnorm : c₀ * ‖approxVec q p (n + 1) - approxVec q p n‖ ≤
        N (approxVec q p (n + 1) - approxVec q p n) := (hle _).1
    have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [_root_.zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [h1, pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    calc ‖approxVec q p (n + 1) - approxVec q p n‖
        ≤ c₀⁻¹ * N (approxVec q p (n + 1) - approxVec q p n) :=
          by rw [inv_mul_eq_div, le_div_iff₀' hc₀]; exact hnorm
      _ ≤ c₀⁻¹ * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left hsub.le (by positivity)
      _ ≤ c₀⁻¹ * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) c₀⁻¹ (by norm_num) hgeom)

private lemma isBestApproxSeq_of_strong_tree_seq {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {q : ℕ → ℕ} {p : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℝ}
    (hv : Tendsto (approxVec q p) atTop (𝓝 v))
    (hc_disj : ∀ n j : ℕ, 1 ≤ j → j ≤ n →
      Disjoint (interior (stepCylinder N q p n j)) (Set.range intVecToCyl))
    (hq0 : q 0 = 1) (hq_lt : ∀ n : ℕ, q n < q (n + 1))
    (hrad_dec : ∀ n j : ℕ, 2 ≤ j → j ≤ n →
      2 * stepRadius N q p n j < stepRadius N q p n (j - 1))
    (hdisp_ne : ∀ n j : ℕ, 1 ≤ j → j ≤ n →
      stepDisp q p n j 0 ≠ 0 ∧ stepDisp q p n j 1 ≠ 0)
    (hmargin : ∀ k j : ℕ, 1 ≤ j → j < k → ∀ i : Fin 2,
      |stepDisp q p k j i - stepDisp q p (k - 1) j i| ≤
        (1 / (2 : ℝ) ^ (k - j + 1)) * |stepDisp q p j j i|) :
    v ∉ TauCeti.ratVecSet 2 ∧ TauCeti.IsBestApproxSeq N v q p ∧
      (∀ j : ℕ, ∀ i : Fin 2,
        0 < ((q j : ℝ) • v - fun k ↦ (p j k : ℝ)) i * stepDisp q p (j + 1) (j + 1) i) := by
  let errVec : ℕ → Fin 2 → ℝ := fun j ↦ (q j : ℝ) • v - fun i ↦ (p j i : ℝ)
  have herr_tend (j : ℕ) :
      Tendsto (fun k : ℕ ↦ stepDisp q p k (j + 1)) atTop (𝓝 (errVec j)) := by
    have hfun : (fun k : ℕ ↦ stepDisp q p k (j + 1)) =
        fun k : ℕ ↦ (q j : ℝ) • approxVec q p k - fun i ↦ (p j i : ℝ) := by
      ext k i; simp [stepDisp_apply]
    rw [hfun]
    exact (tendsto_const_nhds.smul hv).sub tendsto_const_nhds
  have hrad_tend (j : ℕ) :
      Tendsto (fun k : ℕ ↦ stepRadius N q p k (j + 1)) atTop (𝓝 (N (errVec j))) := by
    have hfun : (fun k : ℕ ↦ stepRadius N q p k (j + 1)) =
        fun k : ℕ ↦ N (stepDisp q p k (j + 1)) := by
      ext k; rw [stepRadius_def]
    rw [hfun]
    exact (seminorm_continuous_local N).continuousAt.tendsto.comp (herr_tend j)
  have hmargin_lim (j : ℕ) (i : Fin 2) :
      |errVec j i - stepDisp q p (j + 1) (j + 1) i| ≤
        (1 / 2 : ℝ) * |stepDisp q p (j + 1) (j + 1) i| := by
    have ht := ((continuous_apply i).continuousAt.tendsto.comp (herr_tend j)).sub
      (tendsto_const_nhds (x := stepDisp q p (j + 1) (j + 1) i))
    have hmargin_all := abs_sub_le_half_of_dyadic (fun k ↦ stepDisp q p k (j + 1) i) (j + 1)
      fun k hk ↦ hmargin k (j + 1) (Nat.le_add_left 1 j) hk i
    exact le_of_tendsto ht.abs ((eventually_ge_atTop (j + 1)).mono fun k hk ↦ hmargin_all k hk)
  have hsign (j : ℕ) (i : Fin 2) : 0 < errVec j i * stepDisp q p (j + 1) (j + 1) i := by
    have hne : stepDisp q p (j + 1) (j + 1) i ≠ 0 := by
      fin_cases i
      · exact (hdisp_ne (j + 1) (j + 1) (Nat.le_add_left 1 j) le_rfl).1
      · exact (hdisp_ne (j + 1) (j + 1) (Nat.le_add_left 1 j) le_rfl).2
    exact mul_pos_of_abs_sub_le_half (hmargin_lim j i) hne
  have herr_pos (j : ℕ) : 0 < N (errVec j) := hN.pos_of_ne_zero fun h0 ↦ by
    have h := hsign j 0; rw [h0] at h; simp at h
  have hdec : ∀ n : ℕ, 1 ≤ n →
      N ((q n : ℝ) • v - fun i ↦ (p n i : ℝ)) <
        N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)) := fun n hn ↦ by
    have h2le : ∀ᶠ k : ℕ in atTop,
        2 * stepRadius N q p k (n + 1) ≤ stepRadius N q p k n :=
      (eventually_ge_atTop (n + 1)).mono fun k hk ↦
        (hrad_dec k (n + 1) (by omega : 2 ≤ n + 1) hk).le
    have hlim_le : 2 * N (errVec n) ≤ N (errVec (n - 1)) := by
      have ht1 := (tendsto_const_nhds (x := (2 : ℝ))).mul (hrad_tend n)
      have ht2 : Tendsto (fun k : ℕ ↦ stepRadius N q p k n) atTop (𝓝 (N (errVec (n - 1)))) := by
        simpa only [Nat.sub_add_cancel hn] using hrad_tend (n - 1)
      exact le_of_tendsto_of_tendsto ht1 ht2 h2le
    change N (errVec n) < N (errVec (n - 1))
    linarith [herr_pos n]
  have hdisj : ∀ n : ℕ, 1 ≤ n →
      Disjoint (interior (TauCeti.bestApproxCylinder N v q p n)) (Set.range intVecToCyl) := by
    intro n hn
    rw [Set.disjoint_left]
    rintro x hx ⟨w, rfl⟩
    rw [TauCeti.bestApproxCylinder_def, TauCeti.interior_approxCylinder_eq hN] at hx
    rcases hx with ⟨hw0_pos, hw0_lt, hnorm_lt⟩
    have hleft_tend : Tendsto (fun k : ℕ ↦
        N ((intVecToCyl w).1 • approxVec q p k - (intVecToCyl w).2))
        atTop (𝓝 (N ((intVecToCyl w).1 • v - (intVecToCyl w).2))) :=
      (seminorm_continuous_local N).continuousAt.tendsto.comp
        ((tendsto_const_nhds.smul hv).sub tendsto_const_nhds)
    have hright_tend : Tendsto (fun k : ℕ ↦ stepRadius N q p k n) atTop
        (𝓝 (N ((q (n - 1) : ℝ) • v - fun i ↦ (p (n - 1) i : ℝ)))) := by
      have heq := hrad_tend (n - 1)
      simpa only [Nat.sub_add_cancel hn] using heq
    have hev_lt : ∀ᶠ k : ℕ in atTop,
        N ((intVecToCyl w).1 • approxVec q p k - (intVecToCyl w).2) <
          stepRadius N q p k n :=
      ((hright_tend.sub hleft_tend).eventually (lt_mem_nhds (sub_pos.mpr hnorm_lt))).mono
        fun k hk ↦ by linarith
    obtain ⟨k, hk_ge, hk_lt⟩ := ((eventually_ge_atTop n).and hev_lt).exists
    have hmem_int : intVecToCyl w ∈ interior (stepCylinder N q p k n) := by
      rw [stepCylinder_def, TauCeti.bestApproxCylinder_def, TauCeti.interior_approxCylinder_eq hN]
      refine ⟨hw0_pos, hw0_lt, ?_⟩
      simpa [stepRadius_def, stepDisp_def] using hk_lt
    exact (hc_disj k n hn hk_ge).notMem_of_mem_left hmem_int ⟨w, rfl⟩
  obtain ⟨hv_irr, hbest_seq⟩ := proposition_four hq0 hq_lt hdec hdisj
  exact ⟨hv_irr, hbest_seq, hsign⟩

private lemma theoremOneProperty_of_strong_tree_seq {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {θ δ : ℝ} {I : ℕ → Set ℝ} (hI_closed : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b)
    {m : ℕ} {z : ℕ → ℕ} {q : ℕ → ℕ} {p : ℕ → Fin 2 → ℤ} {v : Fin 2 → ℝ}
    (hv : Tendsto (approxVec q p) atTop (𝓝 v))
    (hT2 : IsTheoremTwoSeq N θ δ (fun n ↦ Set.Ioo (hI_closed n).choose
      (hI_closed n).choose_spec.choose) m z q p)
    (hdisp_ne : ∀ n j : ℕ, 1 ≤ j → j ≤ n →
      stepDisp q p n j 0 ≠ 0 ∧ stepDisp q p n j 1 ≠ 0)
    (hmargin : ∀ k j : ℕ, 1 ≤ j → j < k → ∀ i : Fin 2,
      |stepDisp q p k j i - stepDisp q p (k - 1) j i| ≤
        (1 / (2 : ℝ) ^ (k - j + 1)) * |stepDisp q p j j i|) :
    TauCeti.IsBestApproxSeq N v q p ∧ TheoremOneProperty N θ δ I m z v := by
  rw [isTheoremTwoSeq_iff] at hT2
  rcases hT2 with ⟨⟨_, _, hc_disj⟩, ⟨hq0, hq_growth⟩, hrad_dec, hlen, _,
    ⟨hdisp_cone, hdisp_opp⟩, hcongr, hbasis⟩
  have hq_lt : ∀ n : ℕ, q n < q (n + 1) := fun n ↦ by
    have hg := hq_growth (n + 1) (Nat.le_add_left 1 n)
    simp only [Nat.add_sub_cancel] at hg
    nlinarith
  have hq_pos : ∀ n : ℕ, 0 < q n := fun n ↦ by
    induction n with
    | zero => rw [hq0]; exact Nat.one_pos
    | succ k ih => exact ih.trans (hq_lt k)
  obtain ⟨hv_irr, hbest_seq, hsign⟩ :=
    isBestApproxSeq_of_strong_tree_seq hN hv hc_disj hq0 hq_lt hrad_dec hdisp_ne hmargin
  let errVec : ℕ → Fin 2 → ℝ := fun j ↦ (q j : ℝ) • v - fun i ↦ (p j i : ℝ)
  have herr_tend (j : ℕ) :
      Tendsto (fun k : ℕ ↦ stepDisp q p k (j + 1)) atTop (𝓝 (errVec j)) := by
    have hfun : (fun k : ℕ ↦ stepDisp q p k (j + 1)) =
        fun k : ℕ ↦ (q j : ℝ) • approxVec q p k - fun i ↦ (p j i : ℝ) := by
      ext k i; simp [stepDisp_apply]
    rw [hfun]
    exact (tendsto_const_nhds.smul hv).sub tendsto_const_nhds
  have hrad_tend (j : ℕ) :
      Tendsto (fun k : ℕ ↦ stepRadius N q p k (j + 1)) atTop (𝓝 (N (errVec j))) := by
    have hfun : (fun k : ℕ ↦ stepRadius N q p k (j + 1)) =
        fun k : ℕ ↦ N (stepDisp q p k (j + 1)) := by
      ext k; rw [stepRadius_def]
    rw [hfun]
    exact (seminorm_continuous_local N).continuousAt.tendsto.comp (herr_tend j)
  have hnonba : ¬ TauCeti.IsBadlyApproximableVec N v := by
    refine TauCeti.not_isBadlyApproximableVec_of_unbounded_den_ratio hbest_seq ?_
    rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hleM : (q (k + 1) : ℝ) / (q k : ℝ) ≤ M := hM ⟨k, rfl⟩
    have hg := hq_growth (k + 1) (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hg
    have hgR : ((k : ℝ) + 1) * (q k : ℝ) < (q (k + 1) : ℝ) := by exact_mod_cast hg
    have hgt : (k : ℝ) + 1 < (q (k + 1) : ℝ) / (q k : ℝ) :=
      (lt_div_iff₀ (Nat.cast_pos.mpr (hq_pos k))).mpr hgR
    linarith
  have hlen_mem : ∀ n : ℕ, N (TauCeti.longDisplacement 2 v q p n) ∈ I n := fun n ↦ by
    have heval : N (TauCeti.longDisplacement 2 v q p n) =
        Real.sqrt (q (n + 1) : ℝ) * N (errVec n) := by
      rw [TauCeti.seminorm_longDisplacement, Real.sqrt_eq_rpow,
        show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]
    have htend_len :
        Tendsto (fun k : ℕ ↦ Real.sqrt (q (n + 1) : ℝ) * stepRadius N q p k (n + 1))
          atTop (𝓝 (N (TauCeti.longDisplacement 2 v q p n))) :=
      heval ▸ tendsto_const_nhds.mul (hrad_tend n)
    have hI_eq := (hI_closed n).choose_spec.choose_spec.2
    have hev_mem : ∀ᶠ k : ℕ in atTop,
        Real.sqrt (q (n + 1) : ℝ) * stepRadius N q p k (n + 1) ∈ I n :=
      (eventually_ge_atTop (n + 1)).mono fun k hk ↦ by
        have hm := hlen k (n + 1) (Nat.le_add_left 1 n) hk
        simp only [Nat.add_sub_cancel] at hm
        rw [hI_eq]
        exact Set.Ioo_subset_Icc_self (interior_subset hm)
    exact (hI_eq ▸ isClosed_Icc : IsClosed (I n)).mem_of_tendsto htend_len hev_mem
  have hcone_mem : ∀ n : ℕ, TauCeti.longDisplacement 2 v q p n ∈ coneRegion θ δ := fun n ↦ by
    have herr_cone : errVec n ∈ coneRegion θ δ :=
      (isClosed_coneRegion θ δ).mem_of_tendsto (herr_tend n)
        ((eventually_ge_atTop (n + 1)).mono fun k hk ↦
          interior_subset (hdisp_cone k (n + 1) (Nat.le_add_left 1 n) hk))
    rw [TauCeti.longDisplacement_def]
    exact smul_mem_coneRegion _ herr_cone
  have hopp_mem : ∀ n : ℕ, InOppositeQuadrants (TauCeti.longDisplacement 2 v q p n)
      (TauCeti.longDisplacement 2 v q p (n + 1)) := fun n ↦ by
    have hr1 : 0 < (q (n + 1) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hq_pos (n + 1))) _
    have hr2 : 0 < (q (n + 2) : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hq_pos (n + 2))) _
    have hmargin_all (i : Fin 2) := abs_sub_le_half_of_dyadic
      (fun k ↦ stepDisp q p k (n + 1) i) (n + 1)
      (fun k hk ↦ hmargin k (n + 1) (Nat.le_add_left 1 n) hk i) (n + 2) (by omega)
    rw [TauCeti.longDisplacement_def, TauCeti.longDisplacement_def]
    refine InOppositeQuadrants.smul_of_pos_right hr2 (InOppositeQuadrants.smul_of_pos_left hr1 ?_)
    rw [inOppositeQuadrants_iff]
    have hopp_step := hdisp_opp (n + 2) (n + 1) (Nat.le_add_left 1 n) le_rfl
    rw [inOppositeQuadrants_iff] at hopp_step
    refine ⟨?_, ?_⟩
    · exact neg_mul_of_sign_chain (hsign n 0)
        (mul_pos_of_abs_sub_le_half (hmargin_all 0)
          (hdisp_ne (n + 1) (n + 1) (Nat.le_add_left 1 n) le_rfl).1)
        hopp_step.1 (hsign (n + 1) 0)
    · exact neg_mul_of_sign_chain (hsign n 1)
        (mul_pos_of_abs_sub_le_half (hmargin_all 1)
          (hdisp_ne (n + 1) (n + 1) (Nat.le_add_left 1 n) le_rfl).2)
        hopp_step.2 (hsign (n + 1) 1)
  exact ⟨hbest_seq, hv_irr, hnonba, q, p, hbest_seq, hlen_mem, hcone_mem, hopp_mem,
    hcongr, hbasis⟩

/-- Normalized continuum realizability of `TheoremOneProperty` when `N` admits a best ellipsoid
with first weight `a = 1`, for every cone `coneRegion θ δ` (`0 < δ`), closed non-degenerate
intervals `I n ⊆ [0, M_N]`, and recurrence-admissible residue sequence `z` mod `m`. -/
theorem theorem_one_of_fst_eq_one {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hBest : IsBestEllipsoid N 1 c D) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_closed : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z) :
    #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠 := by
  classical
  have hN : N.IsDefinite := hBest.isDefinite
  let I' : ℕ → Set ℝ := fun n ↦
    Set.Ioo (hI_closed n).choose (hI_closed n).choose_spec.choose
  have hI'_open : ∀ n : ℕ, ∃ a' b' : ℝ, a' < b' ∧ I' n = Set.Ioo a' b' := fun n ↦
    ⟨(hI_closed n).choose, (hI_closed n).choose_spec.choose,
      (hI_closed n).choose_spec.choose_spec.1, rfl⟩
  have hI'_sub : ∀ n : ℕ, I' n ⊆ Set.Icc 0 (bestEllipsoidVal N) := fun n x hx ↦
    hI_sub n ((hI_closed n).choose_spec.choose_spec.2 ▸ Set.Ioo_subset_Icc_self hx)
  obtain ⟨q, p, hq_inj, hprops⟩ :=
    exists_tree_theorem_two_strong hBest θ hδ I' hI'_open hI'_sub hm z hz_rec
  have hex_lim (bPath : ℕ → Bool) :
      ∃ v : Fin 2 → ℝ, Tendsto (approxVec (q bPath) (p bPath)) atTop (𝓝 v) :=
    exists_limit_of_strong_tree_seq hN (q bPath) (p bPath)
      ((isTheoremTwoSeq_iff _ _ _ _ _ _ _ _).mp (hprops bPath).1).2.2.2.2.1
  choose vFun hvFun using hex_lim
  have hmem_best (bPath : ℕ → Bool) :
      TauCeti.IsBestApproxSeq N (vFun bPath) (q bPath) (p bPath) ∧
        TheoremOneProperty N θ δ I m z (vFun bPath) :=
    theoremOneProperty_of_strong_tree_seq hN hI_closed (hvFun bPath) (hprops bPath).1
      (hprops bPath).2.1 (hprops bPath).2.2
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq mk_finTwo_real_eq_continuum) ?_
  let f : (ℕ → Bool) → {v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v} :=
    fun bPath ↦ ⟨vFun bPath, (hmem_best bPath).2⟩
  have hf_inj : Function.Injective f := fun b₁ b₂ h ↦ by
    have hv_eq : vFun b₁ = vFun b₂ := congrArg Subtype.val h
    have hseq₁ := (hmem_best b₁).1
    have hseq₂ := (hmem_best b₂).1
    have hden : q b₁ = q b₂ := by
      ext n
      rw [hv_eq] at hseq₁
      exact hseq₁.den_eq hseq₂ n
    exact hq_inj hden
  have hbool : #(ℕ → Bool) = 𝔠 := by simp
  exact hbool ▸ Cardinal.mk_le_of_injective hf_inj

/-- Full continuum realizability of `TheoremOneProperty` for every definite seminorm `N` on
`Fin 2 → ℝ`: there exists `bestEllipsoidVal N > 0` (matching `(4 a c / (4 D ^ 2 - 1)) ^ (1 / 4)`
for any best ellipsoid `(a, c, D)`) such that for every cone `coneRegion θ δ` (`0 < δ`), closed
non-degenerate intervals `I n ⊆ [0, bestEllipsoidVal N]`, and recurrence-admissible sequence `z`
mod `m` (`0 < m`), there exist continuum many `v : Fin 2 → ℝ` satisfying
`TheoremOneProperty N θ δ I m z v`. -/
theorem theorem_one {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) (I : ℕ → Set ℝ)
    (hI_closed : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b)
    (hI_sub : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N))
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z) :
    #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠 ∧
      0 < bestEllipsoidVal N ∧
      (∀ a c D : ℝ, IsBestEllipsoid N a c D →
        bestEllipsoidVal N = (4 * a * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ)) := by
  refine ⟨proposition_two hN θ hδ I hI_closed hI_sub hm z hz_rec
      (fun _ _ _ hBest θ' _ hδ' I' hIc' hIs' _ hm' z' hz' ↦
        theorem_one_of_fst_eq_one hBest θ' hδ' I' hIc' hIs' hm' z' hz'),
    bestEllipsoidVal_pos hN, fun a c D h ↦ ?_⟩
  rw [h.bestEllipsoidVal_eq, ellipsoidBoundConstant_def]

/-- Explicit best ellipsoid parameters, exact `bestEllipsoidVal`, and continuum realizability of
`TheoremOneProperty` for Euclidean (`l²`), maximum (`l∞`), `l^p` (`2 < p`), and `l^p` (`1 ≤ p < 2`)
norms on `ℝ²`. -/
theorem theorem_one_table (θ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 0 < m) (z : ℕ → ℕ) (hz_rec : IsCongrRecurrence m z) :
    (let N := lpSeminorm 2 2 (by norm_num)
     IsBestEllipsoid N 1 1 1 ∧
     bestEllipsoidVal N = Real.sqrt (2 / Real.sqrt 3) ∧
     ∀ I : ℕ → Set ℝ, (∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b) →
       (∀ n : ℕ, I n ⊆ Set.Icc 0 (Real.sqrt (2 / Real.sqrt 3))) →
       #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠) ∧
    (let N := normSeminorm ℝ (Fin 2 → ℝ)
     IsBestEllipsoid N (1 / 2) (1 / 2) (Real.sqrt 2) ∧
     bestEllipsoidVal N = (7 : ℝ) ^ (-(1 / 4 : ℝ)) ∧
     ∀ I : ℕ → Set ℝ, (∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b) →
       (∀ n : ℕ, I n ⊆ Set.Icc 0 ((7 : ℝ) ^ (-(1 / 4 : ℝ)))) →
       #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠) ∧
    (∀ p : ℝ, ∀ hp : 2 < p,
     let N := lpSeminorm 2 p (one_le_two.trans hp.le)
     IsBestEllipsoid N (2 ^ (2 / p - 1)) (2 ^ (2 / p - 1)) (2 ^ (1 / 2 - 1 / p)) ∧
     bestEllipsoidVal N = 8 ^ (1 / (2 * p)) * (8 - 4 ^ (1 / p)) ^ (-(1 / 4 : ℝ)) ∧
     ∀ I : ℕ → Set ℝ, (∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b) →
       (∀ n : ℕ, I n ⊆ Set.Icc 0 (8 ^ (1 / (2 * p)) * (8 - 4 ^ (1 / p)) ^ (-(1 / 4 : ℝ)))) →
       #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠) ∧
    (∀ p : ℝ, ∀ hp1 : 1 ≤ p, p < 2 →
     let N := lpSeminorm 2 p hp1
     IsBestEllipsoid N 1 1 (2 ^ (1 / p - 1 / 2)) ∧
     bestEllipsoidVal N = Real.sqrt 2 * (2 ^ (1 + 2 / p) - 1) ^ (-(1 / 4 : ℝ)) ∧
     ∀ I : ℕ → Set ℝ, (∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b) →
       (∀ n : ℕ, I n ⊆ Set.Icc 0 (Real.sqrt 2 * (2 ^ (1 + 2 / p) - 1) ^ (-(1 / 4 : ℝ)))) →
       #({v : Fin 2 → ℝ | TheoremOneProperty N θ δ I m z v}) = 𝔠) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨isBestEllipsoid_lpSeminorm_two, bestEllipsoidVal_lpSeminorm_two, fun I hIc hIs ↦ ?_⟩
    exact (theorem_one (isDefinite_lpSeminorm 2 2 (by norm_num)) θ hδ I hIc
      (fun n ↦ by rw [bestEllipsoidVal_lpSeminorm_two]; exact hIs n) hm z hz_rec).1
  · refine ⟨isBestEllipsoid_normSeminorm, bestEllipsoidVal_normSeminorm, fun I hIc hIs ↦ ?_⟩
    exact (theorem_one (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)) θ hδ I hIc
      (fun n ↦ by rw [bestEllipsoidVal_normSeminorm]; exact hIs n) hm z hz_rec).1
  · intro p hp
    refine ⟨isBestEllipsoid_lpSeminorm_gt_two hp, bestEllipsoidVal_lpSeminorm_gt_two hp,
      fun I hIc hIs ↦ ?_⟩
    exact (theorem_one (isDefinite_lpSeminorm 2 p (one_le_two.trans hp.le)) θ hδ I hIc
      (fun n ↦ by rw [bestEllipsoidVal_lpSeminorm_gt_two hp]; exact hIs n) hm z hz_rec).1
  · intro p hp1 hp2
    refine ⟨isBestEllipsoid_lpSeminorm_lt_two hp1 hp2, bestEllipsoidVal_lpSeminorm_lt_two hp1 hp2,
      fun I hIc hIs ↦ ?_⟩
    exact (theorem_one (isDefinite_lpSeminorm 2 p hp1) θ hδ I hIc
      (fun n ↦ by rw [bestEllipsoidVal_lpSeminorm_lt_two hp1 hp2]; exact hIs n) hm z hz_rec).1

end TheoremOneAndTable

/-! ### Section 3: Remarks 1 & 3, and Corollaries 1–3 -/

section RemarksAndCorollaries

private lemma isCongrRecurrence_one (z : ℕ → ℕ) : IsCongrRecurrence 1 z := fun _ _ ↦ by
  refine ⟨0, 0, 1, Or.inl rfl, ?_⟩
  simp [Int.ModEq]

/-- Interval inclusion into the limiting and ordinary Dirichlet spectra: for every definite
seminorm `N` on `ℝ²`, `[0, bestEllipsoidVal N] ⊆ limDirichletSpectrum 2 N ⊆ dirichletSpectrum 2 N`,
with `bestEllipsoidVal N = (4 a c / (4 D ^ 2 - 1)) ^ (1 / 4)` for any best ellipsoid `(a, c, D)`.
-/
theorem corollary_one {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    0 < bestEllipsoidVal N ∧
      Set.Icc 0 (bestEllipsoidVal N) ⊆ TauCeti.limDirichletSpectrum 2 N ∧
      TauCeti.limDirichletSpectrum 2 N ⊆ TauCeti.dirichletSpectrum 2 N ∧
      (∀ a c D : ℝ, IsBestEllipsoid N a c D →
        bestEllipsoidVal N = (4 * a * c / (4 * D ^ 2 - 1)) ^ (1 / 4 : ℝ)) := by
  have hM_pos : 0 < bestEllipsoidVal N := bestEllipsoidVal_pos hN
  refine ⟨hM_pos, fun L hL ↦ ?_, TauCeti.limDirichletSpectrum_subset_dirichletSpectrum 2 N,
    fun a c D h ↦ by rw [h.bestEllipsoidVal_eq, ellipsoidBoundConstant_def]⟩
  let M : ℝ := bestEllipsoidVal N
  let aSeq : ℕ → ℝ := fun n ↦ max 0 (L - M / ((n : ℝ) + 2))
  let bSeq : ℕ → ℝ := fun n ↦ min M (L + M / ((n : ℝ) + 2))
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (aSeq n) (bSeq n)
  have hIc : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b := fun n ↦ by
    have heps : 0 < M / ((n : ℝ) + 2) := div_pos hM_pos (by positivity)
    have hlt_b : aSeq n < bSeq n := by
      refine max_lt (lt_min hM_pos (by linarith [hL.1])) (lt_min ?_ ?_)
      · linarith [hL.2]
      · linarith
    exact ⟨aSeq n, bSeq n, hlt_b, rfl⟩
  have hIs : ∀ n : ℕ, I n ⊆ Set.Icc 0 M := fun n x hx ↦
    ⟨(le_max_left 0 _).trans hx.1, hx.2.trans (min_le_left M _)⟩
  have hcard := (theorem_one hN 0 one_pos I hIc hIs one_pos (fun _ ↦ 0)
    (isCongrRecurrence_one (fun _ ↦ 0))).1
  have hne : ({v : Fin 2 → ℝ | TheoremOneProperty N 0 1 I 1 (fun _ ↦ 0) v}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : #(∅ : Set (Fin 2 → ℝ)) = 0 := by simp
    rw [hempty, hzero] at hcard
    exact Cardinal.continuum_ne_zero hcard.symm
  obtain ⟨v, _, _, q, p, hseq, hmem, _⟩ := hne
  have h0 : Tendsto (fun n : ℕ ↦ M / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_lo : Tendsto (fun n : ℕ ↦ L - M / ((n : ℝ) + 2)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.sub h0
  have htend_hi : Tendsto (fun n : ℕ ↦ L + M / ((n : ℝ) + 2)) atTop (𝓝 L) := by
    simpa using tendsto_const_nhds.add h0
  have htend_val : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement 2 v q p n)) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lo htend_hi
      (fun n ↦ (le_max_right 0 _).trans (hmem n).1)
      (fun n ↦ (hmem n).2.trans (min_le_right M _))
  exact ⟨v, q, p, hseq, htend_val⟩

/-- For every definite seminorm `N` on `ℝ²`, `bestEllipsoidVal N ≤ TauCeti.uniformDirichletConst N`.
-/
theorem bestEllipsoidVal_le_uniformDirichletConst {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : N.IsDefinite) : bestEllipsoidVal N ≤ TauCeti.uniformDirichletConst N := by
  obtain ⟨hpos, hsub_lim, hsub_dir, _⟩ := corollary_one hN
  exact (TauCeti.dirichletSpectrum_subset_Icc 2 N
    (hsub_dir (hsub_lim ⟨hpos.le, le_rfl⟩))).2

/-- Exact Dirichlet and limiting Dirichlet spectra for general diagonal quadratic norms: for every
`0 < a` and `0 < c`,
`dirichletSpectrum 2 N = limDirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N)` and
`asympDirichletConst N = bestEllipsoidVal N`. -/
theorem corollary_one_diagQuad {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    let N := TauCeti.diagQuadSeminorm a c ha.le hc.le
    TauCeti.dirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N) ∧
      TauCeti.limDirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N) ∧
      TauCeti.asympDirichletConst N = bestEllipsoidVal N := by
  intro N
  have hN : N.IsDefinite := TauCeti.isDefinite_diagQuadSeminorm ha hc
  obtain ⟨_, hsub_lim, hlim_dir, _⟩ := corollary_one hN
  have hdir_sub : TauCeti.dirichletSpectrum 2 N ⊆ Set.Icc 0 (bestEllipsoidVal N) := by
    rw [bestEllipsoidVal_diagQuadSeminorm ha hc]
    exact TauCeti.dirichletSpectrum_diagQuadSeminorm_subset ha hc
  have hlim_eq : TauCeti.limDirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N) :=
    le_antisymm (hlim_dir.trans hdir_sub) hsub_lim
  have hdir_eq : TauCeti.dirichletSpectrum 2 N = Set.Icc 0 (bestEllipsoidVal N) :=
    le_antisymm hdir_sub (hsub_lim.trans hlim_dir)
  refine ⟨hdir_eq, hlim_eq,
    le_antisymm (diagQuadSeminorm_asympDirichletConst_le_bestEllipsoidVal ha hc) ?_⟩
  have hM_mem : bestEllipsoidVal N ∈ TauCeti.dirichletSpectrum 2 N := by
    rw [hdir_eq]; exact ⟨(bestEllipsoidVal_pos hN).le, le_rfl⟩
  exact (TauCeti.dirichletSpectrum_subset_Icc_asympDirichletConst 2 N hM_mem).2

/-- Exact uniform Dirichlet spectrum equality for Euclidean-scaled diagonal norms (`a = c > 0`):
when `0 < a`, `bestEllipsoidVal N = uniformDirichletConst N` and
`dirichletSpectrum 2 N = limDirichletSpectrum 2 N = Set.Icc 0 (uniformDirichletConst N)`. -/
theorem corollary_one_diagQuad_self {a : ℝ} (ha : 0 < a) :
    let N := TauCeti.diagQuadSeminorm a a ha.le ha.le
    bestEllipsoidVal N = TauCeti.uniformDirichletConst N ∧
      TauCeti.dirichletSpectrum 2 N = Set.Icc 0 (TauCeti.uniformDirichletConst N) ∧
      TauCeti.limDirichletSpectrum 2 N = Set.Icc 0 (TauCeti.uniformDirichletConst N) := by
  intro N
  have hN : N.IsDefinite := TauCeti.isDefinite_diagQuadSeminorm ha ha
  have hM_eq : bestEllipsoidVal N = TauCeti.uniformDirichletConst N :=
    le_antisymm (bestEllipsoidVal_le_uniformDirichletConst hN)
      (diagQuadSeminorm_self_uniformDirichletConst_le_bestEllipsoidVal ha)
  obtain ⟨hdir, hlim, _⟩ := corollary_one_diagQuad ha ha
  rw [hM_eq] at hdir hlim
  exact ⟨hM_eq, hdir, hlim⟩

/-- Continuum cardinality and uncountability of Dirichlet converging vectors: for every definite
seminorm `N` on `ℝ²`, `#({v : Fin 2 → ℝ | TauCeti.IsDirichletConverging N v}) = 𝔠` and the set is
uncountable. -/
theorem corollary_two {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    #({v : Fin 2 → ℝ | TauCeti.IsDirichletConverging N v}) = 𝔠 ∧
      ¬ ({v : Fin 2 → ℝ | TauCeti.IsDirichletConverging N v}).Countable := by
  have hM_pos : 0 < bestEllipsoidVal N := bestEllipsoidVal_pos hN
  let M : ℝ := bestEllipsoidVal N
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc 0 (M / ((n : ℝ) + 2))
  have hIc : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b :=
    fun n ↦ ⟨0, M / ((n : ℝ) + 2), div_pos hM_pos (by positivity), rfl⟩
  have hIs : ∀ n : ℕ, I n ⊆ Set.Icc 0 M := fun n x hx ↦
    ⟨hx.1, hx.2.trans (div_le_self hM_pos.le (by linarith))⟩
  have hsub : {v : Fin 2 → ℝ | TheoremOneProperty N 0 1 I 1 (fun _ ↦ 0) v} ⊆
      {v : Fin 2 → ℝ | TauCeti.IsDirichletConverging N v} := by
    rintro v ⟨_, _, q, p, hseq, hmem, _⟩
    have h0 : Tendsto (fun n : ℕ ↦ M / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement 2 v q p n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n ↦ (hmem n).1) (fun n ↦ (hmem n).2)
    exact ⟨q, p, 0, hseq, htend⟩
  have hcard_T1 := (theorem_one hN 0 one_pos I hIc hIs one_pos (fun _ ↦ 0)
    (isCongrRecurrence_one (fun _ ↦ 0))).1
  have hcard_eq : #({v : Fin 2 → ℝ | TauCeti.IsDirichletConverging N v}) = 𝔠 :=
    le_antisymm ((Cardinal.mk_set_le _).trans_eq mk_finTwo_real_eq_continuum)
      (hcard_T1.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))
  refine ⟨hcard_eq, fun hcnt ↦ ?_⟩
  have hle := hcnt.le_aleph0
  rw [hcard_eq] at hle
  exact (Cardinal.aleph0_lt_continuum.not_ge) hle

private lemma cardinal_latticeSpace_le_continuum :
    #(SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3) ≤ 𝔠 := by
  have hsurj : #(SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3) ≤ #(SL(3, ℝ)) :=
    Cardinal.mk_le_of_surjective QuotientGroup.mk_surjective
  have hinj : #(SL(3, ℝ)) ≤ #(Matrix (Fin 3) (Fin 3) ℝ) :=
    Cardinal.mk_le_of_injective Subtype.val_injective
  have hmat : #(Matrix (Fin 3) (Fin 3) ℝ) = 𝔠 := by
    have h2 : (𝔠 : Cardinal) ^ (2 : Cardinal) = 𝔠 := by
      rw [show (2 : Cardinal) = 1 + 1 by norm_num, Cardinal.power_add, Cardinal.power_one,
        Cardinal.continuum_mul_self]
    have h3 : (𝔠 : Cardinal) ^ (3 : Cardinal) = 𝔠 := by
      rw [show (3 : Cardinal) = 2 + 1 by norm_num, Cardinal.power_add, h2, Cardinal.power_one,
        Cardinal.continuum_mul_self]
    have hfin : #(Fin 3) = (3 : Cardinal) := by simp
    change #(Fin 3 → Fin 3 → ℝ) = 𝔠
    simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, hfin, Cardinal.mk_real]
    rw [h3, h3]
  exact hsurj.trans (hinj.trans_eq hmat)

/-- Positive-threshold cusp-escape minima for `0 < r ≤ (bestEllipsoidVal N) ^ (2 / 3)`: there
exist continuum many unimodular lattices `L ∈ SL(3, ℝ) / SL(3, ℤ)` realizing `r` as the
`IsLeast` cusp-escape threshold along `diagFlow 2 t`. -/
theorem corollary_three_pos {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {r : ℝ} (hr0 : 0 < r) (hr_le : r ≤ bestEllipsoidVal N ^ (2 / 3 : ℝ)) :
    #({L : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3 |
      IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
        diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} r}) = 𝔠 := by
  let L₀ : ℝ := r ^ (3 / 2 : ℝ)
  have hM_nn : 0 ≤ bestEllipsoidVal N := (bestEllipsoidVal_pos hN).le
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hr0 _
  have hL₀_le : L₀ ≤ bestEllipsoidVal N := by
    calc L₀ = r ^ (3 / 2 : ℝ) := rfl
      _ ≤ (bestEllipsoidVal N ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hr0.le hr_le (by norm_num)
      _ = bestEllipsoidVal N := by
          rw [← Real.rpow_mul hM_nn, show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  let aSeq : ℕ → ℝ := fun n ↦ L₀ * (1 - 1 / ((n : ℝ) + 2))
  let bSeq : ℕ → ℝ := fun n ↦ L₀ * (1 - 1 / ((n : ℝ) + 3))
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc (aSeq n) (bSeq n)
  have hIc : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b := fun n ↦ by
    have hlt_frac : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact ⟨aSeq n, bSeq n, mul_lt_mul_of_pos_left (by linarith) hL₀_pos, rfl⟩
  have hIs : ∀ n : ℕ, I n ⊆ Set.Icc 0 (bestEllipsoidVal N) := fun n x hx ↦ by
    have ha_nn : 0 ≤ aSeq n := by
      have h12 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact mul_nonneg hL₀_pos.le (by linarith)
    have h13 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have hb_le : bSeq n ≤ bestEllipsoidVal N :=
      (mul_le_of_le_one_right hL₀_pos.le (by linarith)).trans hL₀_le
    exact ⟨ha_nn.trans hx.1, hx.2.trans hb_le⟩
  let S : Set (Fin 2 → ℝ) := {v | TheoremOneProperty N 0 1 I 1 (fun _ ↦ 0) v}
  have hS_card : #S = 𝔠 := (theorem_one hN 0 one_pos I hIc hIs one_pos (fun _ ↦ 0)
    (isCongrRecurrence_one (fun _ ↦ 0))).1
  have himg_card : #(unimodularLatticeOfVec '' S) = 𝔠 :=
    cardinal_image_unimodularLatticeOfVec hS_card
  have hsub : unimodularLatticeOfVec '' S ⊆
      {L : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3 |
        IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
          diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} r} := by
    rintro _ ⟨v, hvS, rfl⟩
    rcases hvS with ⟨_, _, q, p, hseq, hmem, _⟩
    have hL₀_eq : L₀ = r ^ ((((2 : ℕ) : ℝ) + 1) / (2 : ℕ)) := by
      dsimp [L₀]; congr 1; norm_num
    have hlt_ev : ∀ᶠ n : ℕ in atTop,
        N (TauCeti.longDisplacement 2 v q p n) < r ^ ((((2 : ℕ) : ℝ) + 1) / (2 : ℕ)) := by
      refine Eventually.of_forall fun n ↦ ?_
      have h13 : 0 < 1 / ((n : ℝ) + 3) := by positivity
      have hlt_b : bSeq n < L₀ := by
        dsimp [bSeq]; nlinarith
      exact ((hmem n).2.trans_lt hlt_b).trans_eq hL₀_eq
    have htend_a : Tendsto aSeq atTop (𝓝 L₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [aSeq] using
        (tendsto_const_nhds (x := L₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    have htend_b : Tendsto bSeq atTop (𝓝 L₀) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [bSeq] using
        (tendsto_const_nhds (x := L₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    have htend : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement 2 v q p n)) atTop
        (𝓝 (r ^ ((((2 : ℕ) : ℝ) + 1) / (2 : ℕ)))) := by
      rw [← hL₀_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_a htend_b
        (fun n ↦ (hmem n).1) (fun n ↦ (hmem n).2)
    exact escapeMin_isLeast_of_tendsto_longDisplacement hN hseq hr0 hlt_ev htend
  exact le_antisymm ((Cardinal.mk_set_le _).trans cardinal_latticeSpace_le_continuum)
    (himg_card.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))

/-- Zero-threshold cusp-escape behavior: `IsLeast ... 0` fails unconditionally for every
lattice `L ∈ SL(3, ℝ) / SL(3, ℤ)`, whereas `IsGLB ... 0` is realized by continuum many lattices
`L ∈ SL(3, ℝ) / SL(3, ℤ)`. -/
theorem corollary_three_zero {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) :
    (∀ L : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3,
      ¬ IsLeast {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
        diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} 0) ∧
    #({L : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3 |
      IsGLB {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
        diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} 0}) = 𝔠 := by
  refine ⟨fun L ↦ not_isLeast_escape_zero 2 L (prodMaxSeminorm N), ?_⟩
  have hM_pos : 0 < bestEllipsoidVal N := bestEllipsoidVal_pos hN
  let M : ℝ := bestEllipsoidVal N
  let I : ℕ → Set ℝ := fun n ↦ Set.Icc 0 (M / ((n : ℝ) + 2))
  have hIc : ∀ n : ℕ, ∃ a b : ℝ, a < b ∧ I n = Set.Icc a b :=
    fun n ↦ ⟨0, M / ((n : ℝ) + 2), div_pos hM_pos (by positivity), rfl⟩
  have hIs : ∀ n : ℕ, I n ⊆ Set.Icc 0 M := fun n x hx ↦
    ⟨hx.1, hx.2.trans (div_le_self hM_pos.le (by linarith))⟩
  let S : Set (Fin 2 → ℝ) := {v | TheoremOneProperty N 0 1 I 1 (fun _ ↦ 0) v}
  have hS_card : #S = 𝔠 := (theorem_one hN 0 one_pos I hIc hIs one_pos (fun _ ↦ 0)
    (isCongrRecurrence_one (fun _ ↦ 0))).1
  have himg_card : #(unimodularLatticeOfVec '' S) = 𝔠 :=
    cardinal_image_unimodularLatticeOfVec hS_card
  have hsub : unimodularLatticeOfVec '' S ⊆
      {L : SL(3, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 3 |
        IsGLB {ε : ℝ | 0 < ε ∧ ∀ᶠ t : ℝ in atTop,
          diagFlow 2 t • L ∉ mahlerCompactSet 3 (prodMaxSeminorm N) ε} 0} := by
    rintro _ ⟨v, hvS, rfl⟩
    rcases hvS with ⟨_, _, q, p, hseq, hmem, _⟩
    have h0 : Tendsto (fun n : ℕ ↦ M / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun n : ℕ ↦ N (TauCeti.longDisplacement 2 v q p n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n ↦ (hmem n).1) (fun n ↦ (hmem n).2)
    exact isGLB_escape_zero_of_tendsto_zero hseq htend
  exact le_antisymm ((Cardinal.mk_set_le _).trans cardinal_latticeSpace_le_continuum)
    (himg_card.symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))

/-- Any two overlapping `ℤ³`-bases `(w₃, w₂, w₁)` and `(w₂, w₁, w₀)` are related by
`w₀ = s • w₁ + i • w₂ + σ • w₃` with `σ ∈ {1, -1}`. -/
theorem IsIntLatticeBasis3.exists_linear_recurrence {w₃ w₂ w₁ w₀ : Fin 3 → ℤ}
    (hprev : IsIntLatticeBasis3 w₃ w₂ w₁) (hcurr : IsIntLatticeBasis3 w₂ w₁ w₀) :
    ∃ s i σ : ℤ, (σ = 1 ∨ σ = -1) ∧ w₀ = s • w₁ + i • w₂ + σ • w₃ := by
  obtain ⟨c, hc, _⟩ := hprev.exists_unique_coords w₀
  have hdet_eq :
      (Matrix.of ![w₂, w₁, c 0 • w₃ + c 1 • w₂ + c 2 • w₁]).det =
        c 0 * (Matrix.of ![w₃, w₂, w₁]).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Matrix.of_apply]
    ring
  rw [hc] at hdet_eq
  rw [isIntLatticeBasis3_iff] at hprev hcurr
  have hdet_abs : |c 0| * 1 = 1 := by
    calc |c 0| * 1 = |c 0| * |(Matrix.of ![w₃, w₂, w₁]).det| := by rw [hprev]
      _ = |c 0 * (Matrix.of ![w₃, w₂, w₁]).det| := (abs_mul _ _).symm
      _ = |(Matrix.of ![w₂, w₁, w₀]).det| := by rw [hdet_eq]
      _ = 1 := hcurr
  have hσ : c 0 = 1 ∨ c 0 = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (by omega)
  refine ⟨c 2, c 1, c 0, hσ, ?_⟩
  rw [← hc]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Necessity of the congruence-recurrence condition: if `q 0 = 1`, consecutive triples of
`approxLatVec (q ·) (p ·)` form `ℤ³`-bases for all `k ≥ 2`, and `q k ≡ z k [MOD m]` for all
`k ≥ 1`, then `z` necessarily satisfies `IsCongrRecurrence m z`. -/
theorem remark_three_necessity (m : ℕ) (z q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (hq0 : q 0 = 1)
    (hbasis : ∀ n : ℕ, 2 ≤ n →
      IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
        (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n)))
    (hcongr : ∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) :
    IsCongrRecurrence m z := by
  intro n hn
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · refine ⟨(z 1 : ℤ), 0, 1, Or.inl rfl, ?_⟩
    simp [Int.ModEq]
  · refine ⟨0, (z 2 : ℤ), 1, Or.inl rfl, ?_⟩
    simp [Int.ModEq]
  · have hprev := hbasis (n - 1) (by omega)
    have hcurr := hbasis n (by omega)
    have heq1 : n - 1 - 2 = n - 3 := by omega
    have heq2 : n - 1 - 1 = n - 2 := by omega
    rw [heq1, heq2] at hprev
    obtain ⟨s, i, σ, hσ, hw⟩ := hprev.exists_linear_recurrence hcurr
    have h0 := congr_fun hw 0
    simp only [approxLatVec_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hqn : (q n : ℤ) ≡ (z n : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr (hcongr n hn)
    have hsub1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    have hsub2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
    have hsub3 : (n : ℤ) - 3 = ((n - 3 : ℕ) : ℤ) := by omega
    have hqn1 : (q (n - 1) : ℤ) ≡ congrTargetExt z ((n : ℤ) - 1) [ZMOD m] := by
      rw [hsub1, congrTargetExt_of_one_le z (by omega : 1 ≤ n - 1)]
      exact Int.natCast_modEq_iff.mpr (hcongr (n - 1) (by omega))
    have hqn2 : (q (n - 2) : ℤ) ≡ congrTargetExt z ((n : ℤ) - 2) [ZMOD m] := by
      rw [hsub2, congrTargetExt_of_one_le z (by omega : 1 ≤ n - 2)]
      exact Int.natCast_modEq_iff.mpr (hcongr (n - 2) (by omega))
    have hqn3 : (q (n - 3) : ℤ) ≡ congrTargetExt z ((n : ℤ) - 3) [ZMOD m] := by
      rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
      · simp [hq0, Int.ModEq]
      · have hq3 := Int.natCast_modEq_iff.mpr (hcongr (n - 3) (by omega))
        rwa [hsub3, congrTargetExt_of_one_le z (by omega : 1 ≤ n - 3)]
    have hcomb : (q n : ℤ) ≡ s * congrTargetExt z ((n : ℤ) - 1) +
        i * congrTargetExt z ((n : ℤ) - 2) + σ * congrTargetExt z ((n : ℤ) - 3) [ZMOD m] := by
      rw [h0]
      exact ((Int.ModEq.mul_left s hqn1).add (Int.ModEq.mul_left i hqn2)).add
        (Int.ModEq.mul_left σ hqn3)
    exact ⟨s, i, σ, hσ, hqn.symm.trans hcomb⟩

end RemarksAndCorollaries

/-! ### Section 4: Concrete Intended-Domain Witness -/

section ConcreteWitness

/-- Concrete intended-domain witness for `theorem_one` and `theorem_one_table`: for the `l¹`
taxicab norm `N := lpSeminorm 2 1 le_rfl` (best ellipsoid `(1, 1, √2)` with `D = √2 > 1`),
direction cone `Ω(π / 4, π / 8)`, interval `I := fun _ ↦ [1 / 4, bestEllipsoidVal N]`, and
modulus `1 mod 3`, there exist continuum many `v : Fin 2 → ℝ` realizing `TheoremOneProperty`, an
explicit witness `v` satisfying every requirement, and
`bestEllipsoidVal N = √2 * 7 ^ (-1 / 4)`. -/
theorem theorem_one_concrete_witness :
    let N := lpSeminorm 2 1 le_rfl
    let I : ℕ → Set ℝ := fun _ ↦ Set.Icc (1 / 4) (bestEllipsoidVal N)
    #({v : Fin 2 → ℝ | TheoremOneProperty N (Real.pi / 4) (Real.pi / 8) I 3 (fun _ ↦ 1) v}) = 𝔠 ∧
      (∃ v : Fin 2 → ℝ, TheoremOneProperty N (Real.pi / 4) (Real.pi / 8) I 3 (fun _ ↦ 1) v) ∧
      bestEllipsoidVal N = Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  intro N I
  obtain ⟨hN, _, hval, _⟩ := lpSeminorm_one_witness
  have hlt : (1 / 4 : ℝ) < bestEllipsoidVal N := by
    have hpow : ((1 / 4 : ℝ) ^ 4) < (Real.sqrt 2 * (7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := by
      have h7 : ((7 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = (7 : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((7 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [mul_pow, show (Real.sqrt 2) ^ 4 = 4 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num, h7]
      norm_num
    rw [hval]
    exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 4 ≠ 0)).mp hpow
  have hcard :
      #({v : Fin 2 → ℝ | TheoremOneProperty N (Real.pi / 4) (Real.pi / 8) I 3 (fun _ ↦ 1) v}) =
        𝔠 :=
    (theorem_one hN (Real.pi / 4) (by positivity) I (fun _ ↦ ⟨1 / 4, bestEllipsoidVal N, hlt, rfl⟩)
      (fun _ x hx ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hx.1, hx.2⟩)
      (by norm_num) (fun _ ↦ 1) stepCylinder_concrete_witness.1).1
  have hne : ({v : Fin 2 → ℝ | TheoremOneProperty N (Real.pi / 4) (Real.pi / 8) I 3 (fun _ ↦ 1)
      v}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : #(∅ : Set (Fin 2 → ℝ)) = 0 := by simp
    rw [hempty, hzero] at hcard
    exact Cardinal.continuum_ne_zero hcard.symm
  exact ⟨hcard, hne, hval⟩

end ConcreteWitness

end Papers.arxiv_2308_03049
