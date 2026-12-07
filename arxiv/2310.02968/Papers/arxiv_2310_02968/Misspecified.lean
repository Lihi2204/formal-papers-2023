module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v3), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.EstimatorMSE

/-!
# Minimax Rates and Lower Bounds under Misspecification (Theorems S.2 & S.4)

Frequentist Sobolev-ball lower bounds and sharp two-sided convergence rates for the population
hierarchical Bayes posterior mean estimator (`postMeanG`) and projection thresholding estimator
(`threshEstG`) under misspecified prior or threshold smoothness $\beta \neq \alpha$ in
`arXiv:2310.02968v3`, together with shared elementary helpers and an explicit counterexample
refuting the misprinted exponent denominator `1 + 2 * α` in Theorem S.4 (`proofs_v5.tex:846`),
under standard Lean axioms. Subject-specific misspecified results live in `MisspecifiedSubjPost`
(Theorem S.1) and `MisspecifiedSubjThresh` (Theorem S.3).

## Source correspondence
From `proofs_v5.tex`:
- Theorem S.2 (`proofs_v5.tex:671-679`, Section S.8): population-level posterior mean lower
  bound under misspecified prior decay `\beta > 0`.
- Theorem S.4 (`proofs_v5.tex:840-848` & `882`, Section S.11): two-sided rate for population
  projection thresholding with repaired exponent denominator `1 + 2 * \beta`, plus counterexample
  refuting the misprinted denominator `1 + 2 * \alpha` at `proofs_v5.tex:846`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Elementary real-power, floor, tail-sum, and single-mode helpers -/

/-- Lower-bound the supremum over a Sobolev ellipsoid from a uniform upper bound and a single
ellipsoid witness. -/
theorem le_iSup_sobolevEllipsoid_of_exists {ψ : HilbertBasis ℕ ℝ L2Unit} {α R LB B : ℝ}
    {f : L2Unit → ℝ} (hB : ∀ gStar ∈ ψ.sobolevEllipsoid α R, f gStar ≤ B)
    {g₀ : L2Unit} (hg₀ : g₀ ∈ ψ.sobolevEllipsoid α R) (hLB : LB ≤ f g₀) :
    LB ≤ ⨆ gStar ∈ ψ.sobolevEllipsoid α R, f gStar := by
  classical
  have hrange : BddAbove (Set.range fun gStar : L2Unit ↦
      ⨆ (_ : gStar ∈ ψ.sobolevEllipsoid α R), f gStar) := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨gStar, rfl⟩
    by_cases hg : gStar ∈ ψ.sobolevEllipsoid α R
    · dsimp only; rw [ciSup_pos hg]; exact (hB gStar hg).trans (le_max_left B 0)
    · dsimp only; rw [ciSup_neg hg, Real.sSup_empty]; exact le_max_right B 0
  have hle := le_ciSup hrange g₀
  rw [ciSup_pos hg₀] at hle
  exact hLB.trans hle

/-- Upper-bound the supremum over a Sobolev ellipsoid from a nonnegative uniform bound. -/
theorem iSup_sobolevEllipsoid_le_of_forall {ψ : HilbertBasis ℕ ℝ L2Unit} {α R B : ℝ}
    (hB0 : 0 ≤ B) {f : L2Unit → ℝ} (hB : ∀ gStar ∈ ψ.sobolevEllipsoid α R, f gStar ≤ B) :
    (⨆ gStar ∈ ψ.sobolevEllipsoid α R, f gStar) ≤ B := by
  refine ciSup_le fun gStar ↦ ?_
  by_cases hg : gStar ∈ ψ.sobolevEllipsoid α R
  · rw [ciSup_pos hg]; exact hB gStar hg
  · rw [ciSup_neg hg, Real.sSup_empty]; exact hB0

/-- Standard two-sided bounds on `Nat.floor x` and `Nat.floor x + 1` when `1 ≤ x`. -/
theorem nat_floor_bounds_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ (Nat.floor x : ℝ) ∧ (1 / 2 : ℝ) * x ≤ (Nat.floor x : ℝ) ∧
      (Nat.floor x : ℝ) ≤ x ∧ x < (Nat.floor x : ℝ) + 1 ∧
      (Nat.floor x : ℝ) + 1 ≤ 2 * x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have h1 : 1 ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have h1r : (1 : ℝ) ≤ (Nat.floor x : ℝ) := Nat.one_le_cast.mpr h1
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
  exact ⟨h1r, by linarith only [h1r, hlt], hle, hlt, by linarith only [hx, hle]⟩

/-- Identity `x ^ (1 / (1 + 2 * γ)) * x⁻¹ = x ^ (-(2 * γ) / (1 + 2 * γ))` for `0 < x`, `0 < γ`. -/
theorem rpow_one_div_mul_inv_gen {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    x ^ (1 / (1 + 2 * γ)) * x⁻¹ = x ^ (-(2 * γ) / (1 + 2 * γ)) := by
  have h12 : 1 + 2 * γ ≠ 0 := by linarith only [hγ]
  rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
  congr 1; field_simp [h12]; ring

/-- Identity `(x ^ (1 / (1 + 2 * δ))) ^ (-2 * γ) = x ^ (-(2 * γ) / (1 + 2 * δ))`. -/
theorem rpow_one_div_rpow_neg_two_gen {x δ γ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    (x ^ (1 / (1 + 2 * δ))) ^ (-2 * γ) = x ^ (-(2 * γ) / (1 + 2 * δ)) := by
  have h12 : 1 + 2 * δ ≠ 0 := by linarith only [hδ]
  rw [← Real.rpow_mul hx.le]; congr 1; field_simp [h12]

/-- Identity `(x ^ (1 / (1 + 2 * γ))) ^ (-1 - 2 * γ) = x⁻¹` for `0 < x`, `0 < γ`. -/
theorem rpow_one_div_rpow_neg_one_sub_two {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    (x ^ (1 / (1 + 2 * γ))) ^ (-1 - 2 * γ) = x⁻¹ := by
  have h12 : 1 + 2 * γ ≠ 0 := by linarith only [hγ]
  rw [← Real.rpow_mul hx.le,
    show 1 / (1 + 2 * γ) * (-1 - 2 * γ) = (-1 : ℝ) by field_simp [h12]; ring,
    Real.rpow_neg_one]

private lemma mul_rpow_one_div_rpow_neg_four {x γ : ℝ} (hx : 0 < x) (hγ : 0 < γ) :
    x * (x ^ (1 / (1 + 2 * γ))) ^ (-1 - 4 * γ) = x ^ (-(2 * γ) / (1 + 2 * γ)) := by
  have h12 : 1 + 2 * γ ≠ 0 := by linarith only [hγ]
  rw [← Real.rpow_mul hx.le]
  nth_rw 1 [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; field_simp [h12]; ring

/-- Monotonicity of `x ^ (-(2 * a) / (1 + 2 * a))` in `a > 0` when `1 ≤ x`. -/
theorem rpow_neg_two_div_one_add_le_of_le {x a b : ℝ} (hx : 1 ≤ x)
    (ha : 0 < a) (hab : a ≤ b) :
    x ^ (-(2 * b) / (1 + 2 * b)) ≤ x ^ (-(2 * a) / (1 + 2 * a)) := by
  have ha1 : 0 < 1 + 2 * a := by linarith only [ha]
  have hb1 : 0 < 1 + 2 * b := by linarith only [ha, hab]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  rw [div_le_div_iff₀ hb1 ha1]; nlinarith

/-- Single basis mode `(R * (k₀ + 1) ^ (-α)) • ψ k₀` belongs to `ψ.sobolevEllipsoid α R`. -/
theorem single_mode_sobolev_mem {ψ : HilbertBasis ℕ ℝ L2Unit} {α R : ℝ}
    (_hR : 0 ≤ R) (k₀ : ℕ) :
    ((R * ((k₀ + 1 : ℝ) ^ (-α))) • ψ k₀) ∈ ψ.sobolevEllipsoid α R := by
  refine ψ.single_smul_mem_sobolevEllipsoid k₀ (le_of_eq ?_)
  have hu : (0 : ℝ) < (k₀ + 1 : ℝ) := by positivity
  rw [mul_pow, sq ((k₀ + 1 : ℝ) ^ (-α)), ← Real.rpow_add hu, mul_assoc, ← Real.rpow_add hu,
    show -α + -α + 2 * α = (0 : ℝ) by ring, Real.rpow_zero, mul_one]

/-- Exact squared coordinate and polynomial lower bound for a single-mode Sobolev witness. -/
theorem single_mode_inner_sq_and_lower {ψ : HilbertBasis ℕ ℝ L2Unit} {α R M N δ : ℝ}
    (hα : 0 < α) (_hR : 0 ≤ R) (hM : 0 < M) (hN : 1 ≤ N) (hδ : 0 < δ) {k₀ : ℕ}
    (hk₀ : (k₀ : ℝ) ≤ M * (N ^ (1 / (1 + 2 * δ)))) :
    let gStar : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • ψ k₀
    ⟪ψ k₀, gStar⟫_ℝ ^ 2 = R ^ 2 * ((k₀ + 1 : ℝ) ^ (-2 * α)) ∧
      R ^ 2 * (M + 1) ^ (-2 * α) * (N ^ (-(2 * α) / (1 + 2 * δ))) ≤
        ⟪ψ k₀, gStar⟫_ℝ ^ 2 := by
  intro gStar
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hX : 1 ≤ N ^ (1 / (1 + 2 * δ)) := Real.one_le_rpow hN (by positivity)
  have hinner : ⟪ψ k₀, gStar⟫_ℝ ^ 2 = R ^ 2 * ((k₀ + 1 : ℝ) ^ (-2 * α)) := by
    dsimp only [gStar]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ψ.orthonormal.1 k₀, one_pow, mul_one,
      mul_pow, sq ((k₀ + 1 : ℝ) ^ (-α)), ← Real.rpow_add (by positivity),
      show -α + -α = -2 * α by ring]
  refine ⟨hinner, ?_⟩
  rw [hinner]
  have hk1 : (k₀ + 1 : ℝ) ≤ (M + 1) * (N ^ (1 / (1 + 2 * δ))) := by linarith only [hk₀, hX]
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by linarith only [hα] : -2 * α ≤ 0)
  rw [Real.mul_rpow (by positivity) (by positivity),
    rpow_one_div_rpow_neg_two_gen hN_pos hδ] at hpow
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (sq_nonneg R)

/-- Summability and total `L²` norm bound `∑' k, ⟪ψ k, gStar⟫² ≤ R²` on `ψ.sobolevEllipsoid α R`. -/
theorem tsum_inner_sq_le_sq_of_mem_sobolevEllipsoid {ψ : HilbertBasis ℕ ℝ L2Unit}
    {α R : ℝ} (hα : 0 ≤ α) {gStar : L2Unit} (hgStar : gStar ∈ ψ.sobolevEllipsoid α R) :
    Summable (fun k : ℕ ↦ ⟪ψ k, gStar⟫_ℝ ^ 2) ∧
      (∑' k : ℕ, ⟪ψ k, gStar⟫_ℝ ^ 2) ≤ R ^ 2 := by
  have hdrop := ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα hgStar 0
  simpa only [add_zero, Nat.cast_zero, zero_add, Real.one_rpow, one_mul] using hdrop

/-- Tail sum lower bound `∑' k, w (k + K) ≳ N ^ (-(2 * γ) / (1 + 2 * δ))` for `IsPolyDecay`. -/
theorem tsum_tail_isPolyDecay_lower {w : ℕ → ℝ≥0} {γ c₁ c₂ M N δ : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hN : 1 ≤ N) (hδ : 0 < δ)
    (hw : IsPolyDecay w γ c₁ c₂) {K : ℕ} (hK : (K : ℝ) ≤ M * (N ^ (1 / (1 + 2 * δ)))) :
    c₁ * (2 * γ)⁻¹ * (M + 1) ^ (-2 * γ) * (N ^ (-(2 * γ) / (1 + 2 * δ))) ≤
      ∑' k : ℕ, (w (k + K) : ℝ) := by
  obtain ⟨hc₁, _, hw_b⟩ := (isPolyDecay_iff _ _ _ _).mp hw
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hX : 1 ≤ N ^ (1 / (1 + 2 * δ)) := Real.one_le_rpow hN (by positivity)
  have hsum_w : Summable (fun k : ℕ ↦ (w (k + K) : ℝ)) :=
    (summable_nat_add_iff K).mpr (NNReal.summable_coe.mpr (hw.summable hγ))
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-(1 + 2 * γ)))) := by
    have h1 := (summable_nat_add_iff K).mpr
      (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * γ))
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1
  have hpt : ∀ k : ℕ, c₁ * ((k + K + 1 : ℝ) ^ (-(1 + 2 * γ))) ≤ (w (k + K) : ℝ) := fun k ↦ by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
      show -1 - 2 * γ = -(1 + 2 * γ) by ring] using (hw_b (k + K)).1
  have htail := Real.le_tsum_nat_add_rpow_neg (by linarith : 1 < 1 + 2 * γ) K
  rw [show (1 + 2 * γ - 1 : ℝ) = 2 * γ by ring,
    show (1 - (1 + 2 * γ) : ℝ) = -2 * γ by ring] at htail
  have hK1 : (K + 1 : ℝ) ≤ (M + 1) * (N ^ (1 / (1 + 2 * δ))) := by linarith only [hK, hX]
  have hpow : ((M + 1) * (N ^ (1 / (1 + 2 * δ)))) ^ (-2 * γ) ≤ (K + 1 : ℝ) ^ (-2 * γ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hK1 (by linarith only [hγ])
  calc c₁ * (2 * γ)⁻¹ * (M + 1) ^ (-2 * γ) * (N ^ (-(2 * γ) / (1 + 2 * δ)))
      = c₁ * ((2 * γ)⁻¹ * (((M + 1) * (N ^ (1 / (1 + 2 * δ)))) ^ (-2 * γ))) := by
        rw [Real.mul_rpow (by positivity) (by positivity), rpow_one_div_rpow_neg_two_gen hN_pos hδ]
        ring
    _ ≤ c₁ * ((2 * γ)⁻¹ * ((K + 1 : ℝ) ^ (-2 * γ))) := by gcongr
    _ ≤ c₁ * (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-(1 + 2 * γ)))) := by gcongr
    _ = ∑' k : ℕ, c₁ * ((k + K + 1 : ℝ) ^ (-(1 + 2 * γ))) := tsum_mul_left.symm
    _ ≤ ∑' k : ℕ, (w (k + K) : ℝ) := (hsum_rpow.mul_left c₁).tsum_le_tsum hpt hsum_w

/-- Tail squared-sum lower bound `N * ∑' k, w (k + K) ^ 2 ≳ N ^ (-(2 * γ) / (1 + 2 * γ))`. -/
theorem tsum_tail_sq_isPolyDecay_lower {w : ℕ → ℝ≥0} {γ c₁ c₂ M N : ℝ}
    (hγ : 0 < γ) (hM : 0 < M) (hN : 1 ≤ N)
    (hw : IsPolyDecay w γ c₁ c₂) {K : ℕ} (hK : (K : ℝ) ≤ M * (N ^ (1 / (1 + 2 * γ)))) :
    Summable (fun k : ℕ ↦ (w k : ℝ) ^ 2) ∧
      c₁ ^ 2 * (1 + 4 * γ)⁻¹ * (M + 1) ^ (-1 - 4 * γ) * (N ^ (-(2 * γ) / (1 + 2 * γ))) ≤
        N * ∑' k : ℕ, (w (k + K) : ℝ) ^ 2 := by
  obtain ⟨hc₁, _, hw_b⟩ := (isPolyDecay_iff _ _ _ _).mp hw
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hX : 1 ≤ N ^ (1 / (1 + 2 * γ)) := Real.one_le_rpow hN (by positivity)
  have hsum_w : Summable (fun k : ℕ ↦ (w k : ℝ)) := NNReal.summable_coe.mpr (hw.summable hγ)
  have hsum_sq : Summable (fun k : ℕ ↦ (w k : ℝ) ^ 2) := by
    let S : ℝ := ∑' j : ℕ, (w j : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum_w.mul_left S)
    rw [sq]; exact mul_le_mul_of_nonneg_right (hsum_w.le_tsum k fun _ _ ↦ (w _).coe_nonneg)
      (w k).coe_nonneg
  refine ⟨hsum_sq, ?_⟩
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-(2 + 4 * γ)))) := by
    have h1 := (summable_nat_add_iff K).mpr
      (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 2 + 4 * γ))
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using h1
  have hpt : ∀ k : ℕ, c₁ ^ 2 * ((k + K + 1 : ℝ) ^ (-(2 + 4 * γ))) ≤ (w (k + K) : ℝ) ^ 2 := by
    intro k
    have hsq := pow_le_pow_left₀ (by positivity) (hw_b (k + K)).1 2
    have hrp : (((k + K : ℕ) : ℝ) + 1) ^ (-1 - 2 * γ) =
        (k + K + 1 : ℝ) ^ (-1 - 2 * γ) := by push_cast; ring
    have hrp2 : ((k + K + 1 : ℝ) ^ (-1 - 2 * γ)) ^ 2 = (k + K + 1 : ℝ) ^ (-(2 + 4 * γ)) := by
      rw [sq, ← Real.rpow_add (by positivity)]; congr 1; ring
    rw [mul_pow, hrp, hrp2] at hsq
    exact hsq
  have htail := Real.le_tsum_nat_add_rpow_neg (by linarith : 1 < 2 + 4 * γ) K
  rw [show (2 + 4 * γ - 1 : ℝ) = 1 + 4 * γ by ring,
    show (1 - (2 + 4 * γ) : ℝ) = -1 - 4 * γ by ring] at htail
  have hK1 : (K + 1 : ℝ) ≤ (M + 1) * (N ^ (1 / (1 + 2 * γ))) := by linarith only [hK, hX]
  have hpow : ((M + 1) * (N ^ (1 / (1 + 2 * γ)))) ^ (-1 - 4 * γ) ≤ (K + 1 : ℝ) ^ (-1 - 4 * γ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hK1 (by linarith only [hγ])
  have htsum_ge : c₁ ^ 2 * ((1 + 4 * γ)⁻¹ * (((M + 1) * (N ^ (1 / (1 + 2 * γ)))) ^ (-1 - 4 * γ))) ≤
      ∑' k : ℕ, (w (k + K) : ℝ) ^ 2 := by
    calc c₁ ^ 2 * ((1 + 4 * γ)⁻¹ * (((M + 1) * (N ^ (1 / (1 + 2 * γ)))) ^ (-1 - 4 * γ)))
        ≤ c₁ ^ 2 * ((1 + 4 * γ)⁻¹ * ((K + 1 : ℝ) ^ (-1 - 4 * γ))) := by gcongr
      _ ≤ c₁ ^ 2 * (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-(2 + 4 * γ)))) := by gcongr
      _ = ∑' k : ℕ, c₁ ^ 2 * ((k + K + 1 : ℝ) ^ (-(2 + 4 * γ))) := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (w (k + K) : ℝ) ^ 2 :=
          (hsum_rpow.mul_left (c₁ ^ 2)).tsum_le_tsum hpt ((summable_nat_add_iff K).mpr hsum_sq)
  calc c₁ ^ 2 * (1 + 4 * γ)⁻¹ * (M + 1) ^ (-1 - 4 * γ) * (N ^ (-(2 * γ) / (1 + 2 * γ)))
      = N * (c₁ ^ 2 * ((1 + 4 * γ)⁻¹ * (((M + 1) * (N ^ (1 / (1 + 2 * γ)))) ^ (-1 - 4 * γ)))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← mul_rpow_one_div_rpow_neg_four hN_pos hγ]
        ring
    _ ≤ N * ∑' k : ℕ, (w (k + K) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left htsum_ge hN_pos.le

/-! ### 2. Population-level posterior mean lower bound under misspecification (Theorem S.2) -/

private lemma postMeanG_summable_and_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : TwoLevelFreqSetup m Ω P)
    {α R : ℝ} (hα : 0 ≤ α) {zeta : ℕ → ℝ≥0} (hzeta : Summable (fun k : ℕ ↦ (zeta k : ℝ))) :
    let varTerm : ℕ → ℝ := fun k ↦
      (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2
    Summable varTerm ∧
      (∀ (gStar : L2Unit) (k₀ : ℕ),
        (((n : ℝ) * (M.tlam k₀ : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) + (n : ℝ) * (M.tlam k₀ : ℝ) + 1)) ^ 2 *
          ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 + (∑' k : ℕ, varTerm k) ≤
          ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ∧
      (∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
          R ^ 2 + ∑' k : ℕ, varTerm k) := by
  intro varTerm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzeta_sq : Summable (fun k : ℕ ↦ (zeta k : ℝ) ^ 2) := by
    let S : ℝ := ∑' j : ℕ, (zeta j : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hzeta.mul_left S)
    rw [sq]; exact mul_le_mul_of_nonneg_right (hzeta.le_tsum k fun _ _ ↦ (zeta _).coe_nonneg)
      (zeta k).coe_nonneg
  have hsum_var : Summable varTerm := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hzeta_sq.mul_left ((n : ℝ) * (m : ℝ)))
    have h1 : (n : ℝ) * (M.tlam k : ℝ) + 1 ≤
        ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2 := by
      have ha : 0 ≤ (n : ℝ) * (M.tlam k : ℝ) := mul_nonneg hn_pos.le (M.tlam k).coe_nonneg
      have hb : 0 ≤ (n : ℝ) * (m : ℝ) * (zeta k : ℝ) := by positivity
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbias_fn : ∀ gStar : L2Unit,
      let biasTerm : ℕ → ℝ := fun k ↦
        (((n : ℝ) * (M.tlam k : ℝ) + 1) /
          ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2 *
        ⟪M.ψ k, gStar⟫_ℝ ^ 2
      (∀ k : ℕ, biasTerm k ≤ ⟪M.ψ k, gStar⟫_ℝ ^ 2) ∧ Summable biasTerm ∧
        ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P =
          (∑' k : ℕ, biasTerm k) + ∑' k : ℕ, varTerm k := by
    intro gStar biasTerm
    have hg_sum : Summable (fun k : ℕ ↦ ⟪M.ψ k, gStar⟫_ℝ ^ 2) := by
      simpa only [real_inner_comm gStar (M.ψ _), ← sq] using
        M.ψ.summable_inner_mul_inner gStar gStar
    have hle : ∀ k : ℕ, biasTerm k ≤ ⟪M.ψ k, gStar⟫_ℝ ^ 2 := fun k ↦ by
      have hle1 : ((n : ℝ) * (M.tlam k : ℝ) + 1) /
          ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr
          (by linarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos.le) (zeta k).coe_nonneg])
      have hsq1 := pow_le_pow_left₀ (by positivity) hle1 2
      rw [one_pow] at hsq1
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    have hsum_b : Summable biasTerm :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hg_sum
    refine ⟨hle, hsum_b, ?_⟩
    rw [(postMeanG_mse M hm hn hzeta gStar).2]
    exact hsum_b.tsum_add hsum_var
  refine ⟨hsum_var, fun gStar k₀ ↦ ?_, fun gStar hgStar ↦ ?_⟩
  · obtain ⟨_, hsum_b, heq⟩ := hbias_fn gStar
    rw [heq]; exact add_le_add (hsum_b.le_tsum k₀ fun _ _ ↦ by positivity) (le_refl _)
  · obtain ⟨hle, hsum_b, heq⟩ := hbias_fn gStar
    obtain ⟨hg_sum, htsum_g⟩ := tsum_inner_sq_le_sq_of_mem_sobolevEllipsoid hα hgStar
    rw [heq]; exact add_le_add ((hsum_b.tsum_le_tsum hle hg_sum).trans htsum_g) (le_refl _)

private lemma postMeanG_var_tsum_lower {β b₁ b₂ αtilde d₁ d₂ : ℝ} (hβ : 0 < β)
    (hαtilde : 0 < αtilde) (hd₁ : 0 < d₁) {zeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) ≤
        ∑' k : ℕ,
          (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2 := by
  obtain ⟨hb₁_pos, hb₁_le, hzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
  have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
  let D₂ : ℝ := max d₂ 1
  let c_m : ℝ := b₁ ^ 2 * d₁ / (b₂ + D₂ + 1) ^ 2
  let c_tail : ℝ := b₁ ^ 2 / (b₂ + D₂ + 1) ^ 2 * (1 + 4 * β)⁻¹ * (2 : ℝ) ^ (-1 - 4 * β)
  let C : ℝ := min (c_m / 2) (c_tail / 2)
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le zero_lt_one (le_max_right d₂ 1)
  have hcm_pos : 0 < c_m := by positivity
  have hctail_pos : 0 < c_tail := by positivity
  refine ⟨C, lt_min (half_pos hcm_pos) (half_pos hctail_pos),
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
  obtain ⟨_, _, htlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp htlam
  have hd₂_le_D₂ : d₂ ≤ D₂ := le_max_left d₂ 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  let varTerm : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
      ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2
  have hsum_var := (postMeanG_summable_and_bounds (R := 1) hm hn M zero_le_one
    (NNReal.summable_coe.mpr (hzeta.summable hβ))).1
  have hv0 : c_m * (m : ℝ)⁻¹ ≤ varTerm 0 := by
    have hz0 := hzeta_b 0; have ht0 := htlam_b 0
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at hz0 ht0
    have hnum : (n : ℝ) ^ 2 * (m : ℝ) * (b₁ ^ 2 * d₁) ≤
        (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ) ^ 2 * ((n : ℝ) * (M.tlam 0 : ℝ) + 1) := by
      have hz_sq : b₁ ^ 2 ≤ (zeta 0 : ℝ) ^ 2 := pow_le_pow_left₀ hb₁_pos.le hz0.1 2
      have ht_lo : (n : ℝ) * d₁ ≤ (n : ℝ) * (M.tlam 0 : ℝ) + 1 := by nlinarith [ht0.1]
      calc (n : ℝ) ^ 2 * (m : ℝ) * (b₁ ^ 2 * d₁)
          = (n : ℝ) * (m : ℝ) * b₁ ^ 2 * ((n : ℝ) * d₁) := by ring
        _ ≤ (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ) ^ 2 * ((n : ℝ) * (M.tlam 0 : ℝ) + 1) := by gcongr
    have hden : (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ) + (n : ℝ) * (M.tlam 0 : ℝ) + 1 ≤
        (n : ℝ) * (m : ℝ) * (b₂ + D₂ + 1) := by
      have hd1 : (n : ℝ) * (m : ℝ) * (zeta 0 : ℝ) ≤ (n : ℝ) * (m : ℝ) * b₂ := by
        gcongr; exact hz0.2
      have hd2 : (n : ℝ) * (M.tlam 0 : ℝ) ≤ (n : ℝ) * (m : ℝ) * D₂ := by
        calc (n : ℝ) * (M.tlam 0 : ℝ) ≤ (n : ℝ) * D₂ := by gcongr; exact ht0.2.trans hd₂_le_D₂
          _ = (n : ℝ) * 1 * D₂ := by ring
          _ ≤ (n : ℝ) * (m : ℝ) * D₂ := by gcongr
      nlinarith only [hd1, hd2, show (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) by nlinarith]
    have hden_sq := pow_le_pow_left₀ (by positivity) hden 2
    calc c_m * (m : ℝ)⁻¹
        = ((n : ℝ) ^ 2 * (m : ℝ) * (b₁ ^ 2 * d₁)) /
            ((n : ℝ) * (m : ℝ) * (b₂ + D₂ + 1)) ^ 2 := by
          dsimp only [c_m]
          field_simp [hn_pos.ne', hm_pos.ne', (by positivity : b₂ + D₂ + 1 ≠ 0)]
      _ ≤ varTerm 0 := div_le_div₀ (by positivity) hnum (by positivity) hden_sq
  have htsum_ge0 : varTerm 0 ≤ ∑' k : ℕ, varTerm k :=
    hsum_var.le_tsum 0 fun _ _ ↦ by positivity
  let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * αtilde))
  let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
  rcases le_or_gt X₂ X₁ with hX21 | hX12
  · have hX₁_le_n : X₁ ≤ (n : ℝ) := (Real.rpow_le_rpow_of_exponent_le hn1
      (div_le_one_of_le₀ (by linarith) (by positivity))).trans_eq (Real.rpow_one _)
    have hm_le_N : ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤ (m : ℝ)⁻¹ := by
      rw [← rpow_one_div_mul_inv_gen hN_pos hβ]
      have hle := mul_le_mul_of_nonneg_right (hX21.trans hX₁_le_n) (inv_nonneg.mpr hN_pos.le)
      exact hle.trans_eq (by
        rw [hN_cast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul])
    calc C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)))
        ≤ (c_m / 2) * (2 * (m : ℝ)⁻¹) :=
          mul_le_mul (min_le_left _ _) (by linarith only [hm_le_N]) (by positivity) (by positivity)
      _ = c_m * (m : ℝ)⁻¹ := by ring
      _ ≤ ∑' k : ℕ, varTerm k := hv0.trans htsum_ge0
  · let K₀ : ℕ := Nat.floor X₂
    have hX₂ : 1 ≤ X₂ := Real.one_le_rpow hN1 (by positivity)
    obtain ⟨_, _, hK₀_le, hX₂_lt, _⟩ := nat_floor_bounds_of_one_le hX₂
    obtain ⟨hsum_zsq, htail_zsq⟩ := tsum_tail_sq_isPolyDecay_lower hβ zero_lt_one hN1 hzeta
      (by simpa only [one_mul] using hK₀_le)
    have htail_pt : ∀ j : ℕ,
        (((n * m : ℕ) : ℝ) / (b₂ + D₂ + 1) ^ 2) * ((zeta (j + K₀) : ℝ) ^ 2) ≤
          varTerm (j + K₀) := by
      intro j
      let k : ℕ := j + K₀
      have hu_gt : X₂ < (k + 1 : ℝ) := by
        have : (K₀ : ℝ) + 1 ≤ (k + 1 : ℝ) := by dsimp [k]; push_cast; linarith
        linarith only [hX₂_lt, this]
      have hN_zeta : (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ≤ b₂ := by
        have h1 : (k + 1 : ℝ) ^ (-1 - 2 * β) ≤ X₂ ^ (-1 - 2 * β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_gt.le (by linarith)
        rw [rpow_one_div_rpow_neg_one_sub_two hN_pos hβ] at h1
        calc (n : ℝ) * (m : ℝ) * (zeta k : ℝ)
            ≤ (n : ℝ) * (m : ℝ) * (b₂ * ((k + 1 : ℝ) ^ (-1 - 2 * β))) :=
              mul_le_mul_of_nonneg_left (hzeta_b k).2 (by positivity)
          _ ≤ (n : ℝ) * (m : ℝ) * (b₂ * ((n * m : ℕ) : ℝ)⁻¹) := by gcongr
          _ = b₂ := by rw [← hN_cast]; field_simp [hN_pos.ne']
      have hn_tlam : (n : ℝ) * (M.tlam k : ℝ) ≤ D₂ := by
        have h1 : (k + 1 : ℝ) ^ (-1 - 2 * αtilde) ≤ X₁ ^ (-1 - 2 * αtilde) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hX12.le.trans hu_gt.le) (by linarith)
        rw [rpow_one_div_rpow_neg_one_sub_two hn_pos hαtilde] at h1
        calc (n : ℝ) * (M.tlam k : ℝ)
            ≤ (n : ℝ) * (d₂ * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) :=
              mul_le_mul_of_nonneg_left (htlam_b k).2 (by positivity)
          _ ≤ (n : ℝ) * (D₂ * (n : ℝ)⁻¹) := by gcongr
          _ = D₂ := by field_simp [hn_pos.ne']
      have hden_sq := pow_le_pow_left₀ (by positivity)
        (by linarith only [hN_zeta, hn_tlam] :
          (n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1 ≤ b₂ + D₂ + 1) 2
      have hnum : ((n * m : ℕ) : ℝ) * (zeta k : ℝ) ^ 2 ≤
          (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) := by
        rw [hN_cast]
        exact le_mul_of_one_le_right (by positivity)
          (by linarith [mul_nonneg hn_pos.le (M.tlam k).coe_nonneg])
      calc (((n * m : ℕ) : ℝ) / (b₂ + D₂ + 1) ^ 2) * ((zeta k : ℝ) ^ 2)
          = (((n * m : ℕ) : ℝ) * (zeta k : ℝ) ^ 2) / (b₂ + D₂ + 1) ^ 2 := by ring
        _ ≤ varTerm k := div_le_div₀ (by positivity) hnum (by positivity) hden_sq
    have htail_var : c_tail * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
        ∑' k : ℕ, varTerm k := by
      have hshift : (∑' j : ℕ, varTerm (j + K₀)) ≤ ∑' k : ℕ, varTerm k := by
        rw [← hsum_var.sum_add_tsum_nat_add K₀]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have htsum_j := (((summable_nat_add_iff K₀).mpr hsum_zsq).mul_left
        (((n * m : ℕ) : ℝ) / (b₂ + D₂ + 1) ^ 2)).tsum_le_tsum htail_pt
        ((summable_nat_add_iff K₀).mpr hsum_var)
      rw [tsum_mul_left] at htsum_j
      calc c_tail * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
          = ((b₂ + D₂ + 1) ^ 2)⁻¹ *
              (b₁ ^ 2 * (1 + 4 * β)⁻¹ * (1 + 1) ^ (-1 - 4 * β) *
                ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) := by
            dsimp only [c_tail]; rw [show (1 + 1 : ℝ) = 2 by norm_num]; ring
        _ ≤ ((b₂ + D₂ + 1) ^ 2)⁻¹ * (((n * m : ℕ) : ℝ) * ∑' j : ℕ, (zeta (j + K₀) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left htail_zsq (by positivity)
        _ = (((n * m : ℕ) : ℝ) / (b₂ + D₂ + 1) ^ 2) * ∑' j : ℕ, (zeta (j + K₀) : ℝ) ^ 2 := by ring
        _ ≤ ∑' j : ℕ, varTerm (j + K₀) := htsum_j
        _ ≤ ∑' k : ℕ, varTerm k := hshift
    have h1 : C * (m : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (∑' k : ℕ, varTerm k) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by rw [div_mul_eq_mul_div, one_div]; linarith [hv0, htsum_ge0])
    have h2 : C * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
        (1 / 2 : ℝ) * (∑' k : ℕ, varTerm k) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (by rw [div_mul_eq_mul_div, one_div]; linarith [htail_var])
    rw [mul_add]; linarith only [h1, h2]

/-- Finite-witness Sobolev-ball frequentist MSE lower bound for the population posterior mean
estimator `postMeanG` under misspecified prior decay `β > 0` (Theorem S.2, Section S.8). -/
theorem exists_lowerBound_postMeanG_misspecified {α β R b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (hαtilde : 0 < αtilde)
    {zeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
        C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) ≤
          ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
  by_cases hd₁ : 0 < d₁
  · obtain ⟨hb₁_pos, hb₁_le, hzeta_b⟩ := (isPolyDecay_iff _ _ _ _).mp hzeta
    have hb₂_pos : 0 < b₂ := hb₁_pos.trans_le hb₁_le
    obtain ⟨C_v, hCv_pos, hCv⟩ := postMeanG_var_tsum_lower (d₂ := d₂) hβ hαtilde hd₁ hzeta
    let c_bias : ℝ := R ^ 2 * (1 + 1) ^ (-2 * α) / (b₂ + 1) ^ 2
    have hcb_pos : 0 < c_bias := by positivity
    let C : ℝ := min C_v c_bias
    refine ⟨C, lt_min hCv_pos hcb_pos, fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn ↦ ?_⟩
    have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
    have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
    have hX₂ : 1 ≤ X₂ := Real.one_le_rpow hN1 (by positivity)
    let k₀ : ℕ := Nat.floor X₂
    obtain ⟨_, _, hk₀_le, hX₂_lt, _⟩ := nat_floor_bounds_of_one_le hX₂
    let gStar : L2Unit := (R * ((k₀ + 1 : ℝ) ^ (-α))) • M.ψ k₀
    refine ⟨gStar, single_mode_sobolev_mem hR.le k₀, ?_⟩
    have hvar := hCv M hαt hd₁_eq hd₂_eq hm hn
    have hmse := (postMeanG_summable_and_bounds (R := R) hm hn M hα.le
      (NNReal.summable_coe.mpr (hzeta.summable hβ))).2.1 gStar k₀
    rcases le_or_gt β α with hβα | hαβ
    · rw [min_eq_left hβα]
      have hbias_nn : 0 ≤ (((n : ℝ) * (M.tlam k₀ : ℝ) + 1) /
          ((n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) + (n : ℝ) * (M.tlam k₀ : ℝ) + 1)) ^ 2 *
          ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 := by positivity
      calc C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)))
          ≤ C_v * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ _ := hvar
        _ ≤ _ := by linarith only [hmse, hbias_nn]
    · rw [min_eq_right hαβ.le]
      have hN_zeta : (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) ≤ b₂ := by
        have h1 : (k₀ + 1 : ℝ) ^ (-1 - 2 * β) ≤ X₂ ^ (-1 - 2 * β) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hX₂_lt.le (by linarith)
        rw [rpow_one_div_rpow_neg_one_sub_two hN_pos hβ] at h1
        calc (n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ)
            ≤ (n : ℝ) * (m : ℝ) * (b₂ * ((k₀ + 1 : ℝ) ^ (-1 - 2 * β))) :=
              mul_le_mul_of_nonneg_left (hzeta_b k₀).2 (by positivity)
          _ ≤ (n : ℝ) * (m : ℝ) * (b₂ * ((n * m : ℕ) : ℝ)⁻¹) := by gcongr
          _ = b₂ := by rw [← hN_cast]; field_simp [hN_pos.ne']
      have hfrac_sq : (1 / (b₂ + 1)) ^ 2 ≤
          (((n : ℝ) * (M.tlam k₀ : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) + (n : ℝ) * (M.tlam k₀ : ℝ) + 1)) ^ 2 := by
        have ht_nn : 0 ≤ (n : ℝ) * (M.tlam k₀ : ℝ) :=
          mul_nonneg (Nat.cast_nonneg n) (M.tlam k₀).coe_nonneg
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hinner_ge := (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le zero_lt_one hN1 hβ
        (by simpa only [one_mul] using hk₀_le)).2
      have hbias_ge : c_bias * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
          (((n : ℝ) * (M.tlam k₀ : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) + (n : ℝ) * (M.tlam k₀ : ℝ) + 1)) ^ 2 *
            ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 := by
        rw [show c_bias * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) = (1 / (b₂ + 1)) ^ 2 *
            (R ^ 2 * (1 + 1) ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))) by
          rw [one_div, inv_pow]; dsimp only [c_bias]; ring]
        exact mul_le_mul hfrac_sq hinner_ge (by positivity) (by positivity)
      have hvar_m : C * (m : ℝ)⁻¹ ≤
          ∑' k : ℕ, (n : ℝ) * (m : ℝ) * (zeta k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2 :=
        (mul_le_mul (min_le_left _ _) (le_add_of_nonneg_right (by positivity))
          (by positivity) hCv_pos.le).trans hvar
      have hbias_m : C * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
          (((n : ℝ) * (M.tlam k₀ : ℝ) + 1) /
            ((n : ℝ) * (m : ℝ) * (zeta k₀ : ℝ) + (n : ℝ) * (M.tlam k₀ : ℝ) + 1)) ^ 2 *
            ⟪M.ψ k₀, gStar⟫_ℝ ^ 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hbias_ge
      rw [mul_add]; linarith only [hvar_m, hbias_m, hmse]
  · refine ⟨1, zero_lt_one, fun M _ hd₁_eq _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

/-- Supremum Sobolev-ball frequentist MSE lower bound for the population posterior mean estimator
`postMeanG` under misspecified prior decay `β > 0` (Theorem S.2, Section S.8). -/
theorem iSup_lowerBound_postMeanG_misspecified {α β R b₁ b₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (hαtilde : 0 < αtilde)
    {zeta : ℕ → ℝ≥0} (hzeta : IsPolyDecay zeta β b₁ b₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) ≤
        ⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖postMeanG M.ψ zeta M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
  obtain ⟨C, hC, hex⟩ := exists_lowerBound_postMeanG_misspecified hα hβ hR hαtilde hzeta
  refine ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn ↦ ?_⟩
  obtain ⟨g₀, hg₀, hLB⟩ := hex M hαt hd₁ hd₂ hm hn
  exact le_iSup_sobolevEllipsoid_of_exists
    (postMeanG_summable_and_bounds (R := R) hm hn M hα.le
      (NNReal.summable_coe.mpr (hzeta.summable hβ))).2.2 hg₀ hLB

/-! ### 3. Population projection thresholding rate under misspecification and counterexample
to the misprinted exponent denominator (Theorem S.4, Section S.11) -/

/-- Finite-witness Sobolev-ball frequentist MSE lower bound for the population projection
thresholding estimator `threshEstG` at threshold `K ≍ (n * m) ^ (1 / (1 + 2 * β))`
(Theorem S.4, Section S.11). -/
theorem exists_lowerBound_threshEstG_misspecified {α β R a₁ a₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂)
    (_hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ {K : ℕ},
        a₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) ≤ (K : ℝ) →
        (K : ℝ) ≤ a₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) →
        ∃ gStar ∈ M.ψ.sobolevEllipsoid α R,
          C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) ≤
            ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P := by
  by_cases hd₁ : 0 < d₁
  · have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁ ha₂
    let c_zero : ℝ := R ^ 2 / 2
    let c_var : ℝ := min (d₁ / 2) (a₁ / 2)
    let c_bias : ℝ := R ^ 2 * (a₂ + 1) ^ (-2 * α)
    let C : ℝ := min c_zero (min c_var c_bias)
    refine ⟨C, lt_min (by positivity)
      (lt_min (lt_min (half_pos hd₁) (half_pos ha₁)) (by positivity)),
      fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn {K} hK_lo hK_hi ↦ ?_⟩
    have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
      simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
    obtain ⟨_, _, htlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp htlam
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
    have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    let gStar : L2Unit := (R * ((K + 1 : ℝ) ^ (-α))) • M.ψ K
    have hgStar : gStar ∈ M.ψ.sobolevEllipsoid α R := single_mode_sobolev_mem hR.le K
    refine ⟨gStar, hgStar, ?_⟩
    rw [(threshEstG_mse M hm hn K gStar).2]
    have htail_ge : R ^ 2 * ((K + 1 : ℝ) ^ (-2 * α)) ≤ ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := by
      have hsum_g := (summable_nat_add_iff K).mpr
        (tsum_inner_sq_le_sq_of_mem_sobolevEllipsoid hα.le hgStar).1
      have h0 := hsum_g.le_tsum 0 fun _ _ ↦ sq_nonneg _
      rw [zero_add, (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le ha₂_pos hN1 hβ hK_hi).1]
        at h0
      exact h0
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have hm_inv_le1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have hN_pow_le1 : ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) ≤ 1 := by
        have hexp : -(2 * min β α) / (1 + 2 * β) ≤ 0 := by
          have : 0 ≤ 2 * min β α := by have := lt_min hβ hα; linarith
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp
      calc C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)))
          ≤ c_zero * 2 :=
            mul_le_mul (min_le_left _ _) (by linarith only [hm_inv_le1, hN_pow_le1])
              (by positivity) (by positivity)
        _ = R ^ 2 * ((0 + 1 : ℝ) ^ (-2 * α)) := by dsimp [c_zero]; norm_num
        _ ≤ _ := by
            simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, zero_add] at htail_ge ⊢
            exact htail_ge
    · have hvar_m : d₁ * (m : ℝ)⁻¹ ≤
          ∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := by
        have h0_le := Finset.single_le_sum
          (f := fun k ↦ ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr hK_pos)
        have ht0 := (htlam_b 0).1
        simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at ht0
        calc d₁ * (m : ℝ)⁻¹ = (d₁ + 0) / (m : ℝ) := by ring
          _ ≤ ((M.tlam 0 : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [inv_nonneg.mpr hn_pos.le]) hm_pos.le
          _ ≤ _ := h0_le
      have hvar_N : a₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
          ∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := by
        have hsum_ge : (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ ≤
            ∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := by
          have hpt : ∀ k ∈ Finset.range K,
              ((n * m : ℕ) : ℝ)⁻¹ ≤ ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := fun k _ ↦ by
            calc ((n * m : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ * (m : ℝ)⁻¹ := by rw [hN_cast, mul_inv]
              _ ≤ ((M.tlam k : ℝ) + (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
                  gcongr; linarith [(M.tlam k).coe_nonneg]
              _ = ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) := (div_eq_mul_inv _ _).symm
          simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
            Finset.sum_le_sum hpt
        calc a₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
            = (a₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) * ((n * m : ℕ) : ℝ)⁻¹ := by
              rw [mul_assoc, rpow_one_div_mul_inv_gen hN_pos hβ]
          _ ≤ (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hK_lo (by positivity)
          _ ≤ _ := hsum_ge
      have hbias_N : c_bias * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
          ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := by
        have h1 := (single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le ha₂_pos hN1 hβ hK_hi).2
        rw [(single_mode_inner_sq_and_lower (ψ := M.ψ) hα hR.le ha₂_pos hN1 hβ hK_hi).1] at h1
        exact h1.trans htail_ge
      have hm_part : C * (m : ℝ)⁻¹ ≤
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) := by
        calc C * (m : ℝ)⁻¹ ≤ (d₁ / 2) * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right
                ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
                (by positivity)
          _ = (1 / 2 : ℝ) * (d₁ * (m : ℝ)⁻¹) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hvar_m (by norm_num)
      have hN_part : C * ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) ≤
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) +
            ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := by
        have htail_nn : 0 ≤ ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
        have hvar_nn : 0 ≤ ∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        rcases le_or_gt β α with hβα | hαβ
        · rw [min_eq_left hβα]
          calc C * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))
              ≤ (a₁ / 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) :=
                mul_le_mul_of_nonneg_right
                  ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
                  (by positivity)
            _ = (1 / 2 : ℝ) * (a₁ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β))) := by ring
            _ ≤ (1 / 2 : ℝ) * (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hvar_N (by norm_num)
            _ ≤ _ := le_add_of_nonneg_right htail_nn
        · rw [min_eq_right hαβ.le]
          calc C * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))
              ≤ c_bias * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) :=
                mul_le_mul_of_nonneg_right
                  ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
            _ ≤ ∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2 := hbias_N
            _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by norm_num) hvar_nn)
      rw [mul_add]; linarith only [hm_part, hN_part]
  · refine ⟨1, zero_lt_one, fun M _ hd₁_eq _ _ _ _ _ _ ↦ ?_⟩
    exact absurd (hd₁_eq ▸ ((isPolyDecay_iff _ _ _ _).mp M.htlam).1) hd₁

/-- Two-sided Sobolev-ball frequentist MSE convergence rate for the population projection
thresholding estimator `threshEstG` at threshold `K ≍ (n * m) ^ (1 / (1 + 2 * β))` with the
repaired exponent denominator `1 + 2 * β` (Theorem S.4, Section S.11, `proofs_v5.tex:882`). -/
theorem misspecified_threshEstG_rate {α β R a₁ a₂ αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hR : 0 < R) (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂)
    (hαtilde : 0 < αtilde) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ {K : ℕ},
        a₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) ≤ (K : ℝ) →
        (K : ℝ) ≤ a₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) →
        C₁ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) ≤
          (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ∧
          (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
            ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
          C₂ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) := by
  obtain ⟨C₁, hC₁, hlo⟩ := exists_lowerBound_threshEstG_misspecified hα hβ hR ha₁ ha₂ hαtilde
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁ ha₂
  let D : ℝ := max 1 d₂
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d₂)
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := by
    simpa only [show -(1 + 2 * αtilde) = -1 - 2 * αtilde by ring] using
      Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde)
  let C_t : ℝ := D * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)))
  have hCt_nn : 0 ≤ C_t := mul_nonneg hD_pos.le (tsum_nonneg fun _ ↦ by positivity)
  let C₂ : ℝ := C_t + a₂ + a₁ ^ (-2 * α) * R ^ 2 + 1
  refine ⟨C₁, hC₁, C₂, by positivity,
    fun {m n Ω _ P} M hαt hd₁_eq hd₂_eq hm hn {K} hK_lo hK_hi ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁_eq, hd₂_eq] using M.htlam
  obtain ⟨_, _, htlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp htlam
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hup_pt : ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
      ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
        C₂ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))) := by
    intro gStar hgStar
    rw [(threshEstG_mse M hm hn K gStar).2]
    have hvar_split : (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) =
        (m : ℝ)⁻¹ * (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) +
          (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
      have hterm : ∀ k ∈ Finset.range K,
          ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) =
            (m : ℝ)⁻¹ * (M.tlam k : ℝ) + ((n * m : ℕ) : ℝ)⁻¹ := fun k _ ↦ by
        rw [hN_cast, mul_inv]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_t : (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) ≤ C_t := by
      have hpt : ∀ k : ℕ, (M.tlam k : ℝ) ≤ D * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) := fun k ↦
        (htlam_b k).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity))
      calc (∑ k ∈ Finset.range K, (M.tlam k : ℝ))
          ≤ ∑' k : ℕ, (M.tlam k : ℝ) :=
            M.summable_tlam.sum_le_tsum (Finset.range K) fun _ _ ↦ (M.tlam _).coe_nonneg
        _ ≤ ∑' k : ℕ, D * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
            M.summable_tlam.tsum_le_tsum hpt (hsum_rpow.mul_left D)
        _ = C_t := tsum_mul_left
    have hK_term : (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ ≤
        a₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) := by
      calc (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹
          ≤ (a₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) * ((n * m : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hK_hi (by positivity)
        _ = a₂ * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
        _ = a₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) := by
            rw [rpow_one_div_mul_inv_gen hN_pos hβ]
    have htail := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar K).2
    have hK1_ge : a₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β)) ≤ (K + 1 : ℝ) := by linarith
    have hpow_le : (K + 1 : ℝ) ^ (-2 * α) ≤
        a₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by
      calc (K + 1 : ℝ) ^ (-2 * α)
          ≤ (a₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) ^ (-2 * α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hK1_ge (by linarith)
        _ = a₁ ^ (-2 * α) * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))) ^ (-2 * α) :=
            Real.mul_rpow ha₁.le (by positivity)
        _ = a₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by
            rw [rpow_one_div_rpow_neg_two_gen hN_pos hβ]
    have hbias_bound : (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) ≤
        (a₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by
      calc (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2)
          ≤ ((K + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := htail
        _ ≤ (a₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))) * R ^ 2 :=
            mul_le_mul_of_nonneg_right hpow_le (sq_nonneg R)
        _ = (a₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) := by ring
    have hpow_β_le : ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤
        ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (div_le_div_of_nonneg_right (by linarith [min_le_left β α]) (by positivity))
    have hpow_α_le : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
        ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (div_le_div_of_nonneg_right (by linarith [min_le_right β α]) (by positivity))
    rw [hvar_split]
    let R_sum : ℝ := (m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β))
    have hm_inv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    have hmin_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * β)) := by positivity
    have h1 : (m : ℝ)⁻¹ * (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) ≤ C_t * R_sum := by
      calc (m : ℝ)⁻¹ * (∑ k ∈ Finset.range K, (M.tlam k : ℝ))
          ≤ C_t * (m : ℝ)⁻¹ := by
            simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum_t hm_inv_nn
        _ ≤ C_t * R_sum := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmin_nn) hCt_nn
    have h2 : a₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * β) / (1 + 2 * β)) ≤ a₂ * R_sum :=
      mul_le_mul_of_nonneg_left (hpow_β_le.trans (le_add_of_nonneg_left hm_inv_nn)) ha₂_pos.le
    have h3 : (a₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) ≤
        (a₁ ^ (-2 * α) * R ^ 2) * R_sum :=
      mul_le_mul_of_nonneg_left (hpow_α_le.trans (le_add_of_nonneg_left hm_inv_nn)) (by positivity)
    have h4 : (0 : ℝ) ≤ 1 * R_sum := by positivity
    dsimp only [C₂]; rw [add_mul, add_mul, add_mul]; linarith only [h1, h2, h3, h4, hK_term,
      hbias_bound]
  obtain ⟨g₀, hg₀, hLB⟩ := hlo M hαt hd₁_eq hd₂_eq hm hn hK_lo hK_hi
  exact ⟨le_iSup_sobolevEllipsoid_of_exists hup_pt hg₀ hLB,
    iSup_sobolevEllipsoid_le_of_forall (by positivity) hup_pt⟩

private lemma wienerIntegralL2_comp_mp_ae {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    {proj : Ω₁ → Ω₂} (hmp : MeasurePreserving proj P₁ P₂)
    (hB₂ : IsPreBrownianReal B₂ P₂)
    (hB₁ : IsPreBrownianReal (fun t ω₁ ↦ B₂ t (proj ω₁)) P₁)
    (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    (hB₁.wienerIntegralL2 T f : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ hB₂.wienerIntegralL2 T f (proj ω₁) := by
  let C : Lp ℝ 2 P₂ →L[ℝ] Lp ℝ 2 P₁ :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) proj hmp).toContinuousLinearMap
  let L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ :=
    C.comp (hB₂.wienerIntegralL2 T).toContinuousLinearMap
  have hC_ae : ∀ g : Lp ℝ 2 P₂, (C g : Ω₁ → ℝ) =ᵐ[P₁] fun ω₁ ↦ g (proj ω₁) :=
    fun g ↦ Lp.coeFn_compMeasurePreserving g hmp
  have hL_eq : L = (hB₁.wienerIntegralL2 T).toContinuousLinearMap := by
    refine hB₁.eq_wienerIntegralL2_of_indicatorConstLp_Ioc T L fun a b hab ↦ ?_
    apply Lp.ext_iff.mpr
    have hstep : L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1) =
        C (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)) := by
      dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [hB₂.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab 1, one_smul]
    rw [hstep]
    filter_upwards [hC_ae (hB₂.toL2 (min b T) - hB₂.toL2 (min a T)),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_sub (hB₂.toL2 (min b T)) (hB₂.toL2 (min a T))),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min b T)),
      hmp.quasiMeasurePreserving.ae (hB₂.coeFn_toL2 (min a T)),
      Lp.coeFn_sub (hB₁.toL2 (min b T)) (hB₁.toL2 (min a T)),
      hB₁.coeFn_toL2 (min b T), hB₁.coeFn_toL2 (min a T)] with ω₁ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.sub_apply, h₆, h₇]
  have hfun := congr_arg (fun T_op : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 P₁ ↦ T_op f) hL_eq.symm
  dsimp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hfun
  rw [hfun]; exact hC_ae (hB₂.wienerIntegralL2 T f)

private lemma iIndepFun_ulift_down {Ω₀ ι : Type*} {β : ι → Type*} [MeasurableSpace Ω₀]
    [∀ i, MeasurableSpace (β i)] {P₀ : Measure Ω₀} {X : ∀ i, Ω₀ → β i}
    (hX : iIndepFun X P₀) :
    iIndepFun (fun i (ω : ULift Ω₀) ↦ X i ω.down)
      (Measure.map MeasurableEquiv.ulift.symm P₀) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s E hE
  let e : ULift Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  have hpre : (⋂ i ∈ s, (fun ω : ULift Ω₀ ↦ X i ω.down) ⁻¹' E i) =
      e ⁻¹' (⋂ i ∈ s, X i ⁻¹' E i) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iInter]; exact Iff.rfl
  have hpre_i : ∀ i, (fun ω : ULift Ω₀ ↦ X i ω.down) ⁻¹' E i = e ⁻¹' (X i ⁻¹' E i) := fun _ ↦ rfl
  have hcancel : ∀ S : Set Ω₀, e.symm ⁻¹' (e ⁻¹' S) = S := fun S ↦ by ext ω₀; rfl
  rw [hpre, MeasurableEquiv.map_apply e.symm, hcancel]
  refine (hX s hE).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [hpre_i, MeasurableEquiv.map_apply e.symm, hcancel]

private def uliftTwoLevelFreqSetup {m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} (M₀ : TwoLevelFreqSetup m Ω₀ P₀) :
    TwoLevelFreqSetup m (ULift Ω₀) (Measure.map MeasurableEquiv.ulift.symm P₀) :=
  let e : ULift Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  let P : Measure (ULift Ω₀) := Measure.map e.symm P₀
  have : IsProbabilityMeasure P₀ := M₀.isProbabilityMeasure
  have hprob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving e P P₀ :=
    ⟨e.measurable, by dsimp [P]; rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have hW : IsIndepBrownian (fun j t (ω : ULift Ω₀) ↦ M₀.W j t ω.down) P := by
    have hW₀ := M₀.hW
    rw [isIndepBrownian_iff] at hW₀ ⊢
    rcases hW₀ with ⟨hpre₀, hcont₀⟩
    rw [isIndepPreBrownian_iff] at hpre₀ ⊢
    rcases hpre₀ with ⟨_, hcoord₀, hind₀⟩
    exact ⟨⟨hprob, fun j ↦ ⟨fun I ↦ ((hcoord₀ j).hasLaw I).comp hmp.hasLaw⟩,
      iIndepFun_ulift_down (X := fun i ω₀ t ↦ M₀.W i t ω₀) hind₀⟩,
      fun j ↦ hmp.quasiMeasurePreserving.ae (hcont₀ j)⟩
  { ψ := M₀.ψ, tlam := M₀.tlam, αtilde := M₀.αtilde, d₁ := M₀.d₁, d₂ := M₀.d₂,
    hαtilde := M₀.hαtilde, htlam := M₀.htlam,
    W := fun j t ω ↦ M₀.W j t ω.down, hW := hW,
    ξ := fun j k ω ↦ M₀.ξ j k ω.down,
    hξ_law := fun j k ↦ (M₀.hξ_law j k).comp hmp.hasLaw,
    h_indep := (iIndepFun_ulift_down
      (X := Sum.elim (fun (p : Fin m × ℕ) ω₀ ↦ M₀.ξ p.1 p.2 ω₀)
        (fun (p : Fin m × ℕ) ω₀ ↦
          (M₀.hW.toIsIndepPreBrownian.coord p.1).wienerIntegralL2 1 (M₀.ψ p.2) ω₀))
      M₀.h_indep).congr (by
        rintro (p | p)
        · exact Filter.EventuallyEq.rfl
        · exact (wienerIntegralL2_comp_mp_ae hmp (M₀.hW.toIsIndepPreBrownian.coord p.1)
            (hW.toIsIndepPreBrownian.coord p.1) 1 (M₀.ψ p.2)).symm) }

/-- Explicit counterexample refuting the misprinted exponent denominator `1 + 2 * α` in Theorem S.4
(`proofs_v5.tex:846`): when `0 < α < β`, `R > 0`, and `K = ⌈(n * m) ^ (1 / (1 + 2 * β))⌉`, the
supremum Sobolev-ball MSE of `threshEstG` grows strictly faster than
`m⁻¹ + (n * m) ^ (-2 * min β α / (1 + 2 * α))` along `m = n ^ p` with
`p > 2 * α / (1 + 2 * (β - α))`. -/
theorem refute_thm_S4_misprinted_exponent {α β R αtilde d₁ d₂ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hR : 0 < R) (hαtilde : 0 < αtilde)
    (hd₁ : 0 < d₁) (hd₂ : d₁ ≤ d₂) :
    ¬ ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖threshEstG M.ψ (Nat.ceil (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))))
          (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
        C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * min β α) / (1 + 2 * α))) := by
  rintro ⟨C, hC_pos, hbad⟩
  have hβ : 0 < β := hα.trans hαβ
  obtain ⟨C₁, hC₁_pos, _, _, hrate⟩ :=
    misspecified_threshEstG_rate (a₁ := 1) (a₂ := 2) (d₁ := d₁) (d₂ := d₂)
      hα hβ hR zero_lt_one (by norm_num) hαtilde
  obtain ⟨ψ⟩ := nonempty_hilbertBasis_L2Unit
  let d₁_nn : ℝ≥0 := NNReal.mk d₁ hd₁.le
  let tlam : ℕ → ℝ≥0 := fun k ↦ d₁_nn * stdPolyDecay αtilde k
  have htlam : IsPolyDecay tlam αtilde d₁ d₂ := by
    rw [isPolyDecay_iff]; refine ⟨hd₁, hd₂, fun k ↦ ?_⟩
    have hcoe : (tlam k : ℝ) = d₁ * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) := by
      dsimp only [tlam, d₁_nn]; rw [NNReal.coe_mul, NNReal.coe_mk, coe_stdPolyDecay]
    rw [hcoe]; exact ⟨le_rfl, mul_le_mul_of_nonneg_right hd₂ (by positivity)⟩
  let q : ℝ := (2 * α) / (1 + 2 * (β - α))
  let p : ℕ := Nat.floor q + 1
  have hq_lt_p : q < (p : ℝ) := by
    have := Nat.lt_floor_add_one q; dsimp [p]; push_cast; linarith
  let e_true : ℝ := ((p : ℝ) + 1) * (2 * α / (1 + 2 * β))
  let e_mis : ℝ := ((p : ℝ) + 1) * (2 * α / (1 + 2 * α))
  have he_lt_p : e_true < (p : ℝ) := by
    dsimp [e_true]; have h12b : 0 < 1 + 2 * β := by linarith
    have hdiff : 0 < 1 + 2 * (β - α) := by linarith
    have hq_bound : (2 * α) / (1 + 2 * (β - α)) < (p : ℝ) := hq_lt_p
    rw [div_lt_iff₀ hdiff] at hq_bound; rw [mul_div_assoc', div_lt_iff₀ h12b]; nlinarith
  have he_lt_mis : e_true < e_mis := by
    dsimp [e_true, e_mis]
    refine mul_lt_mul_of_pos_left ?_ (by positivity : (0 : ℝ) < (p : ℝ) + 1)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  let Δ₁ : ℝ := (p : ℝ) - e_true
  let Δ₂ : ℝ := e_mis - e_true
  have hΔ₁ : 0 < Δ₁ := sub_pos.mpr he_lt_p
  have hΔ₂ : 0 < Δ₂ := sub_pos.mpr he_lt_mis
  let B : ℝ := (2 * C) / C₁ + 1
  have hB_pos : 0 < B := by positivity
  let n : ℕ := max 2 (max (Nat.ceil (B ^ (1 / Δ₁)) + 1) (Nat.ceil (B ^ (1 / Δ₂)) + 1))
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let m : ℕ := n ^ p
  have hm1 : 1 ≤ m := Nat.one_le_pow p n hn1
  obtain ⟨M₀⟩ := exists_canonical_twoLevelFreqSetup m ψ hαtilde htlam
  let M := uliftTwoLevelFreqSetup
    { ψ := M₀.ψ, tlam := tlam, αtilde := αtilde, d₁ := d₁, d₂ := d₂,
      hαtilde := hαtilde, htlam := htlam, W := M₀.W, hW := M₀.hW,
      ξ := M₀.ξ, hξ_law := M₀.hξ_law, h_indep := M₀.h_indep }
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn1 hm1
  let X : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * β))
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 (by positivity)
  have hK_lo : 1 * X ≤ ((Nat.ceil X : ℕ) : ℝ) := by rw [one_mul]; exact Nat.le_ceil X
  have hK_hi : ((Nat.ceil X : ℕ) : ℝ) ≤ 2 * X :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hX1)).le.trans (by linarith)
  have hlo_K := (hrate M rfl rfl rfl hm1 hn1 hK_lo hK_hi).1
  have hhi_K := hbad M rfl rfl rfl hm1 hn1
  rw [min_eq_right hαβ.le] at hlo_K hhi_K
  have hN_eq : ((n * m : ℕ) : ℝ) = (n : ℝ) ^ ((p : ℝ) + 1) := by
    have : n * m = n ^ (p + 1) := by dsimp [m]; ring
    rw [this, Nat.cast_pow, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have hinv_le : ∀ {e Δ : ℝ}, 0 < Δ → (Nat.ceil (B ^ (1 / Δ)) : ℝ) + 1 ≤ (n : ℝ) →
      (n : ℝ) ^ (-(e + Δ)) ≤ B⁻¹ * (n : ℝ) ^ (-e) := fun {e Δ} hΔ hn_ceil ↦ by
    have hn_ge : B ^ (1 / Δ) ≤ (n : ℝ) := by linarith [Nat.le_ceil (B ^ (1 / Δ))]
    have hpow := Real.rpow_le_rpow (by positivity) hn_ge hΔ.le
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hΔ.ne', Real.rpow_one] at hpow
    have hsplit : (n : ℝ) ^ (-(e + Δ)) = (n : ℝ) ^ (-Δ) * (n : ℝ) ^ (-e) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.rpow_neg hn_pos.le]; exact inv_anti₀ hB_pos hpow
  have hm_inv_lt : (m : ℝ)⁻¹ ≤ B⁻¹ * (n : ℝ) ^ (-e_true) := by
    have hm_eq : (m : ℝ) = (n : ℝ) ^ (p : ℝ) := by dsimp [m]; rw [Nat.cast_pow, Real.rpow_natCast]
    rw [hm_eq, ← Real.rpow_neg hn_pos.le,
      show -(p : ℝ) = -(e_true + Δ₁) by dsimp [Δ₁]; ring]
    exact hinv_le hΔ₁ (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
  have hmis_lt : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤ B⁻¹ * (n : ℝ) ^ (-e_true) := by
    have hmis_eq : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) = (n : ℝ) ^ (-(e_true + Δ₂)) := by
      rw [hN_eq, ← Real.rpow_mul hn_pos.le]; congr 1; dsimp [Δ₂, e_mis]; ring
    rw [hmis_eq]
    exact hinv_le hΔ₂ (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  have hcomb : C₁ * (n : ℝ) ^ (-e_true) ≤ (2 * C * B⁻¹) * (n : ℝ) ^ (-e_true) := by
    have htrue_eq : ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β)) = (n : ℝ) ^ (-e_true) := by
      rw [hN_eq, ← Real.rpow_mul hn_pos.le]; congr 1; dsimp [e_true]; ring
    calc C₁ * (n : ℝ) ^ (-e_true)
        ≤ C₁ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * β))) := by
          rw [htrue_eq]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC₁_pos.le
      _ ≤ _ := hlo_K
      _ ≤ C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := hhi_K
      _ ≤ C * (B⁻¹ * (n : ℝ) ^ (-e_true) + B⁻¹ * (n : ℝ) ^ (-e_true)) :=
          mul_le_mul_of_nonneg_left (add_le_add hm_inv_lt hmis_lt) hC_pos.le
      _ = (2 * C * B⁻¹) * (n : ℝ) ^ (-e_true) := by ring
  have hcoeff : C₁ ≤ 2 * C * B⁻¹ := le_of_mul_le_mul_right hcomb (by positivity)
  rw [le_mul_inv_iff₀ hB_pos] at hcoeff
  dsimp [B] at hcoeff
  rw [mul_add, mul_div_cancel₀ _ hC₁_pos.ne', mul_one] at hcoeff
  linarith

end Papers.arxiv_2310_02968
