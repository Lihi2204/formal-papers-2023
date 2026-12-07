module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.LocalSpatialTaylor

/-!
# Local Flow Taylor Wrappers and Taylor-Polynomial Splittings (`th:main_loc`)

Provides index-set alignment helpers (`sum_range_filter_eq_loc`, `sum_piFinset_filter_eq_Iic_loc`),
ceiling-decomposed local flow Taylor remainder bounds (`abs_sub_taylorYB_of_pos_loc`,
`abs_sub_taylorZB_of_pos_loc`), homogeneous monomial bounds (`multiPow_rpow_le_loc`,
`step2_monomial_rpow_le_loc`), and coordinate-wise splittings of `intrinsicTaylorPolyB` at the
intermediate points `z₂`, `z₁`, and `z₀` for Section 5 of `arXiv:2309.16350v2` under standard
Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5 (`th:main_loc`): `abs_sub_taylorYB_of_pos_loc`, `abs_sub_taylorZB_of_pos_loc`,
    `intrinsicTaylorPolyB_eq_spatial_at`, `intrinsicTaylorPolyB_eq_spatial_vel_at`,
    `intrinsicTaylorPolyB_eq_full_split`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Index-Set Alignment and Ceiling-Decomposed Flow Taylor Bounds -/

theorem ceil_decomp_loc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 ∧
      0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ∧
      a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b ∧
      b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) + (a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ)) = a := by
  have hceil_pos : 1 ≤ Nat.ceil (a / b) := Nat.ceil_pos.mpr (div_pos ha hb)
  have hceil_eq : Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 := by omega
  have h0 : 0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hb).mp
      (Nat.lt_ceil.mp (by omega : Nat.ceil (a / b) - 1 < Nat.ceil (a / b)))
    linarith
  have hle : a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b := by
    have h2 := (div_le_iff₀ hb).mp (hceil_eq ▸ Nat.le_ceil (a / b))
    push_cast at h2; linarith
  exact ⟨hceil_eq, h0, hle, by ring⟩

private lemma mul_lt_iff_le_ceil_pred_loc {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (k : ℕ) :
    c * (k : ℝ) < a ↔ k ≤ Nat.ceil (a / c) - 1 := by
  have hpos : 1 ≤ Nat.ceil (a / c) := Nat.ceil_pos.mpr (div_pos ha hc)
  constructor
  · intro hk
    have hlt : k < Nat.ceil (a / c) := by
      by_contra hle; push Not at hle
      have : a / c ≤ (Nat.ceil (a / c) : ℝ) := Nat.le_ceil (a / c)
      have : (Nat.ceil (a / c) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
      have : (k : ℝ) < a / c := (lt_div_iff₀' hc).mpr hk
      linarith
    omega
  · intro hk
    have hlt : (k : ℝ) < a / c := Nat.lt_ceil.mp (by omega)
    exact (lt_div_iff₀' hc).mp hlt

/-- Aligns a `range (⌊b/θ⌋ + 1)`-sum filtered by `θ * k < a` with `range (⌈a/θ⌉ - 1 + 1)`. -/
theorem sum_range_filter_eq_loc {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hab : a ≤ b)
    (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (Nat.floor (b / θ) + 1), (if θ * (k : ℝ) < a then g k else 0) =
      ∑ k ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1), g k := by
  have hpos : 1 ≤ Nat.ceil (a / θ) := Nat.ceil_pos.mpr (div_pos ha hθ)
  have hceil_eq : (Nat.ceil (a / θ) - 1) + 1 = Nat.ceil (a / θ) := by omega
  rw [← Finset.sum_filter, hceil_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ⟨_, hk⟩; exact Nat.lt_of_le_of_lt ((mul_lt_iff_le_ceil_pred_loc hθ ha k).mp hk) (by omega)
  · intro hk
    have hlt : θ * (k : ℝ) < a := (mul_lt_iff_le_ceil_pred_loc hθ ha k).mpr (by omega)
    have hkb : (k : ℝ) < b / θ := (lt_div_iff₀' hθ).mpr (hlt.trans_le hab)
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hkb.le), hlt⟩

/-- Aligns a `piFinset`-sum filtered by `c * |β| < a` with the multi-index `Iic` box. -/
theorem sum_piFinset_filter_eq_Iic_loc {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b)
    (g : (Fin d → ℕ) → ℝ) :
    ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (b / c) + 1)),
        (if c * (multiNorm β : ℝ) < a then g β else 0) =
      ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (a / c) - 1)).filter
          (fun β ↦ multiNorm β ≤ Nat.ceil (a / c) - 1), g β := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext β; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_Iic]
  constructor
  · intro ⟨_, hβ⟩
    have hmn : multiNorm β ≤ Nat.ceil (a / c) - 1 :=
      (mul_lt_iff_le_ceil_pred_loc hc ha (multiNorm β)).mp hβ
    refine ⟨fun i ↦ ?_, hmn⟩
    have hi : β i ≤ multiNorm β := by
      rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact hi.trans hmn
  · intro ⟨_, hβ⟩
    have hlt : c * (multiNorm β : ℝ) < a := (mul_lt_iff_le_ceil_pred_loc hc ha (multiNorm β)).mpr hβ
    refine ⟨fun i ↦ ?_, hlt⟩
    have hi : (β i : ℝ) ≤ (multiNorm β : ℝ) := by
      exact_mod_cast (by
        rw [multiNorm_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hkb : (β i : ℝ) < b / c := (lt_div_iff₀' hc).mpr (by
      have : c * (β i : ℝ) ≤ c * (multiNorm β : ℝ) := mul_le_mul_of_nonneg_left hi hc.le
      linarith)
    exact Nat.lt_succ_of_le (Nat.le_floor hkb.le)

/-- Constant-independent local drift Taylor remainder bound for any positive exponent `a > 0`. -/
theorem abs_sub_taylorYB_of_pos_loc {B : BlockDrift d}
    {Ω K₂ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₂ : IsCompact K₂)
    (hK₂ne : K₂.Nonempty) (hK₂Ω : K₂ ⊆ Ω) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ C > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a u →
      ∀ {z : KolmogorovGroup B.toCLM}, z ∈ K₂ → ∀ {τ : ℝ}, |τ| < domainExitRadius B Ω K₂ →
        |u (expYB B τ z) -
            ∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
              (τ ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z| ≤
          C * localIntrinsicHolderSeminorm B Ω K₂ θ a u * |τ| ^ (a / θ) := by
  obtain ⟨_, hγ0, hγθ, ha_eq⟩ := ceil_decomp_loc ha hθ
  set n := Nat.ceil (a / θ) - 1
  set γ := a - θ * (n : ℝ)
  have hexp : (n : ℝ) + γ / θ = a / θ := by
    have : θ * ((n : ℝ) + γ / θ) = a := by field_simp [hθ.ne']; linarith [ha_eq]
    rw [← this, mul_div_cancel_left₀ _ hθ.ne']
  refine ⟨1 / (n.factorial : ℝ), by positivity, fun {u} hu z hz τ hτ ↦ ?_⟩
  have h := abs_sub_taylorYB_le hΩ hK₂ hK₂ne hK₂Ω hθ hγ0 hγθ n (ha_eq.symm ▸ hu) hz hτ
  simpa only [ha_eq, hexp] using h

/-- Constant-independent local velocity Taylor remainder bound for any positive exponent
`a > 0`. -/
theorem abs_sub_taylorZB_of_pos_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₂ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₂ : IsCompact K₂)
    (hK₂ne : K₂.Nonempty) (hK₂Ω : K₂ ⊆ Ω) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ C > 0, ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a u →
      ∀ {z : KolmogorovGroup B.toCLM}, z ∈ K₂ → ∀ h : VecSpace d,
        (∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ d,
          (⟨z.t, (z.ξ.1, z.ξ.2 + s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
            (h.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₂) →
        ‖h‖ < domainExitRadius B Ω K₂ →
        |u ⟨z.t, (z.ξ.1, z.ξ.2 + h)⟩ -
            ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil a - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil a - 1),
              (partialVB B β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
          C * localIntrinsicHolderSeminorm B Ω K₂ θ a u * ‖h‖ ^ a := by
  obtain ⟨_, hγ0, hγ1, ha_eq⟩ := ceil_decomp_loc ha zero_lt_one
  set n := Nat.ceil (a / 1) - 1
  set γ := a - 1 * (n : ℝ)
  have ha_ng : (n : ℝ) + γ = a := by simp only [one_mul, γ]; linarith [ha_eq]
  have hn_eq : n = Nat.ceil a - 1 := by simp [n]
  let C : ℝ := ((Real.sqrt d) ^ a + 1) / (n.factorial : ℝ)
  refine ⟨C, by positivity, fun {u} hu z hz h hmemK hh ↦ ?_⟩
  have h1 := abs_sub_taylorZB_le hB hΩ hK₂ hK₂ne hK₂Ω hθ hγ0 hγ1 n
    (ha_ng.symm ▸ hu) hz h hmemK hh
  simpa only [← hn_eq, ha_ng] using h1

/-- Homogeneous degree bound `|h^γ| * y^(α - p|γ|) ≤ R^α`. -/
theorem multiPow_rpow_le_loc {h : VecSpace d} {R p α : ℝ} (hα : 0 < α)
    (hh : ‖h‖ ≤ R ^ p) (γ : Fin d → ℕ) (hrem : 0 < α - p * (multiNorm γ : ℝ))
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ R) :
    |multiPow h γ| * y ^ (α - p * (multiNorm γ : ℝ)) ≤ R ^ α := by
  have hR : 0 ≤ R := hy0.trans hy
  by_cases hR0 : R = 0
  · subst hR0; rw [le_antisymm hy hy0, Real.zero_rpow hrem.ne', mul_zero, Real.zero_rpow hα.ne']
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hpow_le : ‖h‖ ^ multiNorm γ ≤ R ^ (p * (multiNorm γ : ℝ)) := by
      calc ‖h‖ ^ multiNorm γ
        _ ≤ (R ^ p) ^ multiNorm γ := pow_le_pow_left₀ (norm_nonneg h) hh _
        _ = R ^ (p * (multiNorm γ : ℝ)) := by
          rw [← Real.rpow_natCast (R ^ p), ← Real.rpow_mul hR]
    calc |multiPow h γ| * y ^ (α - p * (multiNorm γ : ℝ))
      _ ≤ ‖h‖ ^ multiNorm γ * R ^ (α - p * (multiNorm γ : ℝ)) :=
        mul_le_mul (abs_multiPow_le h γ) (Real.rpow_le_rpow hy0 hy hrem.le)
          (Real.rpow_nonneg hy0 _) (pow_nonneg (norm_nonneg h) _)
      _ ≤ R ^ (p * (multiNorm γ : ℝ)) * R ^ (α - p * (multiNorm γ : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hR _)
      _ = R ^ α := by rw [← Real.rpow_add hR_pos]; congr 1; ring

/-- Mixed homogeneous monomial bound `|hx^γ| * |hv^β| * |τ|^((α - (1+θ)|γ| - |β|)/θ) ≤ R^α`. -/
theorem step2_monomial_rpow_le_loc {hx hv : VecSpace d} {θ R τ α : ℝ} (hθ : 0 < θ)
    (hα : 0 < α) (hR : 0 ≤ R) (hhx : ‖hx‖ ≤ R ^ (1 + θ)) (hhv : ‖hv‖ ≤ R) (hτ : |τ| ≤ R ^ θ)
    (γ β : Fin d → ℕ) (hrem : 0 < α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ)) :
    |multiPow hx γ| * |multiPow hv β| * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
        (multiNorm β : ℝ)) / θ) ≤ R ^ α := by
  by_cases hR0 : R = 0
  · subst hR0
    have hτ0 : τ = 0 := by rw [Real.zero_rpow hθ.ne'] at hτ; exact abs_nonpos_iff.mp hτ
    rw [hτ0, abs_zero, Real.zero_rpow (div_pos hrem hθ).ne', mul_zero, Real.zero_rpow hα.ne']
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hx_le : |multiPow hx γ| ≤ R ^ ((1 + θ) * (multiNorm γ : ℝ)) :=
      (abs_multiPow_le hx γ).trans ((pow_le_pow_left₀ (norm_nonneg hx) hhx _).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hR]))
    have hv_le : |multiPow hv β| ≤ R ^ (multiNorm β : ℝ) :=
      (abs_multiPow_le hv β).trans ((pow_le_pow_left₀ (norm_nonneg hv) hhv _).trans_eq
        (Real.rpow_natCast R _).symm)
    have hτ_le : |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ)) / θ) ≤
        R ^ (α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ)) := by
      refine (Real.rpow_le_rpow (abs_nonneg τ) hτ (div_pos hrem hθ).le).trans_eq ?_
      rw [← Real.rpow_mul hR, mul_div_cancel₀ _ hθ.ne']
    calc |multiPow hx γ| * |multiPow hv β| * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
          (multiNorm β : ℝ)) / θ)
      _ ≤ (R ^ ((1 + θ) * (multiNorm γ : ℝ)) * R ^ (multiNorm β : ℝ)) *
            R ^ (α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ)) :=
        mul_le_mul (mul_le_mul hx_le hv_le (abs_nonneg _) (Real.rpow_nonneg hR _))
          hτ_le (Real.rpow_nonneg (abs_nonneg τ) _)
          (mul_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hR _))
      _ = R ^ α := by rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring

/-! ### 2. Coordinate-Wise Splittings of `intrinsicTaylorPolyB` -/

/-- When `(z₂⁻¹ * z).t = 0` and `(z₂⁻¹ * z).ξ = (hx, 0)`, `intrinsicTaylorPolyB B θ α u z₂ z`
collapses to the pure spatial Taylor polynomial. -/
theorem intrinsicTaylorPolyB_eq_spatial_at {B : BlockDrift d} {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) {z₂ z : KolmogorovGroup B.toCLM} {hx : VecSpace d}
    (ht : (z₂⁻¹ * z).t = 0) (hξ : (z₂⁻¹ * z).ξ = (hx, 0)) :
    intrinsicTaylorPolyB B θ α u z₂ z =
      ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α / (1 + θ)) - 1)).filter
          (fun γ ↦ multiNorm γ ≤ Nat.ceil (α / (1 + θ)) - 1),
        (partialXB B γ u z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ := by
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1))
  rw [intrinsicTaylorPolyB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
  have h0_k : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1), k ≠ 0 →
      (∑ γ ∈ SX, ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
        if homDeg θ k γ β < α then
          (mixedDerivB B k γ β u z₂ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
            (multiFactorial β : ℝ))) * (z₂⁻¹ * z).t ^ k *
            multiPow (z₂⁻¹ * z).ξ.1 γ * multiPow (z₂⁻¹ * z).ξ.2 β
        else 0) = 0 := fun k _ hk ↦
    Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun β _ ↦ by
      split_ifs <;> simp [ht, zero_pow hk]
  rw [Finset.sum_eq_single 0 (fun k hk hkne ↦ h0_k k hk hkne)
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)]
  rw [← sum_piFinset_filter_eq_Iic_loc (by linarith : 0 < 1 + θ) hα le_rfl]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h0_β : ∀ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
      β ≠ 0 →
      (if homDeg θ 0 γ β < α then
        (mixedDerivB B 0 γ β u z₂ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
          (multiFactorial β : ℝ))) * (z₂⁻¹ * z).t ^ 0 *
          multiPow (z₂⁻¹ * z).ξ.1 γ * multiPow (z₂⁻¹ * z).ξ.2 β
      else 0) = 0 := fun β _ hβ ↦ by
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by by_contra ha; push Not at ha; exact hβ (funext ha)
    have hmp : multiPow (z₂⁻¹ * z).ξ.2 β = 0 := by
      rw [hξ, multiPow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hmp]; split_ifs <;> ring
  have h0_mem : (0 : Fin d → ℕ) ∈
      Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
  rw [Finset.sum_eq_single 0 (fun β hβ hne ↦ h0_β β hβ hne) (fun hm ↦ absurd h0_mem hm)]
  have hpow0 : multiPow (z₂⁻¹ * z).ξ.2 0 = 1 := by simp [multiPow_apply]
  have hfac0 : (multiFactorial (0 : Fin d → ℕ) : ℝ) = 1 := by simp [multiFactorial_apply]
  have hdeg : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
    simp [homDeg_apply, multiNorm_apply]
  have hmd0 : mixedDerivB B 0 γ 0 u = partialXB B γ u := by
    ext q; simp [mixedDerivB_apply, partialVB_zero_idx]
  rw [hdeg, hmd0, hpow0, hfac0, hξ, ht]
  split_ifs
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
  · rfl

/-- When `(z₁⁻¹ * z).t = 0` and `(z₁⁻¹ * z).ξ = (hx, hv)`, `intrinsicTaylorPolyB B θ α u z₁ z`
splits into iterated velocity polynomials in `hv` indexed by `γ`. -/
theorem intrinsicTaylorPolyB_eq_spatial_vel_at {B : BlockDrift d} {θ α : ℝ} (hθ : 0 < θ)
    (hα : 0 < α) (u : KolmogorovGroup B.toCLM → ℝ) {z₁ z : KolmogorovGroup B.toCLM}
    {hx hv : VecSpace d} (ht : (z₁⁻¹ * z).t = 0) (hξ : (z₁⁻¹ * z).ξ = (hx, hv)) :
    intrinsicTaylorPolyB B θ α u z₁ z =
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1)),
        if (1 + θ) * (multiNorm γ : ℝ) < α then
          (multiPow hx γ / (multiFactorial γ : ℝ)) *
            ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
              (partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) * multiPow hv β
        else 0 := by
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1))
  rw [intrinsicTaylorPolyB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
  have h0_k : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1), k ≠ 0 →
      (∑ γ ∈ SX, ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
        if homDeg θ k γ β < α then
          (mixedDerivB B k γ β u z₁ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
            (multiFactorial β : ℝ))) * (z₁⁻¹ * z).t ^ k *
            multiPow (z₁⁻¹ * z).ξ.1 γ * multiPow (z₁⁻¹ * z).ξ.2 β
        else 0) = 0 := fun k _ hk ↦
    Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun β _ ↦ by
      split_ifs <;> simp [ht, zero_pow hk]
  rw [Finset.sum_eq_single 0 (fun k hk hkne ↦ h0_k k hk hkne)
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
  · have hα_le : α - (1 + θ) * (multiNorm γ : ℝ) ≤ α := by
      have : 0 ≤ (1 + θ) * (multiNorm γ : ℝ) := by positivity
      linarith
    have hbody :
        (∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
          if homDeg θ 0 γ β < α then
            (mixedDerivB B 0 γ β u z₁ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z₁⁻¹ * z).t ^ 0 *
              multiPow (z₁⁻¹ * z).ξ.1 γ * multiPow (z₁⁻¹ * z).ξ.2 β
          else 0) =
        ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / 1) + 1)),
          if (1 : ℝ) * (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) then
            (multiPow hx γ / (multiFactorial γ : ℝ)) *
              ((partialVB B β (partialXB B γ u) z₁ / (multiFactorial β : ℝ)) * multiPow hv β)
          else 0 := by
      simp only [div_one]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hlt_iff : homDeg θ 0 γ β < α ↔ (1 : ℝ) * (multiNorm β : ℝ) <
          α - (1 + θ) * (multiNorm γ : ℝ) := by
        rw [homDeg_apply, Nat.cast_zero, mul_zero, zero_add, one_mul]
        exact lt_sub_iff_add_lt'.symm
      simp only [hlt_iff]
      split_ifs
      · rw [mixedDerivB_apply, iterYBDeriv_zero, ht, hξ]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]; ring
      · rfl
    rw [hbody, sum_piFinset_filter_eq_Iic_loc zero_lt_one (sub_pos.mpr hγ) hα_le, div_one]
    split_ifs; rw [Finset.mul_sum]
  · have hnot : ∀ β, ¬ homDeg θ 0 γ β < α := fun β ↦ by
      rw [homDeg_apply, Nat.cast_zero, mul_zero, zero_add]
      have : (0 : ℝ) ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
      linarith
    have h0_sum : (∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
        if homDeg θ 0 γ β < α then
          (mixedDerivB B 0 γ β u z₁ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
            (multiFactorial β : ℝ))) * (z₁⁻¹ * z).t ^ 0 *
            multiPow (z₁⁻¹ * z).ξ.1 γ * multiPow (z₁⁻¹ * z).ξ.2 β
        else 0) = 0 :=
      Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot β)
    rw [h0_sum]; split_ifs; rfl

/-- Splits `intrinsicTaylorPolyB B θ α u z₀ z` into outer `γ`, middle `β`, and inner `k` drift
Taylor sums when `(z₀⁻¹ * z).t = τ` and `(z₀⁻¹ * z).ξ = (hx, hv)`. -/
theorem intrinsicTaylorPolyB_eq_full_split {B : BlockDrift d} {θ α τ : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (u : KolmogorovGroup B.toCLM → ℝ) {z₀ z : KolmogorovGroup B.toCLM} {hx hv : VecSpace d}
    (ht : (z₀⁻¹ * z).t = τ) (hξ : (z₀⁻¹ * z).ξ = (hx, hv)) :
    intrinsicTaylorPolyB B θ α u z₀ z =
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1)),
        if (1 + θ) * (multiNorm γ : ℝ) < α then
          ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦
              Finset.range (Nat.floor (α - (1 + θ) * (multiNorm γ : ℝ)) + 1)),
            if (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
              (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                    (multiNorm β : ℝ))) / θ) - 1) + 1),
                  (τ ^ k / (k.factorial : ℝ)) * iterYBDeriv B k (partialVB B β (partialXB B γ u)) z₀
            else 0
        else 0 := by
  let SV_fun : (Fin d → ℕ) → Finset (Fin d → ℕ) := fun γ ↦
    Fintype.piFinset (fun _ : Fin d ↦
      Finset.range (Nat.floor (α - (1 + θ) * (multiNorm γ : ℝ)) + 1))
  rw [intrinsicTaylorPolyB_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
  · have hsum_β : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1),
        (∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
          if homDeg θ k γ β < α then
            (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z₀⁻¹ * z).t ^ k *
              multiPow (z₀⁻¹ * z).ξ.1 γ * multiPow (z₀⁻¹ * z).ξ.2 β
          else 0) =
        ∑ β ∈ SV_fun γ,
          if homDeg θ k γ β < α then
            (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
          else 0 := fun k _ ↦ by
      rw [Finset.sum_congr rfl fun β _ ↦ by rw [ht, hξ]]
      have hsub : SV_fun γ ⊆
          Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)) := by
        intro β hβ; rw [Fintype.mem_piFinset] at hβ ⊢; intro i
        have hle_α : α - (1 + θ) * (multiNorm γ : ℝ) ≤ α := by
          have : 0 ≤ (1 + θ) * (multiNorm γ : ℝ) := by positivity
          linarith
        exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hle_α)) (hβ i)
      refine (Finset.sum_subset hsub fun β _ hβ_not ↦ ?_).symm
      rw [ite_eq_right_iff]; intro hlt; exfalso; apply hβ_not
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
      have hi : (β i : ℝ) ≤ (multiNorm β : ℝ) := by
        exact_mod_cast (by
          rw [multiNorm_apply]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      have hlt_β : (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) := by
        have : 0 ≤ θ * (k : ℝ) := by positivity
        rw [homDeg_apply] at hlt; linarith
      exact Nat.lt_succ_of_le (Nat.le_floor (hi.trans_lt hlt_β).le)
    rw [Finset.sum_congr rfl hsum_β, Finset.sum_comm]
    have hinner :
        (∑ β ∈ SV_fun γ, ∑ k ∈ Finset.range (Nat.floor (α / θ) + 1),
          if homDeg θ k γ β < α then
            (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
          else 0) =
        ∑ β ∈ SV_fun γ, if (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
          (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
            ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) / θ) - 1) + 1),
              (τ ^ k / (k.factorial : ℝ)) *
                iterYBDeriv B k (partialVB B β (partialXB B γ u)) z₀
        else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α
      · set a := α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))
        have ha_le : a ≤ α := by
          have : 0 ≤ (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) := by positivity
          dsimp [a]; linarith
        have hfilt :
            (∑ k ∈ Finset.range (Nat.floor (α / θ) + 1),
              if homDeg θ k γ β < α then
                (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
              else 0) =
            ∑ k ∈ Finset.range (Nat.floor (α / θ) + 1),
              if θ * (k : ℝ) < a then
                (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) *
                  ((τ ^ k / (k.factorial : ℝ)) *
                    iterYBDeriv B k (partialVB B β (partialXB B γ u)) z₀)
              else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlt_iff : homDeg θ k γ β < α ↔ θ * (k : ℝ) < a := by
            rw [homDeg_apply]; dsimp [a]; constructor <;> intro h <;> linarith
          simp only [hlt_iff]; split_ifs
          · simp only [mixedDerivB_apply]; ring
          · rfl
        rw [hfilt, sum_range_filter_eq_loc hθ (sub_pos.mpr hγβ) ha_le, ← Finset.mul_sum]
        split_ifs; rfl
      · have hnot : ∀ k, ¬ homDeg θ k γ β < α := fun k ↦ by
          rw [homDeg_apply]
          have : 0 ≤ θ * (k : ℝ) := by positivity
          linarith
        rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot k)]
        split_ifs; rfl
    rw [hinner]; split_ifs; rfl
  · have h0_sum :
        (∑ k ∈ Finset.range (Nat.floor (α / θ) + 1),
          ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
            if homDeg θ k γ β < α then
              (mixedDerivB B k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                (multiFactorial β : ℝ))) * (z₀⁻¹ * z).t ^ k *
                multiPow (z₀⁻¹ * z).ξ.1 γ * multiPow (z₀⁻¹ * z).ξ.2 β
            else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun β _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by
          rw [homDeg_apply]
          have : 0 ≤ θ * (k : ℝ) := by positivity
          have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
          linarith)
    rw [h0_sum]; split_ifs; rfl

end Papers.arxiv_2309_16350
