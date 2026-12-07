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

public import Papers.arxiv_2309_16350.IntrinsicTaylorCore

/-!
# Intrinsic Taylor Estimate from Mixed-Derivative Regularity

Proof of the global intrinsic Taylor remainder bound (Section 4.1, Steps I–II) assuming the
higher-order mixed-derivative hypothesis `Part1At` for `arXiv:2309.16350v2` under standard Lean
axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 4.1 (`Step I`–`Step II`): `Part1At`, `Part1At.spatialPart1`,
    `intrinsicTaylor_of_part1`.
-/

public section
noncomputable section

open Finset Filter Set KineticTransport.GalileanGroup

namespace Papers.arxiv_2309_16350

variable {d : ℕ}

/-! ### 1. Mixed-Derivative Regularity Predicate and Spatial Restriction -/

/-- Part 1 mixed-derivative regularity predicate at `(θ, α)`: every mixed derivative
$Y^k \partial_v^\beta \partial_x^\gamma u$ of homogeneous degree `< α` exists and satisfies
$\|Y^k \partial_v^\beta \partial_x^\gamma u\|_{C^{\alpha - \deg}} \le \|u\|_{C^\alpha}$. -/
def Part1At (θ α : ℝ) (u : PhaseSpace d → ℝ) : Prop :=
  ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
    MixedDerivExists k γ β u ∧
      InIntrinsicHolder θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ∧
      intrinsicHolderSeminorm θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ≤
        intrinsicHolderSeminorm θ α u

theorem part1At_def (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    Part1At θ α u =
      (∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        MixedDerivExists k γ β u ∧
          InIntrinsicHolder θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ∧
          intrinsicHolderSeminorm θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ≤
            intrinsicHolderSeminorm θ α u) := by rw [Part1At]

@[simp]
theorem part1At_iff (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    Part1At θ α u ↔
      ∀ (k : ℕ) (γ β : Fin d → ℕ), homDeg θ k γ β < α →
        MixedDerivExists k γ β u ∧
          InIntrinsicHolder θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ∧
          intrinsicHolderSeminorm θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ≤
            intrinsicHolderSeminorm θ α u := by rw [Part1At]

private lemma mixedDeriv_zero_left (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    mixedDeriv 0 γ β u = partialV β (partialX γ u) :=
  funext fun z ↦ by simp [mixedDeriv_apply]

private lemma mixedDeriv_zero_zero (γ : Fin d → ℕ) (u : PhaseSpace d → ℝ) :
    mixedDeriv 0 γ 0 u = partialX γ u := by
  rw [mixedDeriv_zero_left, partialV_zero_idx]

/-- Restricting `Part1At` to `k = 0, β = 0` yields `SpatialPart1`. -/
theorem Part1At.spatialPart1 {θ α : ℝ} {u : PhaseSpace d → ℝ}
    (hu : Part1At θ α u) : SpatialPart1 θ α u := by
  rw [spatialPart1_iff]; intro γ hγ
  have h := hu 0 γ 0 (by simpa [homDeg_apply, multiNorm_apply] using hγ)
  rw [mixedDerivExists_iff] at h
  have hdeg0 : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
    simp [homDeg_apply, multiNorm_apply]
  rw [mixedDeriv_zero_zero, hdeg0] at h
  exact ⟨h.1.1, h.2⟩

/-! ### 2. Index-Set Alignment and Constant-Independent Flow Taylor Bounds -/

private lemma ceil_decomp_part1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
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

private lemma mul_lt_iff_le_ceil_pred {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (k : ℕ) :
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

private lemma sum_range_filter_eq {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hab : a ≤ b)
    (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (Nat.floor (b / θ) + 1), (if θ * (k : ℝ) < a then g k else 0) =
      ∑ k ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1), g k := by
  have hpos : 1 ≤ Nat.ceil (a / θ) := Nat.ceil_pos.mpr (div_pos ha hθ)
  have hceil_eq : (Nat.ceil (a / θ) - 1) + 1 = Nat.ceil (a / θ) := by omega
  rw [← Finset.sum_filter, hceil_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ⟨_, hk⟩; exact Nat.lt_of_le_of_lt ((mul_lt_iff_le_ceil_pred hθ ha k).mp hk) (by omega)
  · intro hk
    have hlt : θ * (k : ℝ) < a := (mul_lt_iff_le_ceil_pred hθ ha k).mpr (by omega)
    have hkb : (k : ℝ) < b / θ := (lt_div_iff₀' hθ).mpr (hlt.trans_le hab)
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hkb.le), hlt⟩

private lemma sum_piFinset_filter_eq_Iic {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a ≤ b)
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
      (mul_lt_iff_le_ceil_pred hc ha (multiNorm β)).mp hβ
    refine ⟨fun i ↦ ?_, hmn⟩
    have hi : β i ≤ multiNorm β := by
      rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact hi.trans hmn
  · intro ⟨_, hβ⟩
    have hlt : c * (multiNorm β : ℝ) < a := (mul_lt_iff_le_ceil_pred hc ha (multiNorm β)).mpr hβ
    refine ⟨fun i ↦ ?_, hlt⟩
    have hi : (β i : ℝ) ≤ (multiNorm β : ℝ) := by
      exact_mod_cast (by
        rw [multiNorm_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hkb : (β i : ℝ) < b / c := (lt_div_iff₀' hc).mpr (by
      have : c * (β i : ℝ) ≤ c * (multiNorm β : ℝ) := mul_le_mul_of_nonneg_left hi hc.le
      linarith)
    exact Nat.lt_succ_of_le (Nat.le_floor hkb.le)

private lemma abs_sub_taylorY_of_pos {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ C > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ a u → ∀ (z : PhaseSpace d) (τ : ℝ),
      |u (expY τ z) -
          ∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
            (τ ^ j / (j.factorial : ℝ)) * iterYDeriv j u z| ≤
        C * intrinsicHolderSeminorm θ a u * |τ| ^ (a / θ) := by
  obtain ⟨_, hγ0, hγθ, ha_eq⟩ := ceil_decomp_part1 ha hθ
  set n := Nat.ceil (a / θ) - 1
  set γ := a - θ * (n : ℝ)
  have hexp : (n : ℝ) + γ / θ = a / θ := by
    have : θ * ((n : ℝ) + γ / θ) = a := by field_simp [hθ.ne']; linarith [ha_eq]
    rw [← this, mul_div_cancel_left₀ _ hθ.ne']
  refine ⟨1 / (n.factorial : ℝ), by positivity, fun {u} hu z τ ↦ ?_⟩
  have h := abs_sub_taylorY_le hθ hγ0 hγθ n (ha_eq.symm ▸ hu) z τ
  simpa only [ha_eq, hexp] using h

private lemma abs_sub_taylorZ_of_pos {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ C > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ a u →
      ∀ (z : PhaseSpace d) (h : VecSpace d),
        |u ⟨z.t, z.x, z.v + h⟩ -
            ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil a - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil a - 1),
              (partialV β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
          C * intrinsicHolderSeminorm θ a u * ‖h‖ ^ a := by
  obtain ⟨_, hγ0, hγ1, ha_eq⟩ := ceil_decomp_part1 ha zero_lt_one
  set n := Nat.ceil (a / 1) - 1
  set γ := a - 1 * (n : ℝ)
  have ha_ng : (n : ℝ) + γ = a := by simp only [one_mul, γ]; linarith [ha_eq]
  have hn_eq : n = Nat.ceil a - 1 := by simp [n]
  let C : ℝ := ((d : ℝ) ^ a + 1) / (n.factorial : ℝ)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨C, by positivity, fun {u} hu z h ↦ ?_⟩
  have hu' : InIntrinsicHolder θ ((n : ℝ) + γ) u := ha_ng.symm ▸ hu
  have hpt : (⟨z.t, z.x, z.v + h⟩ : PhaseSpace d) = expZ h 1 z := by ext <;> simp
  have hpoly :
      ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) ^ k / (k.factorial : ℝ)) * iterZDeriv h k u z =
        ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n),
          (partialV β u z / (multiFactorial β : ℝ)) * multiPow h β := by
    simp only [one_pow]
    have hpart : (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β ≤ n) =
        (Finset.range (n + 1)).biUnion
          (fun k ↦ (Finset.Iic (fun _ : Fin d ↦ n)).filter (fun β ↦ multiNorm β = k)) := by
      ext β; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨multiNorm β, Nat.lt_succ_of_le h2, ⟨h1, rfl⟩⟩,
        fun ⟨k, hk, h1, h2⟩ ↦ ⟨h1, h2 ▸ Nat.le_of_lt_succ hk⟩⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [iterZDeriv_eq_sum_partialV hθ hγ0 hu' h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      field_simp [hfac_ne]
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun β h1 h2 ↦
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hn_eq, hpt, ← hpoly]
  have h1d := abs_sub_taylorZDir_le hθ hγ0 hγ1 n hu' z h 1
  simp only [abs_one, Real.one_rpow, mul_one, ha_ng] at h1d
  have hsum_le : ∑ i : Fin d, |h.ofLp i| ≤ (d : ℝ) * ‖h‖ :=
    (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le h i).trans_eq (by simp)
  have hrpow : (∑ i : Fin d, |h.ofLp i|) ^ a ≤ ((d : ℝ) ^ a + 1) * ‖h‖ ^ a :=
    ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le ha.le).trans_eq
      (Real.mul_rpow (Nat.cast_nonneg d) (norm_nonneg h))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg h) _))
  exact (h1d.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hrpow hfac_pos.le)
    (intrinsicHolderSeminorm_nonneg _ _ _))).trans_eq (by simp only [C]; ring)

/-! ### 3. Section 4.1 Main Bound (`intrinsicTaylor_of_part1`, Steps I–II) -/

private lemma multiPow_rpow_le {d : ℕ} {h : VecSpace d} {R p α : ℝ} (hα : 0 < α)
    (hh : ‖h‖ ≤ R ^ p) (γ : Fin d → ℕ) (hrem : 0 < α - p * (multiNorm γ : ℝ))
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ R) :
    |multiPow h γ| * y ^ (α - p * (multiNorm γ : ℝ)) ≤ R ^ α := by
  have hR : 0 ≤ R := hy0.trans hy
  by_cases hR0 : R = 0
  · subst hR0
    have hyz : y = 0 := le_antisymm hy hy0
    rw [hyz, Real.zero_rpow hrem.ne', mul_zero, Real.zero_rpow hα.ne']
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
      _ = R ^ α := by
        rw [← Real.rpow_add hR_pos]
        congr 1; ring

private lemma step2_monomial_rpow_le {d : ℕ} {hx hv : VecSpace d} {θ R τ α : ℝ} (hθ : 0 < θ)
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
      _ = R ^ α := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        congr 1; ring

/-- Section 4.1 (`Steps I–II`): assuming `Part1At θ α`, the global intrinsic Taylor polynomial
$T_\alpha f(z_0; z)$ approximates $f(z)$ to order $\|z_0^{-1} \circ z\|^\alpha$ with a constant
$c > 0$ depending only on $d, \vartheta, \alpha$. -/
theorem intrinsicTaylor_of_part1 {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ c > 0, ∀ {f : PhaseSpace d → ℝ}, InIntrinsicHolder θ α f → Part1At θ α f →
      ∀ z₀ z : PhaseSpace d,
        |f z - intrinsicTaylorPoly θ α f z₀ z| ≤
          c * intrinsicHolderSeminorm θ α f * quasiDist θ z z₀ ^ α := by
  obtain ⟨CX, hCX, hX⟩ := abs_sub_taylorX_le (d := d) hθ hα
  let SX : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1))
  let CZ_fun : (Fin d → ℕ) → ℝ := fun γ ↦
    if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then
      Classical.choose (abs_sub_taylorZ_of_pos (d := d) hθ (sub_pos.mpr hγ))
    else 0
  have hCZ_spec : ∀ γ, (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) →
      0 < CZ_fun γ ∧ ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ))
          u → ∀ (z : PhaseSpace d) (h : VecSpace d),
        |u ⟨z.t, z.x, z.v + h⟩ -
            ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
              (partialV β u z / (multiFactorial β : ℝ)) * multiPow h β| ≤
          CZ_fun γ * intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ)) u *
            ‖h‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ)) := by
    intro γ hγ; dsimp only [CZ_fun]; split_ifs
    exact Classical.choose_spec (abs_sub_taylorZ_of_pos (d := d) hθ (sub_pos.mpr hγ))
  let SV_fun : (Fin d → ℕ) → Finset (Fin d → ℕ) := fun γ ↦
    Fintype.piFinset (fun _ : Fin d ↦
      Finset.range (Nat.floor (α - (1 + θ) * (multiNorm γ : ℝ)) + 1))
  let CY_fun : (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun γ β ↦
    if hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
      Classical.choose (abs_sub_taylorY_of_pos (d := d) hθ (sub_pos.mpr hγβ))
    else 0
  have hCY_spec : ∀ γ β, (hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α) →
      0 < CY_fun γ β ∧ ∀ {u : PhaseSpace d → ℝ},
          InIntrinsicHolder θ (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) u →
          ∀ (z : PhaseSpace d) (τ : ℝ),
        |u (expY τ z) -
            ∑ j ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) / θ) - 1) + 1),
              (τ ^ j / (j.factorial : ℝ)) * iterYDeriv j u z| ≤
          CY_fun γ β * intrinsicHolderSeminorm θ
              (α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) u *
            |τ| ^ ((α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ))) / θ) := by
    intro γ β hγβ; dsimp only [CY_fun]; split_ifs
    exact Classical.choose_spec (abs_sub_taylorY_of_pos (d := d) hθ (sub_pos.mpr hγβ))
  let C₂ : ℝ := ∑ γ ∈ SX, (1 / (multiFactorial γ : ℝ)) * CZ_fun γ
  let C₃ : ℝ := ∑ γ ∈ SX, ∑ β ∈ SV_fun γ,
    (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β
  have hCZ_nn : ∀ γ, 0 ≤ CZ_fun γ := fun γ ↦ by
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · exact (hCZ_spec γ hγ).1.le
    · dsimp only [CZ_fun]; split_ifs; rfl
  have hCY_nn : ∀ γ β, 0 ≤ CY_fun γ β := fun γ β ↦ by
    by_cases hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α
    · exact (hCY_spec γ β hγβ).1.le
    · dsimp only [CY_fun]; split_ifs; rfl
  have hC₂_nn : 0 ≤ C₂ := Finset.sum_nonneg fun γ _ ↦ mul_nonneg (by positivity) (hCZ_nn γ)
  have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun γ _ ↦
    Finset.sum_nonneg fun β _ ↦ mul_nonneg (by positivity) (hCY_nn γ β)
  refine ⟨CX + C₂ + C₃, by linarith, fun {f} hf hf_part z₀ z ↦ ?_⟩
  let M : ℝ := intrinsicHolderSeminorm θ α f
  have hM : 0 ≤ M := intrinsicHolderSeminorm_nonneg θ α f
  let R : ℝ := quasiDist θ z z₀
  have hR : 0 ≤ R := quasiDist_nonneg θ z z₀
  let z₁ : PhaseSpace d := expY (z.t - z₀.t) z₀
  let z₂ : PhaseSpace d := ⟨z₁.t, z₁.x, z.v⟩
  have hz₁t : z₁.t = z.t := by simp [z₁, expY_t]
  have hz₁x : z₁.x = z₀.x + (z.t - z₀.t) • z₀.v := by simp [z₁, expY_x]
  have hz₁v : z₁.v = z₀.v := by simp [z₁, expY_v]
  have hz₂t : z₂.t = z.t := hz₁t
  have hz₂v : z₂.v = z.v := rfl
  let hx : VecSpace d := z.x - z₁.x
  let hv : VecSpace d := z.v - z₀.v
  let τ : ℝ := z.t - z₀.t
  have hR_eq : R = |τ| ^ (1 / θ) + ‖hx‖ ^ (1 / (1 + θ)) + ‖hv‖ := by
    dsimp [R, τ, hx, hv]; rw [quasiDist_eq_add, hz₁x, add_comm 1 θ]; congr 2; abel
  have hτ_bd : |τ| ≤ R ^ θ := by
    have hle : |τ| ^ (1 / θ) ≤ R := by
      have : 0 ≤ ‖hx‖ ^ (1 / (1 + θ)) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      linarith
    calc |τ| = (|τ| ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (abs_nonneg τ), one_div_mul_cancel hθ.ne', Real.rpow_one]
      _ ≤ R ^ θ := Real.rpow_le_rpow (by positivity) hle hθ.le
  have hhx_bd : ‖hx‖ ≤ R ^ (1 + θ) := by
    have h1θ : 0 < 1 + θ := by linarith
    have hle : ‖hx‖ ^ (1 / (1 + θ)) ≤ R := by
      have : 0 ≤ |τ| ^ (1 / θ) := by positivity
      have : 0 ≤ ‖hv‖ := norm_nonneg _
      linarith
    calc ‖hx‖ = (‖hx‖ ^ (1 / (1 + θ))) ^ (1 + θ) := by
          rw [← Real.rpow_mul (norm_nonneg hx), one_div_mul_cancel h1θ.ne', Real.rpow_one]
      _ ≤ R ^ (1 + θ) := Real.rpow_le_rpow (by positivity) hle h1θ.le
  have hhv_bd : ‖hv‖ ≤ R := by
    have : 0 ≤ |τ| ^ (1 / θ) := by positivity
    have : 0 ≤ ‖hx‖ ^ (1 / (1 + θ)) := by positivity
    linarith
  have hT_z₂ : intrinsicTaylorPoly θ α f z₂ z =
      ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α / (1 + θ)) - 1)).filter
          (fun γ ↦ multiNorm γ ≤ Nat.ceil (α / (1 + θ)) - 1),
        (partialX γ f z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ := by
    rw [intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
    have h0_k : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1), k ≠ 0 →
        (∑ γ ∈ SX, ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
          if homDeg θ k γ β < α then
            (mixedDeriv k γ β f z₂ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z.t - z₂.t) ^ k *
              multiPow (z.x - z₂.x - (z.t - z₂.t) • z₂.v) γ * multiPow (z.v - z₂.v) β
          else 0) = 0 := fun k _ hk ↦
      Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun β _ ↦ by
        split_ifs <;> simp [hz₂t, zero_pow hk]
    rw [Finset.sum_eq_single 0 (fun k hk hkne ↦ h0_k k hk hkne)
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)]
    rw [← sum_piFinset_filter_eq_Iic (by linarith : 0 < 1 + θ) hα le_rfl]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have h0_β : ∀ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
        β ≠ 0 →
        (if homDeg θ 0 γ β < α then
          (mixedDeriv 0 γ β f z₂ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
            (multiFactorial β : ℝ))) * (z.t - z₂.t) ^ 0 *
            multiPow (z.x - z₂.x - (z.t - z₂.t) • z₂.v) γ * multiPow (z.v - z₂.v) β
        else 0) = 0 := fun β _ hβ ↦ by
      obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by by_contra ha; push Not at ha; exact hβ (funext ha)
      have hmp : multiPow (z.v - z₂.v) β = 0 := by
        rw [hz₂v, sub_self, multiPow_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hmp]; split_ifs <;> ring
    have h0_mem : (0 : Fin d → ℕ) ∈
        Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0 (fun β hβ hne ↦ h0_β β hβ hne) (fun hm ↦ absurd h0_mem hm)]
    have hpow0 : multiPow (z.v - z₂.v) 0 = 1 := by simp [multiPow_apply]
    have hfac0 : (multiFactorial (0 : Fin d → ℕ) : ℝ) = 1 := by simp [multiFactorial_apply]
    have hdeg : homDeg θ 0 γ 0 = (1 + θ) * (multiNorm γ : ℝ) := by
      simp [homDeg_apply, multiNorm_apply]
    rw [hdeg, mixedDeriv_zero_zero, hpow0, hfac0]
    split_ifs
    · have hdx : z.x - z₂.x - (z.t - z₂.t) • z₂.v = hx := by
        rw [hz₂t, sub_self, zero_smul, sub_zero]
      rw [hdx, hz₂t, sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
      simp only [mul_one]
    · rfl
  have hT_z₁ : intrinsicTaylorPoly θ α f z₁ z =
      ∑ γ ∈ SX, if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then
        (multiPow hx γ / (multiFactorial γ : ℝ)) *
          ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
              (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
            (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β else 0 := by
    rw [intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
    have h0_k : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1), k ≠ 0 →
        (∑ γ ∈ SX, ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
          if homDeg θ k γ β < α then
            (mixedDeriv k γ β f z₁ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z.t - z₁.t) ^ k *
              multiPow (z.x - z₁.x - (z.t - z₁.t) • z₁.v) γ * multiPow (z.v - z₁.v) β
          else 0) = 0 := fun k _ hk ↦
      Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero fun β _ ↦ by
        split_ifs <;> simp [hz₁t, zero_pow hk]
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
              (mixedDeriv 0 γ β f z₁ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
                (multiFactorial β : ℝ))) * (z.t - z₁.t) ^ 0 *
                multiPow (z.x - z₁.x - (z.t - z₁.t) • z₁.v) γ * multiPow (z.v - z₁.v) β
            else 0) =
          ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / 1) + 1)),
            if (1 : ℝ) * (multiNorm β : ℝ) < α - (1 + θ) * (multiNorm γ : ℝ) then
              (multiPow hx γ / (multiFactorial γ : ℝ)) *
                ((partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β)
            else 0 := by
        simp only [div_one]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        have hlt_iff : homDeg θ 0 γ β < α ↔ (1 : ℝ) * (multiNorm β : ℝ) <
            α - (1 + θ) * (multiNorm γ : ℝ) := by
          rw [homDeg_apply, Nat.cast_zero, mul_zero, zero_add, one_mul]
          exact lt_sub_iff_add_lt'.symm
        simp only [hlt_iff]
        split_ifs
        · rw [mixedDeriv_zero_left]
          have hdx : z.x - z₁.x - (z.t - z₁.t) • z₁.v = hx := by simp [hz₁t, hx]
          have hdv : z.v - z₁.v = hv := by simp [hz₁v, hv]
          rw [hdx, hdv, hz₁t, sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
            mul_one]
          ring
        · rfl
      rw [hbody, sum_piFinset_filter_eq_Iic zero_lt_one (sub_pos.mpr hγ) hα_le, div_one]
      split_ifs
      rw [Finset.mul_sum]
    · have hnot : ∀ β, ¬ homDeg θ 0 γ β < α := fun β ↦ by
        rw [homDeg_apply, Nat.cast_zero, mul_zero, zero_add]
        have : (0 : ℝ) ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
        linarith
      have h0_sum : (∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
          if homDeg θ 0 γ β < α then
            (mixedDeriv 0 γ β f z₁ / (((0 : ℕ).factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z.t - z₁.t) ^ 0 *
              multiPow (z.x - z₁.x - (z.t - z₁.t) • z₁.v) γ * multiPow (z.v - z₁.v) β
          else 0) = 0 :=
        Finset.sum_eq_zero fun β _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnot β)
      rw [h0_sum]; split_ifs; rfl
  have hI₁ : |f z - intrinsicTaylorPoly θ α f z₂ z| ≤ CX * M * R ^ α := by
    rw [hT_z₂]
    refine (hX hf hf_part.spatialPart1 z₂ z hz₂t hz₂v).trans ?_
    rw [show z.x - z₂.x = hx from rfl]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (norm_nonneg _) hhx_bd (div_pos hα (by linarith)).le).trans_eq
        (by rw [← Real.rpow_mul hR]; congr 1; field_simp [(by linarith : (0 : ℝ) < 1 + θ).ne']))
      (mul_nonneg hCX.le hM)
  have hI₂ : |intrinsicTaylorPoly θ α f z₂ z - intrinsicTaylorPoly θ α f z₁ z| ≤
      C₂ * M * R ^ α := by
    rw [hT_z₂, ← sum_piFinset_filter_eq_Iic (by linarith : 0 < 1 + θ) hα le_rfl, hT_z₁,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ γ ∈ SX, |(if (1 + θ) * (multiNorm γ : ℝ) < α then
            (partialX γ f z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ else 0) -
          (if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then
            (multiPow hx γ / (multiFactorial γ : ℝ)) *
              ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                  (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β else 0)|
      _ ≤ ∑ γ ∈ SX, (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * M * R ^ α := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        split_ifs with hγ
        · let Sβ := (Finset.Iic (fun _ : Fin d ↦
              Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
            (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)
          let polyZ := ∑ β ∈ Sβ,
            (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β
          have hfact :
              (partialX γ f z₂ / (multiFactorial γ : ℝ)) * multiPow hx γ -
                (multiPow hx γ / (multiFactorial γ : ℝ)) * polyZ =
              (multiPow hx γ / (multiFactorial γ : ℝ)) *
                (partialX γ f ⟨z₁.t, z₁.x, z₁.v + hv⟩ - polyZ) := by
            have hz₂_eq : z₂ = ⟨z₁.t, z₁.x, z₁.v + hv⟩ := by ext <;> simp [z₂, hv, hz₁v]
            rw [← hz₂_eq]; ring
          rw [hfact, abs_mul, abs_div, Nat.abs_cast]
          have hpx := hf_part 0 γ 0 (by simpa [homDeg_apply, multiNorm_apply] using hγ)
          rw [mixedDeriv_zero_zero, homDeg_apply, multiNorm_apply] at hpx
          have hpx_reg : InIntrinsicHolder θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ f) := by
            simpa [multiNorm_apply] using hpx.2.1
          have hpx_sem : intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ))
              (partialX γ f) ≤ M := by simpa [M, multiNorm_apply] using hpx.2.2
          have hrem := (hCZ_spec γ hγ).2 hpx_reg z₁ hv
          change |partialX γ f ⟨z₁.t, z₁.x, z₁.v + hv⟩ - polyZ| ≤ _ at hrem
          calc (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                |partialX γ f ⟨z₁.t, z₁.x, z₁.v + hv⟩ - polyZ|
            _ ≤ (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                  (CZ_fun γ * intrinsicHolderSeminorm θ (α - (1 + θ) * (multiNorm γ : ℝ))
                    (partialX γ f) * ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) :=
              mul_le_mul_of_nonneg_left hrem (by positivity)
            _ ≤ (|multiPow hx γ| / (multiFactorial γ : ℝ)) *
                  (CZ_fun γ * M * ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpx_sem (hCZ_nn γ)) (by positivity)) (by positivity)
            _ = (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * M *
                  (|multiPow hx γ| * ‖hv‖ ^ (α - (1 + θ) * (multiNorm γ : ℝ))) := by ring
            _ ≤ (1 / (multiFactorial γ : ℝ)) * CZ_fun γ * M * R ^ α :=
              mul_le_mul_of_nonneg_left (multiPow_rpow_le hα hhx_bd γ
                (sub_pos.mpr hγ) (norm_nonneg hv) hhv_bd)
                (mul_nonneg (mul_nonneg (by positivity) (hCZ_nn γ)) hM)
        · simp only [sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCZ_nn γ)) hM)
            (Real.rpow_nonneg hR _)
      _ = C₂ * M * R ^ α := by simp only [C₂, Finset.sum_mul]
  have hT_z₀ : intrinsicTaylorPoly θ α f z₀ z =
      ∑ γ ∈ SX, if (1 + θ) * (multiNorm γ : ℝ) < α then
        ∑ β ∈ SV_fun γ, if hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
          (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
            ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) / θ) - 1) + 1),
              (τ ^ k / (k.factorial : ℝ)) * iterYDeriv k (partialV β (partialX γ f)) z₀ else 0
      else 0 := by
    rw [intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : (1 + θ) * (multiNorm γ : ℝ) < α
    · have hsum_β : ∀ k ∈ Finset.range (Nat.floor (α / θ) + 1),
          (∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)),
            if homDeg θ k γ β < α then
              (mixedDeriv k γ β f z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                (multiFactorial β : ℝ))) * (z.t - z₀.t) ^ k *
                multiPow (z.x - z₀.x - (z.t - z₀.t) • z₀.v) γ * multiPow (z.v - z₀.v) β
            else 0) =
          ∑ β ∈ SV_fun γ,
            if homDeg θ k γ β < α then
              (mixedDeriv k γ β f z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
            else 0 := fun k _ ↦ by
        have hdx0 : z.x - z₀.x - (z.t - z₀.t) • z₀.v = hx := by
          dsimp only [hx]; rw [hz₁x, sub_sub]
        have hdv0 : z.v - z₀.v = hv := rfl
        have hdt0 : z.t - z₀.t = τ := rfl
        rw [Finset.sum_congr rfl fun β _ ↦ by rw [hdx0, hdv0, hdt0]]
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
              (mixedDeriv k γ β f z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
            else 0) =
          ∑ β ∈ SV_fun γ, if hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
            (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
              ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                  (multiNorm β : ℝ))) / θ) - 1) + 1),
                (τ ^ k / (k.factorial : ℝ)) * iterYDeriv k (partialV β (partialX γ f)) z₀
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
                  (mixedDeriv k γ β f z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                    (multiFactorial β : ℝ))) * τ ^ k * multiPow hx γ * multiPow hv β
                else 0) =
              ∑ k ∈ Finset.range (Nat.floor (α / θ) + 1),
                if θ * (k : ℝ) < a then
                  (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                    (multiFactorial β : ℝ))) *
                    ((τ ^ k / (k.factorial : ℝ)) * iterYDeriv k (partialV β (partialX γ f)) z₀)
                else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hlt_iff : homDeg θ k γ β < α ↔ θ * (k : ℝ) < a := by
              rw [homDeg_apply]; dsimp [a]; constructor <;> intro h <;> linarith
            simp only [hlt_iff]; split_ifs
            · simp only [mixedDeriv_apply]; ring
            · rfl
          rw [hfilt, sum_range_filter_eq hθ (sub_pos.mpr hγβ) ha_le, ← Finset.mul_sum]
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
                (mixedDeriv k γ β f z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) * (z.t - z₀.t) ^ k *
                  multiPow (z.x - z₀.x - (z.t - z₀.t) • z₀.v) γ * multiPow (z.v - z₀.v) β
              else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun β _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (by
            rw [homDeg_apply]
            have : 0 ≤ θ * (k : ℝ) := by positivity
            have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
            linarith)
      rw [h0_sum]; split_ifs; rfl
  have hI₃ : |intrinsicTaylorPoly θ α f z₁ z - intrinsicTaylorPoly θ α f z₀ z| ≤
      C₃ * M * R ^ α := by
    rw [hT_z₁, hT_z₀, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ γ ∈ SX, |(if hγ : (1 + θ) * (multiNorm γ : ℝ) < α then
            (multiPow hx γ / (multiFactorial γ : ℝ)) *
              ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β else 0) -
          (if (1 + θ) * (multiNorm γ : ℝ) < α then
            ∑ β ∈ SV_fun γ, if hγβ : (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
              (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                  (multiFactorial β : ℝ))) *
                ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                    (multiNorm β : ℝ))) / θ) - 1) + 1),
                  (τ ^ k / (k.factorial : ℝ)) * iterYDeriv k (partialV β (partialX γ f)) z₀ else 0
          else 0)|
      _ ≤ ∑ γ ∈ SX, ∑ β ∈ SV_fun γ,
            (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β * M * R ^ α := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        split_ifs with hγ
        · have heq_Iic := sum_piFinset_filter_eq_Iic (d := d) (c := 1) zero_lt_one
            (sub_pos.mpr hγ) le_rfl
            (fun β ↦ (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β)
          simp only [div_one, one_mul] at heq_Iic
          have hbody :
              (∑ β ∈ (Finset.Iic (fun _ : Fin d ↦
                  Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1)).filter
                (fun β ↦ multiNorm β ≤ Nat.ceil (α - (1 + θ) * (multiNorm γ : ℝ)) - 1),
                (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β) =
              ∑ β ∈ SV_fun γ, if (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) < α then
                (partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β else 0 := by
            rw [← heq_Iic]
            simp only [SV_fun]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [lt_sub_iff_add_lt']
          rw [hbody, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
          split_ifs with hγβ
          · let polyY := ∑ k ∈ Finset.range ((Nat.ceil ((α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) / θ) - 1) + 1),
              (τ ^ k / (k.factorial : ℝ)) * iterYDeriv k (partialV β (partialX γ f)) z₀
            have hfact :
                (multiPow hx γ / (multiFactorial γ : ℝ)) *
                    ((partialV β (partialX γ f) z₁ / (multiFactorial β : ℝ)) * multiPow hv β) -
                  (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                      (multiFactorial β : ℝ))) * polyY =
                (multiPow hx γ * multiPow hv β / ((multiFactorial γ : ℝ) *
                    (multiFactorial β : ℝ))) *
                  (partialV β (partialX γ f) (expY τ z₀) - polyY) := by
              dsimp only [z₁, τ]; ring
            have hmf_pos : (0 : ℝ) < (multiFactorial γ : ℝ) * (multiFactorial β : ℝ) := by
              have h1 : (0 : ℝ) < (multiFactorial γ : ℝ) := by
                rw [multiFactorial_apply]
                exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (γ i)
              have h2 : (0 : ℝ) < (multiFactorial β : ℝ) := by
                rw [multiFactorial_apply]
                exact_mod_cast Finset.prod_pos fun i _ ↦ Nat.factorial_pos (β i)
              exact mul_pos h1 h2
            rw [hfact, abs_mul, abs_div, abs_mul, abs_of_pos hmf_pos]
            have hpv := hf_part 0 γ β (by simpa [homDeg_apply] using hγβ)
            rw [mixedDeriv_zero_left, homDeg_apply, Nat.cast_zero, mul_zero, zero_add] at hpv
            have hpv_reg : InIntrinsicHolder θ (α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) (partialV β (partialX γ f)) := hpv.2.1
            have hpv_sem : intrinsicHolderSeminorm θ (α - ((1 + θ) * (multiNorm γ : ℝ) +
                (multiNorm β : ℝ))) (partialV β (partialX γ f)) ≤ M := hpv.2.2
            have hrem := (hCY_spec γ β hγβ).2 hpv_reg z₀ τ
            change |partialV β (partialX γ f) (expY τ z₀) - polyY| ≤ _ at hrem
            have hexp_eq : α - ((1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)) =
                α - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by ring
            rw [hexp_eq] at hrem
            calc (|multiPow hx γ| * |multiPow hv β| /
                    ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                  |partialV β (partialX γ f) (expY τ z₀) - polyY|
              _ ≤ (|multiPow hx γ| * |multiPow hv β| /
                    ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) *
                  (CY_fun γ β * M * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
                    (multiNorm β : ℝ)) / θ)) := by
                refine mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hexp_eq ▸ hpv_sem) (hCY_nn γ β))
                  (by positivity))) (by positivity)
              _ = (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β * M *
                    (|multiPow hx γ| * |multiPow hv β| * |τ| ^ ((α - (1 + θ) * (multiNorm γ : ℝ) -
                      (multiNorm β : ℝ)) / θ)) := by ring
              _ ≤ (1 / ((multiFactorial γ : ℝ) * (multiFactorial β : ℝ))) * CY_fun γ β * M *
                    R ^ α :=
                mul_le_mul_of_nonneg_left (step2_monomial_rpow_le hθ hα hR hhx_bd hhv_bd hτ_bd
                  γ β (by linarith)) (mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β)) hM)
          · simp only [mul_zero, sub_self, abs_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β)) hM)
              (Real.rpow_nonneg hR _)
        · simp only [sub_self, abs_zero]
          exact Finset.sum_nonneg fun β _ ↦
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCY_nn γ β)) hM)
              (Real.rpow_nonneg hR _)
      _ = C₃ * M * R ^ α := by
        simp only [C₃, Finset.sum_mul]
  calc |f z - intrinsicTaylorPoly θ α f z₀ z|
    _ = |(f z - intrinsicTaylorPoly θ α f z₂ z) +
          (intrinsicTaylorPoly θ α f z₂ z - intrinsicTaylorPoly θ α f z₁ z) +
          (intrinsicTaylorPoly θ α f z₁ z - intrinsicTaylorPoly θ α f z₀ z)| := by ring_nf
    _ ≤ |f z - intrinsicTaylorPoly θ α f z₂ z| +
          |intrinsicTaylorPoly θ α f z₂ z - intrinsicTaylorPoly θ α f z₁ z| +
          |intrinsicTaylorPoly θ α f z₁ z - intrinsicTaylorPoly θ α f z₀ z| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ CX * M * R ^ α + C₂ * M * R ^ α + C₃ * M * R ^ α :=
      add_le_add (add_le_add hI₁ hI₂) hI₃
    _ = (CX + C₂ + C₃) * M * R ^ α := by ring

end Papers.arxiv_2309_16350
