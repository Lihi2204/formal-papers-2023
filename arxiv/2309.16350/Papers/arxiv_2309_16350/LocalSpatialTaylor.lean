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

public import Papers.arxiv_2309_16350.LocalVelTaylor

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Compactness.Compact

/-!
# Local Spatial Calculus and Factored Spatial Taylor Remainder (`th:main_loc`)

Establishes open-domain spatial $C^m$ regularity (`XBiDeriv_partialXB_eq_update`,
`contDiffOn_spatial_of_localSpatialPart1`) and the factored local spatial Taylor remainder bound
(`abs_sub_taylorXB_of_step`) from Section 5 of `arXiv:2309.16350v2` under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5 (`th:main_loc`): `XBiDeriv_partialXB_eq_update`,
    `contDiffOn_spatial_of_localSpatialPart1`, `abs_sub_taylorXB_of_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Multi-Index Helpers and Open-Domain Spatial $C^m$ Calculus -/

private lemma multiNorm_update_add_sp (β : Fin d → ℕ) (i : Fin d) (v : ℕ) :
    multiNorm (Function.update β i v) + β i = multiNorm β + v := by
  simp only [multiNorm_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update β i v j =
      ∑ j ∈ Finset.univ.erase i, β j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v β
  rw [hrest]; omega

private lemma multiNorm_update_succ_sp (β : Fin d → ℕ) (i : Fin d) :
    multiNorm (Function.update β i (β i + 1)) = multiNorm β + 1 := by
  have := multiNorm_update_add_sp β i (β i + 1); omega

private lemma multiNorm_update_pred_sp {β : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ β i) :
    multiNorm (Function.update β i (β i - 1)) + 1 = multiNorm β := by
  have := multiNorm_update_add_sp β i (β i - 1); omega

private lemma multiFactorial_update_succ_sp (β : Fin d → ℕ) (i : Fin d) :
    multiFactorial (Function.update β i (β i + 1)) = (β i + 1) * multiFactorial β := by
  simp only [multiFactorial_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Nat.factorial_succ, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦
    congrArg Nat.factorial (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private lemma multiPow_update_succ_sp (h : VecSpace d) (β : Fin d → ℕ) (i : Fin d) :
    multiPow h (Function.update β i (β i + 1)) = h.ofLp i * multiPow h β := by
  simp only [multiPow_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    pow_succ', mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦
    congrArg (h.ofLp j ^ ·) (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)

private lemma multiPow_zero_sp (γ : Fin d → ℕ) :
    multiPow (0 : VecSpace d) γ = if γ = 0 then 1 else 0 := by
  split_ifs with h0
  · subst h0; simp [multiPow_apply]
  · obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by by_contra ha; push Not at ha; exact h0 (funext ha)
    rw [multiPow_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma continuous_kolmogorov_mk_sp {B : BlockDrift d} {X : Type*} [TopologicalSpace X]
    {ft : X → ℝ} {fξ : X → VecSpace d × VecSpace d}
    (ht : Continuous ft) (hξ : Continuous fξ) :
    Continuous (fun a ↦ (⟨ft a, fξ a⟩ : KolmogorovGroup B.toCLM)) := by
  have hcomp : Continuous fun a ↦ (homeomorphProdKolmogorovGroup B.toCLM).symm (ft a, fξ a) :=
    (homeomorphProdKolmogorovGroup B.toCLM).symm.continuous.comp (ht.prodMk hξ)
  simpa only [homeomorphProdKolmogorovGroup_symm_apply] using hcomp

private lemma hasDerivAt_partialXB_base {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    (ν : Fin d → ℕ) (i : Fin d) (h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → ν p = 0)
    (hν : (1 + θ) * ((multiNorm ν : ℝ) + 1) < α) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    HasDerivAt (fun r : ℝ ↦ partialXB B ν u ⟨z.t, (z.ξ.1 + r • coordBasis i, z.ξ.2)⟩)
      (partialXB B (Function.update ν i (ν i + 1)) u z) 0 := by
  let ν' := Function.update ν i (ν i + 1)
  have hν'_lt : (1 + θ) * (multiNorm ν' : ℝ) < α := by
    rw [show multiNorm ν' = multiNorm ν + 1 from multiNorm_update_succ_sp ν i]; push_cast; exact hν
  obtain ⟨hex_ν', _⟩ := (localSpatialPart1Qual_iff B Ω θ α u).mp hu_sp ν' hν'_lt
  obtain ⟨heq_ν', hdiff_ν⟩ := xBiDifferentiableAt_partialXB_of_eq_zero_lt h0 hex_ν'
  rw [heq_ν']
  simpa only [XBiDeriv_apply, XBDeriv_def, expXB_def] using
    ((xBiDifferentiableAt_def B i (partialXB B ν u) z).mp (hdiff_ν z hz)).hasDerivAt

private lemma hasDerivAt_partialXB {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u) :
    ∀ (n : ℕ) (γ : Fin d → ℕ), multiNorm γ ≤ n →
      (1 + θ) * ((multiNorm γ : ℝ) + 1) < α → ∀ (i : Fin d) {z : KolmogorovGroup B.toCLM},
        z ∈ Ω →
        HasDerivAt (fun r : ℝ ↦ partialXB B γ u ⟨z.t, (z.ξ.1 + r • coordBasis i, z.ξ.2)⟩)
          (partialXB B (Function.update γ i (γ i + 1)) u z) 0 := by
  intro n; induction n with
  | zero =>
    intro γ hγ_le hγ_lt i z hz
    have h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → γ p = 0 := fun p _ ↦ by
      have hp_le : γ p ≤ multiNorm γ := by
        rw [multiNorm_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
      omega
    exact hasDerivAt_partialXB_base hu_sp γ i h0 hγ_lt hz
  | succ n ih =>
    intro γ hγ_le hγ_lt i z hz
    let S := Finset.univ.filter (fun p : Fin d ↦ (p : ℕ) < (i : ℕ) ∧ γ p ≠ 0)
    by_cases hS : S.Nonempty
    · let q := S.min' hS
      have hq_mem := Finset.min'_mem S hS
      have hqi : (q : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hq_mem).2.1
      have hq_ne : γ q ≠ 0 := (Finset.mem_filter.mp hq_mem).2.2
      have hqi_ne : q ≠ i := Fin.ne_of_val_ne hqi.ne
      let γ₁ := Function.update γ q (γ q - 1)
      let μ := Function.update γ₁ i (γ₁ i + 1)
      let γ' := Function.update γ i (γ i + 1)
      have hγ₁_norm : multiNorm γ₁ + 1 = multiNorm γ :=
        multiNorm_update_pred_sp (Nat.one_le_iff_ne_zero.mpr hq_ne)
      have hγ₁_lt : (1 + θ) * ((multiNorm γ₁ : ℝ) + 1) < α := by
        have hcast : (multiNorm γ₁ : ℝ) + 1 = (multiNorm γ : ℝ) := by exact_mod_cast hγ₁_norm
        rw [hcast]; linarith
      have hγ₁_upd : Function.update γ₁ q (γ₁ q + 1) = γ := funext fun p ↦ by
        by_cases hpq : p = q
        · subst hpq; simp only [γ₁, Function.update_self]; omega
        · simp [γ₁, Function.update_of_ne hpq]
      have hμ_upd : Function.update μ q (μ q + 1) = γ' := funext fun p ↦ by
        by_cases hpq : p = q
        · subst hpq
          simp only [μ, γ', γ₁, Function.update_self, Function.update_of_ne hqi_ne]; omega
        · by_cases hpi : p = i
          · subst hpi; simp only [μ, γ', γ₁, Function.update_of_ne hpq, Function.update_self]
          · simp [μ, γ', γ₁, Function.update_of_ne hpq, Function.update_of_ne hpi]
      have hμ_0 : ∀ p : Fin d, (p : ℕ) < (q : ℕ) → μ p = 0 := fun p hpq ↦ by
        have hnp : p ∉ S := fun hm ↦ Nat.not_le_of_gt hpq (Finset.min'_le S p hm)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnp
        simp [μ, γ₁, Function.update_of_ne (Fin.ne_of_val_ne (hpq.trans hqi).ne),
          Function.update_of_ne (Fin.ne_of_val_ne hpq.ne), hnp (hpq.trans hqi)]
      have hμ_lt : (1 + θ) * ((multiNorm μ : ℝ) + 1) < α := by
        rw [multiNorm_update_succ_sp γ₁ i, show multiNorm γ₁ + 1 = multiNorm γ from hγ₁_norm]
        exact hγ_lt
      have hγ'_lt : (1 + θ) * (multiNorm γ' : ℝ) < α := by
        rw [show multiNorm γ' = multiNorm γ + 1 from multiNorm_update_succ_sp γ i]
        push_cast; exact hγ_lt
      let U_x : Set (VecSpace d) :=
        {x' : VecSpace d | (⟨z.t, (x', z.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
      have hmk_cont : Continuous fun x' : VecSpace d ↦
          (⟨z.t, (x', z.ξ.2)⟩ : KolmogorovGroup B.toCLM) :=
        continuous_kolmogorov_mk_sp continuous_const (continuous_id.prodMk continuous_const)
      have hU_open : IsOpen U_x := hΩ.preimage hmk_cont
      obtain ⟨R₀, hR₀, hR₀_ball⟩ := Metric.isOpen_iff.mp hU_open z.ξ.1 (by simpa [U_x] using hz)
      let R : ℝ := R₀ / 3; have hR : 0 < R := by dsimp [R]; positivity
      have hmem : ∀ s t : ℝ, |s| < R → |t| < R →
          (⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩ :
            KolmogorovGroup B.toCLM) ∈ Ω := fun s t hs ht ↦ hR₀_ball <| by
        rw [Metric.mem_ball, dist_eq_norm, show z.ξ.1 + s • coordBasis q + t • coordBasis i -
            z.ξ.1 = s • coordBasis q + t • coordBasis i by abel]
        calc ‖s • coordBasis q + t • coordBasis i‖
          _ ≤ ‖s • coordBasis q‖ + ‖t • coordBasis i‖ := norm_add_le _ _
          _ = |s| + |t| := by simp [norm_smul, Real.norm_eq_abs, norm_coordBasis]
          _ < R₀ := by dsimp [R] at hs ht; linarith
      let φ : ℝ → ℝ → ℝ := fun s t ↦
        partialXB B γ₁ u ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
      let φs : ℝ → ℝ → ℝ := fun s t ↦
        partialXB B γ u ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
      let φt : ℝ → ℝ → ℝ := fun s t ↦
        partialXB B μ u ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
      let ψ : ℝ → ℝ → ℝ := fun s t ↦
        partialXB B γ' u ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
      have hφt : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φ s r) (φt s t) t :=
        fun s t hs ht ↦ by
          let pt : KolmogorovGroup B.toCLM :=
            ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
          have hd0 : HasDerivAt (fun r ↦ partialXB B γ₁ u
              ⟨pt.t, (pt.ξ.1 + r • coordBasis i, pt.ξ.2)⟩) (φt s t) ((-t) + t) := by
            rw [neg_add_cancel]; exact ih γ₁ (by omega) hγ₁_lt i (hmem s t hs ht)
          have hd : HasDerivAt (fun r : ℝ ↦ (-t) + r) 1 t := by
            simpa using (hasDerivAt_id t).const_add (-t)
          refine ((hd0.comp t hd).congr_deriv (mul_one _)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦
              congrArg (partialXB B γ₁ u) (KolmogorovGroup.ext ?_ (Prod.ext ?_ ?_)))
          · simp [pt]
          · simp only [pt, add_assoc, ← add_smul, add_neg_cancel_left]
          · simp [pt]
      have hφs : ∀ t : ℝ, |t| < R → HasDerivAt (fun r ↦ φ r t) (φs 0 t) 0 := fun t ht ↦ by
        have hw := ih γ₁ (by omega) hγ₁_lt q (by simpa using hmem 0 t (by simpa using hR) ht)
        rw [hγ₁_upd] at hw
        have hderiv_eq : φs 0 t = partialXB B γ u ⟨z.t, (z.ξ.1 + t • coordBasis i, z.ξ.2)⟩ := by
          simp [φs, zero_smul, add_zero]
        rw [hderiv_eq]
        refine hw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only [φ]
        congr 1; exact KolmogorovGroup.ext rfl (Prod.ext
          (add_right_comm z.ξ.1 (r • coordBasis q) (t • coordBasis i)) rfl)
      have hψ : ∀ s t : ℝ, |s| < R → |t| < R → HasDerivAt (fun r ↦ φt r t) (ψ s t) s :=
        fun s t hs ht ↦ by
          let pt : KolmogorovGroup B.toCLM :=
            ⟨z.t, (z.ξ.1 + s • coordBasis q + t • coordBasis i, z.ξ.2)⟩
          have hd0 : HasDerivAt (fun r ↦ partialXB B μ u
              ⟨pt.t, (pt.ξ.1 + r • coordBasis q, pt.ξ.2)⟩) (ψ s t) ((-s) + s) := by
            rw [neg_add_cancel]
            have hw := hasDerivAt_partialXB_base hu_sp μ q hμ_0 hμ_lt (hmem s t hs ht)
            rwa [hμ_upd] at hw
          have hd : HasDerivAt (fun r : ℝ ↦ (-s) + r) 1 s := by
            simpa using (hasDerivAt_id s).const_add (-s)
          refine ((hd0.comp s hd).congr_deriv (mul_one _)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦
              congrArg (partialXB B μ u) (KolmogorovGroup.ext ?_ (Prod.ext ?_ ?_)))
          · simp [pt]
          · simp only [pt]
            rw [add_right_comm (z.ξ.1 + s • coordBasis q) (t • coordBasis i),
              add_assoc z.ξ.1 (s • coordBasis q), ← add_smul, add_neg_cancel_left]
          · simp [pt]
      have hψ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (0, 0) := by
        have hmap : Continuous fun p : ℝ × ℝ ↦
            (⟨z.t, (z.ξ.1 + p.1 • coordBasis q + p.2 • coordBasis i, z.ξ.2)⟩ :
              KolmogorovGroup B.toCLM) :=
          continuous_kolmogorov_mk_sp continuous_const
            (((continuous_const.add (continuous_fst.smul continuous_const)).add
              (continuous_snd.smul continuous_const)).prodMk continuous_const)
        have hc := continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hγ'_lt)
          ((localSpatialPart1Qual_iff B Ω θ α u).mp hu_sp γ' hγ'_lt).2
        exact ((hc.continuousAt (hΩ.mem_nhds (by simpa using hz))).comp
          (by simpa using hmap.continuousAt)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hcl := clairaut_2d_ball hR hφt hφs hψ hψ_cont
      simpa [φs, ψ, zero_smul, add_zero] using hcl
    · have h0 : ∀ p : Fin d, (p : ℕ) < (i : ℕ) → γ p = 0 := fun p hp ↦ by
        by_contra hne; exact hS ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, hne⟩⟩
      exact hasDerivAt_partialXB_base hu_sp γ i h0 hγ_lt hz

/-- Spatial coordinate derivative update rule $X_{B, i} (\partial_x^\gamma u) =
\partial_x^{\gamma + e_i} u$ on open $\Omega$ under `LocalSpatialPart1Qual`. -/
theorem XBiDeriv_partialXB_eq_update {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    (γ : Fin d → ℕ) (hγ : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α) (i : Fin d)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    XBiDeriv B i (partialXB B γ u) z = partialXB B (Function.update γ i (γ i + 1)) u z := by
  rw [XBiDeriv_apply, XBDeriv_def]
  exact (hasDerivAt_partialXB hB hΩ hθ hu_sp (multiNorm γ) γ le_rfl hγ i hz).deriv

private lemma hasFDerivAt_partialXB {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    (γ : Fin d → ℕ) (hγ : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α) (t₀ : ℝ) (v₀ x : VecSpace d)
    (hx : (⟨t₀, (x, v₀)⟩ : KolmogorovGroup B.toCLM) ∈ Ω) :
    HasFDerivAt (fun y : VecSpace d ↦ partialXB B γ u ⟨t₀, (y, v₀)⟩)
      (∑ i : Fin d, (partialXB B (Function.update γ i (γ i + 1)) u ⟨t₀, (x, v₀)⟩) •
        (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) x := by
  let U_x : Set (VecSpace d) :=
    {y : VecSpace d | (⟨t₀, (y, v₀)⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
  have hmk_cont : Continuous fun y : VecSpace d ↦
      (⟨t₀, (y, v₀)⟩ : KolmogorovGroup B.toCLM) :=
    continuous_kolmogorov_mk_sp continuous_const (continuous_id.prodMk continuous_const)
  have hU_open : IsOpen U_x := hΩ.preimage hmk_cont
  refine hasFDerivAt_vecSpace_open hU_open
    (g := fun y : VecSpace d ↦ partialXB B γ u ⟨t₀, (y, v₀)⟩)
    (gi := fun i y ↦ partialXB B (Function.update γ i (γ i + 1)) u ⟨t₀, (y, v₀)⟩)
    (fun i y hy ↦ hasDerivAt_partialXB hB hΩ hθ hu_sp (multiNorm γ) γ le_rfl hγ i hy)
    (fun i ↦ ?_) hx
  have hi_lt : (1 + θ) * (multiNorm (Function.update γ i (γ i + 1)) : ℝ) < α := by
    rw [multiNorm_update_succ_sp]; push_cast; exact hγ
  exact (continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hi_lt)
    (((localSpatialPart1Qual_iff B Ω θ α u).mp hu_sp _ hi_lt).2)).comp
    hmk_cont.continuousOn fun _ hy ↦ hy

/-- Local spatial $C^m$ regularity on the open slice $\{x \mid (t_0, x, v_0) \in \Omega\}$ for
$(1 + \vartheta)m < \alpha$ under `LocalSpatialPart1Qual`. -/
theorem contDiffOn_spatial_of_localSpatialPart1 {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    (m : ℕ) (hm : (1 + θ) * (m : ℝ) < α) (t₀ : ℝ) (v₀ : VecSpace d) :
    ContDiffOn ℝ m (fun x : VecSpace d ↦ u ⟨t₀, (x, v₀)⟩)
      {x : VecSpace d | (⟨t₀, (x, v₀)⟩ : KolmogorovGroup B.toCLM) ∈ Ω} := by
  let U_x : Set (VecSpace d) :=
    {x : VecSpace d | (⟨t₀, (x, v₀)⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
  have hmk_cont : Continuous fun y : VecSpace d ↦
      (⟨t₀, (y, v₀)⟩ : KolmogorovGroup B.toCLM) :=
    continuous_kolmogorov_mk_sp continuous_const (continuous_id.prodMk continuous_const)
  have hU_open : IsOpen U_x := hΩ.preimage hmk_cont
  suffices hgen : ∀ (k : ℕ) (γ : Fin d → ℕ),
      (1 + θ) * ((multiNorm γ : ℝ) + (k : ℝ)) < α →
      ContDiffOn ℝ k (fun x : VecSpace d ↦ partialXB B γ u ⟨t₀, (x, v₀)⟩) U_x by
    simpa [partialXB_zero_idx] using hgen m 0 (by simpa using hm)
  intro k; induction k with
  | zero =>
    intro γ hγ; simp only [Nat.cast_zero, add_zero] at hγ; rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_of_inLocalIntrinsicHolder hB hΩ hθ (sub_pos.mpr hγ)
      (((localSpatialPart1Qual_iff B Ω θ α u).mp hu_sp γ hγ).2)).comp
      hmk_cont.continuousOn fun _ hx ↦ hx
  | succ k ih =>
    intro γ hγ
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hU_open.uniqueDiffOn]
    have hγ1 : (1 + θ) * ((multiNorm γ : ℝ) + 1) < α := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have : (0 : ℝ) < 1 + θ := by linarith
      nlinarith
    have hfd := fun x hx ↦ hasFDerivAt_partialXB hB hΩ hθ hu_sp γ hγ1 t₀ v₀ x hx
    refine ⟨fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt,
      fun htop ↦ absurd htop (by simp), ?_⟩
    have hcongr : ContDiffOn ℝ k
        (fun x : VecSpace d ↦ ∑ i : Fin d,
          (partialXB B (Function.update γ i (γ i + 1)) u ⟨t₀, (x, v₀)⟩) •
            (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) U_x := by
      refine ContDiffOn.sum fun i _ ↦ ?_
      have hi_lt : (1 + θ) * ((multiNorm (Function.update γ i (γ i + 1)) : ℝ) + (k : ℝ)) < α := by
        rw [multiNorm_update_succ_sp]; push_cast at hγ ⊢; linarith
      exact (ih (Function.update γ i (γ i + 1)) hi_lt).smul contDiffOn_const
    refine hcongr.congr fun x hx ↦ ?_
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hx) (hfd x hx).differentiableAt,
      (hfd x hx).fderiv]

private def spatialDirTermLoc (B : BlockDrift d) (k : ℕ) (h : VecSpace d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) : ℝ :=
  ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun γ ↦ multiNorm γ = k),
    ((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * partialXB B γ u z

private lemma spatialDirTermLoc_zero (B : BlockDrift d) (h : VecSpace d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z : KolmogorovGroup B.toCLM) :
    spatialDirTermLoc B 0 h u z = u z := by
  have hfilt : (Finset.Iic (fun _ : Fin d ↦ 0)).filter (fun γ ↦ multiNorm γ = 0) = {0} := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, multiNorm_apply]
    exact ⟨fun hγ ↦ funext fun i ↦ Finset.sum_eq_zero_iff.mp hγ.2 i (Finset.mem_univ i),
      fun h0 ↦ by subst h0; simp⟩
  rw [spatialDirTermLoc, hfilt, Finset.sum_singleton, partialXB_zero_idx]; simp

private lemma mem_Iic_update_sub_spatial_loc {k : ℕ} {γ : Fin d → ℕ}
    (hγ_norm : multiNorm γ = k + 1) {i : Fin d} (hγi : 1 ≤ γ i) :
    Function.update γ i (γ i - 1) ∈
      (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k) := by
  have hmn := multiNorm_update_pred_sp hγi
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_, by omega⟩
  by_cases hji : j = i
  · subst hji
    have hle : γ j ≤ multiNorm γ := by
      rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [Function.update_self]; dsimp only; omega
  · rw [Function.update_of_ne hji]
    have hadd := Finset.add_le_sum (fun l _ ↦ Nat.zero_le (γ l))
      (Finset.mem_univ j) (Finset.mem_univ i) hji
    simp only [multiNorm_apply] at hγ_norm; dsimp only; omega

private lemma sum_partial_update_eq_loc (k : ℕ) (h : VecSpace d) (D : (Fin d → ℕ) → ℝ) :
    ∑ β ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k),
      ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        ∑ i : Fin d, h.ofLp i * D (Function.update β i (β i + 1)) =
    ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ k + 1)).filter (fun γ ↦ multiNorm γ = k + 1),
      (((k + 1).factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ := by
  let S_prev := (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k)
  let S_curr := (Finset.Iic (fun _ : Fin d ↦ k + 1)).filter (fun γ ↦ multiNorm γ = k + 1)
  have hterm : ∀ (i : Fin d) (β : Fin d → ℕ),
      h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        D (Function.update β i (β i + 1))) =
      (((k.factorial : ℝ) * ((Function.update β i (β i + 1) i : ℕ) : ℝ)) /
          (multiFactorial (Function.update β i (β i + 1)) : ℝ)) *
        multiPow h (Function.update β i (β i + 1)) * D (Function.update β i (β i + 1)) := by
    intro i β
    have hfac_ne : (multiFactorial β : ℝ) ≠ 0 := by
      rw [multiFactorial_apply]
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (β j)
    have hb1_ne : ((β i + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
    rw [multiFactorial_update_succ_sp, multiPow_update_succ_sp, Function.update_self]
    push_cast; field_simp [hfac_ne, hb1_ne]
  have hinner : ∀ i : Fin d,
      ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          D (Function.update β i (β i + 1))) =
      ∑ γ ∈ S_curr, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * D γ := fun i ↦ Eq.symm <| Finset.sum_bij_ne_zero
    (fun γ _ _ ↦ Function.update γ i (γ i - 1))
    (fun γ hγ hne ↦ mem_Iic_update_sub_spatial_loc (Finset.mem_filter.mp hγ).2
      (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hne))
    (fun γ₁ _ h1 γ₂ _ h2 heq ↦ funext fun j ↦ by
      have h10 : γ₁ i ≠ 0 := fun h0 ↦ by simp [h0] at h1
      have h20 : γ₂ i ≠ 0 := fun h0 ↦ by simp [h0] at h2
      by_cases hji : j = i
      · subst hji; have := congrFun heq j; simp only [Function.update_self] at this; omega
      · simpa [Function.update_of_ne hji] using congrFun heq j)
    (fun β hβ hne ↦ by
      obtain ⟨hβ_le, hβ_norm⟩ := Finset.mem_filter.mp hβ; rw [Finset.mem_Iic] at hβ_le
      refine ⟨Function.update β i (β i + 1),
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun j ↦ ?_,
          by rw [multiNorm_update_succ_sp, hβ_norm]⟩,
        fun h0 ↦ hne (hterm i β ▸ h0), funext fun j ↦ ?_⟩
      · have hle := hβ_le j; dsimp only at hle
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; omega
        · simp only [Function.update_of_ne hji]; omega
      · by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji])
    (fun γ _ hne ↦ by
      have hγ0 : γ i ≠ 0 := fun h0 ↦ by simp [h0] at hne
      have hback : Function.update (Function.update γ i (γ i - 1)) i
          (Function.update γ i (γ i - 1) i + 1) = γ := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hji]
      rw [hterm i (Function.update γ i (γ i - 1)), hback])
  calc ∑ β ∈ S_prev, ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
        ∑ i : Fin d, h.ofLp i * D (Function.update β i (β i + 1))
    _ = ∑ i : Fin d, ∑ β ∈ S_prev, h.ofLp i * (((k.factorial : ℝ) /
          (multiFactorial β : ℝ)) * multiPow h β * D (Function.update β i (β i + 1))) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    _ = ∑ γ ∈ S_curr, ∑ i : Fin d, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
          multiPow h γ * D γ := by rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
    _ = ∑ γ ∈ S_curr, (((k + 1).factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ := by
        refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        have hcast : (∑ i : Fin d, (γ i : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
          rw [← Nat.cast_sum, ← multiNorm_apply, (Finset.mem_filter.mp hγ).2]
        have hpull : (∑ i : Fin d, (((k.factorial : ℝ) * (γ i : ℝ)) / (multiFactorial γ : ℝ)) *
            multiPow h γ * D γ) = (∑ i : Fin d, (γ i : ℝ)) *
            (((k.factorial : ℝ) / (multiFactorial γ : ℝ)) * multiPow h γ * D γ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, hcast]; push_cast [Nat.factorial_succ]; ring

private lemma hasDerivAt_spatialDirTermLoc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    {k : ℕ} (hk : (1 + θ) * ((k + 1 : ℕ) : ℝ) < α) (h : VecSpace d)
    {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    HasDerivAt (fun s : ℝ ↦ spatialDirTermLoc B k h u ⟨z.t, (z.ξ.1 + s • h, z.ξ.2)⟩)
      (spatialDirTermLoc B (k + 1) h u z) 0 := by
  have hterm_der : ∀ β ∈ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun β ↦ multiNorm β = k),
      HasDerivAt (fun s : ℝ ↦ ((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          partialXB B β u ⟨z.t, (z.ξ.1 + s • h, z.ξ.2)⟩)
        (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β *
          ∑ i : Fin d, h.ofLp i * partialXB B (Function.update β i (β i + 1)) u z) 0 :=
    fun β hβ ↦ by
      have hβ_lt : (1 + θ) * ((multiNorm β : ℝ) + 1) < α := by
        rw [(Finset.mem_filter.mp hβ).2]; push_cast at hk ⊢; exact hk
      have hfd : HasFDerivAt (fun y : VecSpace d ↦ partialXB B β u ⟨z.t, (y, z.ξ.2)⟩)
          (∑ i : Fin d, (partialXB B (Function.update β i (β i + 1)) u ⟨z.t, (z.ξ.1, z.ξ.2)⟩) •
            (EuclideanSpace.proj i : VecSpace d →L[ℝ] ℝ)) (z.ξ.1 + (0 : ℝ) • h) := by
        simpa using hasFDerivAt_partialXB hB hΩ hθ hu_sp β hβ_lt z.t z.ξ.2 z.ξ.1 hz
      have hline : HasDerivAt (fun s : ℝ ↦ z.ξ.1 + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z.ξ.1
      have hcomp := hfd.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.comp_def, sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
        mul_comm (partialXB B _ u z)] at hcomp
      exact hcomp.const_mul (((k.factorial : ℝ) / (multiFactorial β : ℝ)) * multiPow h β)
  exact (HasDerivAt.fun_sum hterm_der).congr_deriv
    (sum_partial_update_eq_loc k h (fun γ ↦ partialXB B γ u z))

private lemma spatialDirTermLoc_hasDerivAt {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    {m : ℕ} (hm : (1 + θ) * (m : ℝ) < α) (h : VecSpace d) (z₁ : KolmogorovGroup B.toCLM)
    {k : ℕ} (hk : k < m) {s : ℝ}
    (hs : (⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω) :
    HasDerivAt (fun r : ℝ ↦ spatialDirTermLoc B k h u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩)
      (spatialDirTermLoc B (k + 1) h u ⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩) s := by
  have hk_lt : (1 + θ) * ((k + 1 : ℕ) : ℝ) < α := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    nlinarith
  have hd0 : HasDerivAt (fun r : ℝ ↦ spatialDirTermLoc B k h u
      ⟨z₁.t, (z₁.ξ.1 + s • h + r • h, z₁.ξ.2)⟩)
      (spatialDirTermLoc B (k + 1) h u ⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩) ((-s) + s) := by
    rw [neg_add_cancel]
    exact hasDerivAt_spatialDirTermLoc hB hΩ hθ hu_sp hk_lt h hs
  have hd : HasDerivAt (fun r : ℝ ↦ (-s) + r) 1 s := by
    simpa using (hasDerivAt_id s).const_add (-s)
  refine ((hd0.comp s hd).congr_deriv (mul_one _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ congrArg (spatialDirTermLoc B k h u)
      (KolmogorovGroup.ext rfl (Prod.ext ?_ rfl)))
  simp only [add_assoc, ← add_smul, add_neg_cancel_left]

private lemma spatialDirTermLoc_iteratedDeriv {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ α : ℝ} (hθ : 0 < θ)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    {m : ℕ} (hm : (1 + θ) * (m : ℝ) < α) (h : VecSpace d) (z₁ : KolmogorovGroup B.toCLM) :
    ∀ {k : ℕ} (_hk : k ≤ m) {s : ℝ}
      (_hs : (⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω),
      iteratedDeriv k (fun r ↦ u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩) s =
        spatialDirTermLoc B k h u ⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩
  | 0, _, _, _ => by simp [iteratedDeriv_zero, spatialDirTermLoc_zero]
  | k + 1, hk, s, hs => by
    have hI : IsOpen
        {r : ℝ | (⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω} :=
      hΩ.preimage (continuous_kolmogorov_mk_sp continuous_const
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
    have hev : iteratedDeriv k (fun r ↦ u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩) =ᶠ[𝓝 s]
        fun r ↦ spatialDirTermLoc B k h u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩ := by
      filter_upwards [hI.mem_nhds hs] with r hr
      exact spatialDirTermLoc_iteratedDeriv hB hΩ hθ hu_sp hm h z₁ (Nat.le_of_succ_le hk) hr
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (spatialDirTermLoc_hasDerivAt hB hΩ hθ hu_sp hm h z₁ (Nat.lt_of_succ_le hk) hs).deriv

private lemma sum_spatialDirTermLoc_eq (B : BlockDrift d) (m : ℕ) (h : VecSpace d)
    (u : KolmogorovGroup B.toCLM → ℝ) (z₁ : KolmogorovGroup B.toCLM) :
    ∑ k ∈ Finset.range (m + 1), (1 / (k.factorial : ℝ)) * spatialDirTermLoc B k h u z₁ =
      ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
        (partialXB B γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ := by
  have hpart : (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m) =
      (Finset.range (m + 1)).biUnion
        (fun k ↦ (Finset.Iic (fun _ : Fin d ↦ k)).filter (fun γ ↦ multiNorm γ = k)) := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨fun ⟨_, h2⟩ ↦ ⟨multiNorm γ, Nat.lt_succ_of_le h2, ⟨fun j ↦ ?_, rfl⟩⟩,
      fun ⟨k, hk, h1, h2⟩ ↦
        ⟨fun j ↦ (h1 j).trans (Nat.le_of_lt_succ hk), h2 ▸ Nat.le_of_lt_succ hk⟩⟩
    rw [multiNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun γ h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spatialDirTermLoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac_ne]

private lemma ceil_decomp_loc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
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

/-- Factored local spatial multi-index Taylor remainder bound under `LocalSpatialPart1Qual` and a
uniform `M_bnd`-scaled top-order spatial increment bound along `[0, 1]`. -/
theorem abs_sub_taylorXB_of_step {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₁ : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) (hK₁Ω : K₁ ⊆ Ω)
    {θ α M_bnd : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hM : 0 ≤ M_bnd)
    {u : KolmogorovGroup B.toCLM → ℝ} (hu_sp : LocalSpatialPart1Qual B Ω θ α u)
    {z₁ z : KolmogorovGroup B.toCLM} (ht : z₁.t = z.t) (hv : z₁.ξ.2 = z.ξ.2)
    (hseg : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (⟨z₁.t, (z₁.ξ.1 + s • (z.ξ.1 - z₁.ξ.1), z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ K₁)
    (hinc : ∀ γ : Fin d → ℕ, multiNorm γ = Nat.ceil (α / (1 + θ)) - 1 →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        |partialXB B γ u ⟨z₁.t, (z₁.ξ.1 + s • (z.ξ.1 - z₁.ξ.1), z₁.ξ.2)⟩ -
            partialXB B γ u z₁| ≤
          M_bnd * ‖s • (z.ξ.1 - z₁.ξ.1)‖ ^
            ((α - (1 + θ) * ((Nat.ceil (α / (1 + θ)) - 1 : ℕ) : ℝ)) / (1 + θ))) :
    |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α / (1 + θ)) - 1)).filter
        (fun γ ↦ multiNorm γ ≤ Nat.ceil (α / (1 + θ)) - 1),
      (partialXB B γ u z₁ / (multiFactorial γ : ℝ)) * multiPow (z.ξ.1 - z₁.ξ.1) γ| ≤
      (∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ Nat.ceil (α / (1 + θ)) - 1)).filter
          (fun γ ↦ multiNorm γ = Nat.ceil (α / (1 + θ)) - 1),
        ((1 : ℝ) / (multiFactorial γ : ℝ))) * M_bnd * ‖z.ξ.1 - z₁.ξ.1‖ ^ (α / (1 + θ)) := by
  let m := Nat.ceil (α / (1 + θ)) - 1
  let S_m := (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ = m)
  by_cases hα1 : α ≤ 1 + θ
  · have hm0 : m = 0 := by
      have : Nat.ceil (α / (1 + θ)) ≤ 1 :=
        Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one (by linarith)]; exact hα1)
      dsimp [m]; omega
    have hfilt : (Finset.Iic (fun _ : Fin d ↦ 0)).filter (fun γ ↦ multiNorm γ ≤ 0) = {0} := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun hγ ↦ funext fun i ↦ Nat.le_zero.mp (hγ.1 i), fun h0 ↦ by subst h0; simp⟩
    have hSm0 : S_m = {0} := by
      rw [show S_m = (Finset.Iic (fun _ : Fin d ↦ 0)).filter (fun γ ↦ multiNorm γ = 0) by
        simp [S_m, hm0]]
      ext γ; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton, multiNorm_apply]
      exact ⟨fun hγ ↦ funext fun i ↦ Nat.le_zero.mp (hγ.1 i), fun h0 ↦ by subst h0; simp⟩
    have hsum1 : ∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ)) = 1 := by
      rw [hSm0, Finset.sum_singleton, multiFactorial_apply]; simp
    rw [hsum1, one_mul, show Nat.ceil (α / (1 + θ)) - 1 = m from rfl, hm0, hfilt,
      Finset.sum_singleton, partialXB_zero_idx, multiFactorial_apply, multiPow_apply]
    simp only [Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, div_one,
      pow_zero, mul_one]
    have hpt := hinc 0 (by
      rw [multiNorm_apply]; simp only [Pi.zero_apply, Finset.sum_const_zero]; exact hm0.symm)
      1 ⟨zero_le_one, le_rfl⟩
    have hz_eq : (⟨z₁.t, (z₁.ξ.1 + (z.ξ.1 - z₁.ξ.1), z₁.ξ.2)⟩ :
        KolmogorovGroup B.toCLM) = z := by ext <;> simp [ht, hv]
    have hm_val : Nat.ceil (α / (1 + θ)) - 1 = 0 := hm0
    simp only [partialXB_zero_idx, one_smul] at hpt
    rw [hz_eq, hm_val, Nat.cast_zero, mul_zero, sub_zero] at hpt
    exact hpt
  · have h1θ_α : 1 + θ < α := lt_of_not_ge hα1
    obtain ⟨_, hγ0, _, hαX⟩ := ceil_decomp_loc hα (by linarith : 0 < 1 + θ)
    let γX := α - (1 + θ) * (m : ℝ)
    have hm_pos : 1 ≤ m := by
      have hge : 2 ≤ Nat.ceil (α / (1 + θ)) := Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by
        rw [Nat.cast_one, one_lt_div (by linarith)]; exact h1θ_α))
      dsimp [m]; omega
    have hm_lt : (1 + θ) * (m : ℝ) < α := by linarith [hγ0]
    let h : VecSpace d := z.ξ.1 - z₁.ξ.1
    by_cases hh : h = 0
    · have hz_eq : z = z₁ := by ext <;> simp [ht.symm, hv.symm, sub_eq_zero.mp hh]
      subst hz_eq
      have h0_mem : (0 : Fin d → ℕ) ∈
          (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (fun _ ↦ Nat.zero_le _), by simp⟩
      have hsum_eq : ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
            (partialXB B γ u z / (multiFactorial γ : ℝ)) * multiPow (z.ξ.1 - z.ξ.1) γ = u z := by
        rw [sub_self, ← Finset.add_sum_erase _ _ h0_mem, Finset.sum_eq_zero fun γ hγ ↦ by
            rw [multiPow_zero_sp, ite_eq_right_iff.mpr fun h0 ↦
              absurd h0 (Finset.mem_erase.mp hγ).1, mul_zero],
          add_zero, partialXB_zero_idx, multiFactorial_apply, multiPow_apply]; simp
      change |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
          (partialXB B γ u z / (multiFactorial γ : ℝ)) * multiPow (z.ξ.1 - z.ξ.1) γ| ≤ _
      rw [hsum_eq, sub_self, abs_zero, sub_self, norm_zero,
        Real.zero_rpow (div_pos hα (by linarith)).ne', mul_zero]
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      obtain ⟨p, hp⟩ : ∃ p : ℕ, m = p + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hp_lt : (1 + θ) * (p : ℝ) < α := by
        have : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : p ≤ m)
        nlinarith
      have hm_lt' : (1 + θ) * ((p + 1 : ℕ) : ℝ) < α := by rwa [← hp]
      let g : ℝ → ℝ := fun r ↦ u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩
      let I : Set ℝ :=
        {r : ℝ | (⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω}
      have hI_open : IsOpen I := hΩ.preimage (continuous_kolmogorov_mk_sp continuous_const
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
      have huI : Set.uIcc (0 : ℝ) 1 ⊆ I := fun s hs ↦ hK₁Ω (hseg s hs)
      have hmap : Set.MapsTo (fun r : ℝ ↦ z₁.ξ.1 + r • h) I
          {y : VecSpace d | (⟨z₁.t, (y, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω} :=
        fun _ hr ↦ hr
      have hg_cdOn : ContDiffOn ℝ p g I :=
        (contDiffOn_spatial_of_localSpatialPart1 hB hΩ hθ hu_sp p hp_lt z₁.t z₁.ξ.2).comp
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hmap
      have hcongr : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          iteratedDerivWithin p g (uIcc 0 1) =ᶠ[𝓝 s] iteratedDeriv p g := fun s hs ↦ by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
        have hyc : y ∈ uIcc (0 : ℝ) 1 :=
          (Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self hy
        exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
          (hg_cdOn.contDiffAt (hI_open.mem_nhds (huI hyc))) hyc
      have hdiff_p : DifferentiableOn ℝ (iteratedDerivWithin p g (uIcc 0 1)) (uIoo 0 1) :=
        fun s hs ↦ by
          rw [uIoo_of_lt zero_lt_one] at hs
          have hs_mem : (⟨z₁.t, (z₁.ξ.1 + s • h, z₁.ξ.2)⟩ : KolmogorovGroup B.toCLM) ∈ Ω :=
            huI ((Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self hs)
          have hev_p : iteratedDeriv p g =ᶠ[𝓝 s]
              fun r ↦ spatialDirTermLoc B p h u ⟨z₁.t, (z₁.ξ.1 + r • h, z₁.ξ.2)⟩ := by
            filter_upwards [hI_open.mem_nhds hs_mem] with r hr
            exact spatialDirTermLoc_iteratedDeriv hB hΩ hθ hu_sp hm_lt' h z₁ (Nat.le_succ p) hr
          have hdm : DifferentiableAt ℝ (iteratedDeriv p g) s :=
            ((spatialDirTermLoc_hasDerivAt hB hΩ hθ hu_sp hm_lt' h z₁
              (Nat.lt_succ_self p) hs_mem).congr_of_eventuallyEq hev_p).differentiableAt
          exact (hdm.congr_of_eventuallyEq (hcongr s hs)).differentiableWithinAt
      obtain ⟨δ, hδ, hrem⟩ := taylor_mean_remainder_lagrange (x₀ := (0 : ℝ)) (x := 1) (n := p)
        zero_ne_one (hg_cdOn.mono huI) hdiff_p
      rw [uIoo_of_lt zero_lt_one] at hδ
      have htay_eq : taylorWithinEval g p (uIcc 0 1) 0 1 =
          ∑ k ∈ Finset.range (p + 1),
            (1 / (k.factorial : ℝ)) * spatialDirTermLoc B k h u z₁ := by
        rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_p : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (n := k)
            (uniqueDiffOn_uIcc zero_ne_one) ((hg_cdOn.of_le (Nat.cast_le.mpr hk_p)).contDiffAt
              (hI_open.mem_nhds (huI left_mem_uIcc))) left_mem_uIcc,
          spatialDirTermLoc_iteratedDeriv hB hΩ hθ hu_sp hm_lt' h z₁
            (Nat.le_succ_of_le hk_p) (huI left_mem_uIcc)]
        simp only [sub_zero, one_pow, mul_one, zero_smul, add_zero]; ring
      have hp1_rem : iteratedDerivWithin (p + 1) g (uIcc 0 1) δ =
          spatialDirTermLoc B (p + 1) h u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ := by
        have hδ_uIcc : δ ∈ uIcc (0 : ℝ) 1 :=
          (Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self hδ
        have hδ_nhds : uIcc (0 : ℝ) 1 ∈ 𝓝 δ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hδ)
          ((Set.uIcc_of_le (zero_le_one (α := ℝ))).symm ▸ Set.Ioo_subset_Icc_self)
        rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds hδ_nhds, (hcongr δ hδ).deriv_eq,
          ← iteratedDeriv_succ,
          spatialDirTermLoc_iteratedDeriv hB hΩ hθ hu_sp hm_lt' h z₁ le_rfl (huI hδ_uIcc)]
      have hsub_rem : u z -
          ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
            (partialXB B γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ =
          (1 / ((p + 1).factorial : ℝ)) *
            (spatialDirTermLoc B (p + 1) h u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ -
              spatialDirTermLoc B (p + 1) h u z₁) := by
        have hg1 : g 1 = u z := by
          dsimp [g, h]; congr 1; exact KolmogorovGroup.ext ht (Prod.ext (by simp) hv)
        rw [hp, ← sum_spatialDirTermLoc_eq B (p + 1) h u z₁, ← hg1, Finset.sum_range_succ,
          ← sub_sub, ← htay_eq, hrem, hp1_rem]
        simp only [sub_zero, one_pow, mul_one]; push_cast [Nat.factorial_succ]; ring
      have hrpow_tot : ‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ)) ≤ ‖h‖ ^ (α / (1 + θ)) := by
        have hδh : ‖δ • h‖ ^ (γX / (1 + θ)) ≤ ‖h‖ ^ (γX / (1 + θ)) := by
          rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
          exact Real.rpow_le_rpow (mul_nonneg hδ.1.le hh_pos.le)
            (mul_le_of_le_one_left hh_pos.le hδ.2.le) (div_pos hγ0 (by linarith)).le
        calc ‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ))
          _ ≤ ‖h‖ ^ m * ‖h‖ ^ (γX / (1 + θ)) :=
            mul_le_mul_of_nonneg_left hδh (pow_nonneg hh_pos.le _)
          _ = ‖h‖ ^ (α / (1 + θ)) := by
            rw [← Real.rpow_natCast ‖h‖ m, ← Real.rpow_add hh_pos]
            congr 1; field_simp [(by linarith : (0 : ℝ) < 1 + θ).ne']; linarith [hαX]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      change |u z - ∑ γ ∈ (Finset.Iic (fun _ : Fin d ↦ m)).filter (fun γ ↦ multiNorm γ ≤ m),
          (partialXB B γ u z₁ / (multiFactorial γ : ℝ)) * multiPow h γ| ≤ _
      rw [hsub_rem, abs_mul, abs_div, abs_one, Nat.abs_cast]
      calc (1 / ((p + 1).factorial : ℝ)) *
            |spatialDirTermLoc B (p + 1) h u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ -
              spatialDirTermLoc B (p + 1) h u z₁|
        _ ≤ (1 / (m.factorial : ℝ)) * ∑ γ ∈ S_m,
              ((m.factorial : ℝ) / (multiFactorial γ : ℝ)) * |multiPow h γ| *
                |partialXB B γ u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ - partialXB B γ u z₁| := by
          rw [← hp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simp only [spatialDirTermLoc, S_m, ← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity)])
        _ ≤ ∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ)) *
              (M_bnd * ‖h‖ ^ (α / (1 + θ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ ↦ ?_
          have hγ_norm : multiNorm γ = m := (Finset.mem_filter.mp hγ).2
          have hdiff := hinc γ hγ_norm δ (Set.Ioo_subset_Icc_self hδ)
          have hstep : |multiPow h γ| *
                |partialXB B γ u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ - partialXB B γ u z₁| ≤
              M_bnd * ‖h‖ ^ (α / (1 + θ)) := by
            have h1 := mul_le_mul (hγ_norm ▸ abs_multiPow_le h γ) hdiff
              (abs_nonneg _) (pow_nonneg hh_pos.le _)
            rw [show ‖h‖ ^ m * (M_bnd * ‖δ • h‖ ^ (γX / (1 + θ))) =
                M_bnd * (‖h‖ ^ m * ‖δ • h‖ ^ (γX / (1 + θ))) by ring] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hrpow_tot hM)
          rw [show (1 / (m.factorial : ℝ)) * ((m.factorial : ℝ) / (multiFactorial γ : ℝ) *
                |multiPow h γ| * |partialXB B γ u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ -
                  partialXB B γ u z₁|) =
                ((1 : ℝ) / (multiFactorial γ : ℝ)) * (|multiPow h γ| *
                  |partialXB B γ u ⟨z₁.t, (z₁.ξ.1 + δ • h, z₁.ξ.2)⟩ -
                    partialXB B γ u z₁|) by field_simp [hfac_ne]]
          exact mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (∑ γ ∈ S_m, ((1 : ℝ) / (multiFactorial γ : ℝ))) * M_bnd * ‖h‖ ^ (α / (1 + θ)) := by
          rw [← Finset.sum_mul, ← mul_assoc]

end Papers.arxiv_2309_16350
