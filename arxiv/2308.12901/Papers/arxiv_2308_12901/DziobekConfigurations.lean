module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.WintnerConley
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Dziobek Configurations, Brehm Pyramids, and Flat 5-Body Obstructions

Dziobek equations for rank-one shifted Wintner–Conley matrices and `(N - 2)`-dimensional central
configurations, cocircular 4-body radius bounds, Brehm's 3-dimensional 5-body pyramid existence,
uniqueness, and height bounds on arbitrary 2-planes in 3-dimensional real inner-product spaces,
non-vanishing of barycentric coordinates in flat rank-one 5-body central configurations, and the
cocircular square Brehm witness.

## Main declarations

- `Dynamics.rank_shiftedWintnerConley_eq_one_iff`, `Dynamics.isCentralConfig_and_rank_eq_one_iff`:
  equivalence between rank-one shifted Wintner–Conley central configurations and Dziobek's
  equations.
- `Dynamics.isCentralConfigWith_iff_dziobek_of_configDim_eq`,
  `Dynamics.isCentralConfig_iff_dziobek_of_configDim_eq`: Dziobek's equations for `(N - 2)`-
  dimensional central configurations (`2 ≤ N`).
- `Dynamics.dziobek_subconfig_of_delta_eq_zero`: equidistance and rank-one `(N - 1)`-body
  subconfiguration extracted from a vanishing barycentric weight `Δ k = 0`.
- `Dynamics.cocircular_four_centralConfig_radius_bounds`: `√2 * r < R < 2 * r` bounds for a
  cocircular 4-body central configuration.
- `Dynamics.brehm_pyramid_exists_unique`, `Dynamics.brehm_height_bounds`: existence, uniqueness
  up to reflection, and sharp height inequalities for 3-dimensional 5-body central configurations
  over a cocircular 4-body base in any 2-plane of a 3-dimensional real inner-product space.
- `Dynamics.not_flat_dziobek_five_of_delta_zero`, `Dynamics.dziobek_of_planar_five_rank_one`:
  impossibility of `Δ k = 0` in flat (`configDim ≤ 2`) rank-one 5-body central configurations.
- `Dynamics.exists_brehm_square_pyramid`: explicit 5-body central configuration over a unit square
  witnessing Brehm's pyramid construction.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex` (Section 4):
- Proposition 4.5: `Dynamics.rank_shiftedWintnerConley_eq_one_iff`,
  `Dynamics.isCentralConfig_and_rank_eq_one_iff`.
- Proposition 4.6: `Dynamics.isCentralConfigWith_iff_dziobek_of_configDim_eq`,
  `Dynamics.isCentralConfig_iff_dziobek_of_configDim_eq`.
- Proposition 4.7: `Dynamics.dziobek_subconfig_of_delta_eq_zero`.
- Proposition 4.8: `Dynamics.cocircular_four_centralConfig_radius_bounds`,
  `Dynamics.brehm_pyramid_exists_unique`, `Dynamics.brehm_height_bounds`.
- Proposition 4.9: `Dynamics.not_flat_dziobek_five_of_delta_zero`,
  `Dynamics.dziobek_of_planar_five_rank_one`.
- Cocircular square Brehm witness (Section 4):
  `Dynamics.exists_brehm_square_pyramid`.
-/

public section

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

namespace Dynamics

open scoped InnerProductSpace Matrix

section BarycentricKernel

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma finite_vectorSpan_range (q : Fin N → E) (i₀ : Fin N) :
    Module.Finite ℝ (vectorSpan ℝ (Set.range q)) := Module.Finite.iff_fg.mpr <| by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ q i₀]
  exact Submodule.fg_span (Set.finite_range _)

private def barycentricKernel (q : Fin N → E) : Submodule ℝ (Fin N → ℝ) where
  carrier := { Δ | ∑ i, Δ i = 0 ∧ ∑ i, Δ i • q i = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by rintro _ _ ⟨h1, h2⟩ ⟨h3, h4⟩; exact ⟨by simp [Finset.sum_add_distrib, h1, h3],
    by simp [add_smul, Finset.sum_add_distrib, h2, h4]⟩
  smul_mem' := by rintro r _ ⟨h1, h2⟩; exact ⟨by simp [← Finset.mul_sum, h1],
    by simp [mul_smul, ← Finset.smul_sum, h2]⟩

private lemma finrank_barycentricKernel (hN : 1 ≤ N) (q : Fin N → E) :
    Module.finrank ℝ (barycentricKernel q) + configDim q + 1 = N := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hfin_V := finite_vectorSpan_range q i₀
  let T : (Fin N → ℝ) →ₗ[ℝ] (ℝ × vectorSpan ℝ (Set.range q)) :=
    { toFun := fun Δ ↦ (∑ i, Δ i, ∑ i, Δ i • ⟨q i - q i₀, vsub_mem_vectorSpan ℝ
        (Set.mem_range_self i) (Set.mem_range_self i₀)⟩)
      map_add' := fun _ _ ↦ by ext <;> simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext <;> simp [mul_smul, ← Finset.mul_sum, ← Finset.smul_sum] }
  have hker : LinearMap.ker T = barycentricKernel q := by
    ext Δ
    simp only [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, T,
      LinearMap.coe_mk, AddHom.coe_mk, barycentricKernel, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    refine and_congr_right fun hsum ↦ ?_
    rw [Subtype.ext_iff, Submodule.coe_sum, ZeroMemClass.coe_zero]
    simp only [Submodule.coe_smul_of_tower, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum, zero_smul, sub_zero]
  have hrange : LinearMap.range T = ⊤ := by
    rw [eq_top_iff]; rintro ⟨s, ⟨v, hv⟩⟩ _
    have hV_eq := vectorSpan_range_eq_span_range_vsub_right ℝ q i₀
    have hv_sp : v ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ q i -ᵥ q i₀) := hV_eq ▸ hv
    have hmem_v : ∀ u ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ q i -ᵥ q i₀),
        ∀ hu : u ∈ vectorSpan ℝ (Set.range q), (0, (⟨u, hu⟩ : vectorSpan ℝ (Set.range q))) ∈
          LinearMap.range T := fun u hu_sp ↦ by
      induction hu_sp using Submodule.span_induction with
      | mem _ h =>
        intro _; obtain ⟨i, rfl⟩ := h
        exact ⟨Pi.single i 1 - Pi.single i₀ 1,
          by ext <;> simp [T, sub_smul, Finset.sum_sub_distrib]⟩
      | zero => intro _; exact ⟨0, map_zero T⟩
      | add x y hx hy ihx ihy =>
        intro _
        obtain ⟨Δ₁, h1⟩ := ihx (hV_eq.symm ▸ hx); obtain ⟨Δ₂, h2⟩ := ihy (hV_eq.symm ▸ hy)
        exact ⟨Δ₁ + Δ₂, by rw [map_add, h1, h2]; ext <;> simp⟩
      | smul r x hx ihx =>
        intro _
        obtain ⟨Δ, h⟩ := ihx (hV_eq.symm ▸ hx)
        exact ⟨r • Δ, by rw [map_smul, h]; ext <;> simp⟩
    have hmem_s : (s, (0 : vectorSpan ℝ (Set.range q))) ∈ LinearMap.range T :=
      ⟨Pi.single i₀ s, by ext <;> simp [T]⟩
    simpa using (LinearMap.range T).add_mem hmem_s (hmem_v v hv_sp hv)
  have hrn := T.finrank_range_add_finrank_ker
  rw [hrange, hker, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  rw [configDim_def]; omega

private lemma barycentric_eq_smul_of_configDim_eq (hN : 2 ≤ N) {q : Fin N → E}
    (hdim : configDim q = N - 2) {Δ₁ Δ₂ : Fin N → ℝ} (h1ne : Δ₁ ≠ 0)
    (h1s : ∑ i, Δ₁ i = 0) (h1q : ∑ i, Δ₁ i • q i = 0)
    (h2s : ∑ i, Δ₂ i = 0) (h2q : ∑ i, Δ₂ i • q i = 0) :
    ∃ c : ℝ, Δ₂ = c • Δ₁ := by
  have hfr := finrank_barycentricKernel (by omega) q
  have hker1 : Module.finrank ℝ (barycentricKernel q) = 1 := by omega
  have hspan_le : Submodule.span ℝ {Δ₁} ≤ barycentricKernel q :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨h1s, h1q⟩)
  have hspan_eq : Submodule.span ℝ {Δ₁} = barycentricKernel q :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton h1ne, hker1])
  have hmem2 : Δ₂ ∈ barycentricKernel q := ⟨h2s, h2q⟩
  rw [← hspan_eq] at hmem2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem2
  exact ⟨c, hc.symm⟩

end BarycentricKernel



section DziobekRankOne

private lemma exists_sign_vec_of_isSymm_rank_eq_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsym : A.IsSymm) (hrank : A.rank = 1) :
    ∃ (σ : ℝ) (u : Fin N → ℝ), (σ = 1 ∨ σ = -1) ∧ u ≠ 0 ∧ ∀ i j, A i j = σ * (u i * u j) := by
  have hfin : Module.finrank ℝ (LinearMap.range A.mulVecLin) = 1 := by
    simpa [Matrix.rank] using hrank
  have hne_bot : LinearMap.range A.mulVecLin ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hfin; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_eq : Submodule.span ℝ {v} = LinearMap.range A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv_ne, hfin])
  have hcol : ∀ j : Fin N, ∃ w : ℝ, ∀ i, A i j = w * v i := fun j ↦ by
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp
      (hspan_eq ▸ LinearMap.mem_range_self A.mulVecLin (Pi.single j 1))
    exact ⟨w, fun i ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one,
      Pi.smul_apply, smul_eq_mul] using (congr_fun hw i).symm⟩
  choose w hw using hcol
  obtain ⟨k, hvk⟩ : ∃ k : Fin N, v k ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  let c : ℝ := w k / v k
  have hA : ∀ i j, A i j = c * (v i * v j) := fun i j ↦ by
    have hsym_jk : A j k = A k j := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hsym k) j
    rw [hw k j, hw j k] at hsym_jk
    have hwj : w j = c * v j := by dsimp [c]; field_simp [hvk]; linarith
    rw [hw j i, hwj]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hA0 : A = 0 := Matrix.ext fun i j ↦ by simp [hA i j, hc0]
    rw [hA0, Matrix.rank_zero] at hrank; omega
  let σ : ℝ := if 0 < c then 1 else -1
  let u : Fin N → ℝ := fun i ↦ Real.sqrt |c| * v i
  have hsqrt_pos : 0 < Real.sqrt |c| := Real.sqrt_pos.mpr (abs_pos.mpr hc_ne)
  refine ⟨σ, u, by dsimp [σ]; split_ifs <;> simp, fun hu0 ↦ ?_, fun i j ↦ ?_⟩
  · have huk := congr_fun hu0 k; simp only [u, Pi.zero_apply, mul_eq_zero] at huk
    exact hvk (huk.resolve_left hsqrt_pos.ne')
  · rw [hA i j]; dsimp [σ]
    have hsq : Real.sqrt |c| * Real.sqrt |c| = |c| := Real.mul_self_sqrt (abs_nonneg c)
    split_ifs with hpos
    · calc c * (v i * v j) = |c| * (v i * v j) := by rw [abs_of_pos hpos]
        _ = (Real.sqrt |c| * Real.sqrt |c|) * (v i * v j) := by rw [hsq]
        _ = 1 * (u i * u j) := by dsimp [u]; ring
    · calc c * (v i * v j) = -(|c| * (v i * v j)) := by
            rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hc_ne)]; ring
        _ = -((Real.sqrt |c| * Real.sqrt |c|) * (v i * v j)) := by rw [hsq]
        _ = -1 * (u i * u j) := by dsimp [u]; ring

private lemma rank_of_eq_outer_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {u : Fin N → ℝ}
    (hu : u ≠ 0) (hA : ∀ i j, A i j = u i * u j) : A.rank = 1 := by
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℝ {u} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ j, u j * x j, funext fun i ↦ ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hA, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact (Finset.sum_congr rfl fun j _ ↦ by ring).symm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      change u ∈ LinearMap.range A.mulVecLin; rw [LinearMap.mem_range]
      obtain ⟨k, huk⟩ : ∃ k : Fin N, u k ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      refine ⟨Pi.single k (u k)⁻¹, funext fun i ↦ ?_⟩
      simp [Matrix.mulVec_single, hA, mul_assoc, mul_inv_cancel₀ huk]
  rw [Matrix.rank, hrange, finrank_span_singleton hu]

private lemma rank_mul_diagonal_pos {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℝ)
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) : (Z * Matrix.diagonal m).rank = Z.rank := by
  have hsurj : Function.Surjective (Matrix.diagonal m).mulVecLin := fun y ↦
    ⟨fun i ↦ y i / m i, funext fun i ↦ by
      simp [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hm i).ne']⟩
  have hcomp : (Z * Matrix.diagonal m).mulVecLin =
      Z.mulVecLin.comp (Matrix.diagonal m).mulVecLin := by ext x i; simp
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hsurj)]

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Rank-one Dziobek characterization**: a positive-mass configuration $q$ is central with
multiplier $\lambda$ and $\mathrm{rank}\, Z(m, q, \lambda) = 1$ if and only if $q$ is
collision-free and admits a nonzero barycentric vector $\Delta$ satisfying
$m_i m_j (\|q_i - q_j\|^{-3} - \lambda / M) = -\Delta_i \Delta_j$ for all $i \ne j$. -/
theorem rank_shiftedWintnerConley_eq_one_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} :
    (IsCentralConfigWith m q lam ∧ (shiftedWintnerConley m q lam).rank = 1) ↔
      IsCollisionFree q ∧
        ∃ Δ : Fin N → ℝ, Δ ≠ 0 ∧ (∑ i, Δ i = 0) ∧ (∑ i, Δ i • q i = 0) ∧
          ∀ i j, i ≠ j →
            m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · constructor
    · rintro ⟨_, hrank⟩
      have h0 : shiftedWintnerConley m q lam = 0 := Matrix.ext fun i ↦ Fin.elim0 i
      rw [h0, Matrix.rank_zero] at hrank; omega
    · rintro ⟨_, Δ, hΔ, _⟩; exact absurd (funext fun i ↦ Fin.elim0 i) hΔ
  · have hM : totalMass m ≠ 0 := totalMass_ne_zero hN hm
    set Z := shiftedWintnerConley m q lam
    constructor
    · rintro ⟨hcc, hrank⟩
      obtain ⟨σ, Δ, hσ, hΔ_ne, hA⟩ := exists_sign_vec_of_isSymm_rank_eq_one
        (isSymm_shiftedWintnerConley_mul_diagonal m q lam) (by rwa [rank_mul_diagonal_pos Z hm])
      have hZm : ∀ i j, Z i j * m j = σ * (Δ i * Δ j) := fun i j ↦ by
        simpa [Z, Matrix.mul_diagonal] using hA i j
      obtain ⟨k, hΔk⟩ : ∃ k : Fin N, Δ k ≠ 0 := by
        by_contra hall; push Not at hall; exact hΔ_ne (funext hall)
      have htrace : Z.trace = σ * ∑ i, Δ i ^ 2 / m i := by
        rw [Matrix.trace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hii := hZm i i; have hm_ne : m i ≠ 0 := (hm i).ne'
        change Z i i = σ * (Δ i ^ 2 / m i); field_simp [hm_ne]; linarith
      have hsum_pos : 0 < ∑ i, Δ i ^ 2 / m i :=
        lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hΔk) (hm k))
          (Finset.single_le_sum (fun i _ ↦ div_nonneg (sq_nonneg _) (hm i).le) (Finset.mem_univ k))
      have htr_nonneg : 0 ≤ Z.trace := trace_shiftedWintnerConley_nonneg hm hcc
      have hσ_eq : σ = 1 := hσ.resolve_right fun hneg ↦ by
        rw [htrace, hneg, neg_one_mul] at htr_nonneg; linarith
      have hZm1 : ∀ i j, Z i j * m j = Δ i * Δ j := fun i j ↦ by rw [hZm i j, hσ_eq, one_mul]
      have hsum0 : ∑ i, Δ i = 0 := by
        have h1m : (∑ i, Z i k) * m k = 0 := by
          simpa [Z, Matrix.vecMul_apply, dotProduct, Matrix.col_apply] using
            congr_arg (· * m k) (congr_fun (ones_vecMul_shiftedWintnerConley hM q lam) k)
        rw [Finset.sum_mul] at h1m
        have hsum_A : (∑ i, Δ i) * Δ k = 0 := by
          rw [Finset.sum_mul]; exact (Finset.sum_congr rfl fun i _ ↦ (hZm1 i k).symm).trans h1m
        exact (mul_eq_zero.mp hsum_A).resolve_right hΔk
      have hsumq : ∑ i, Δ i • q i = 0 := by
        rw [← Module.forall_dual_apply_eq_zero_iff ℝ]; intro φ
        have hφm : (∑ i, φ (q i) * Z i k) * m k = 0 := by
          simpa [Z, Matrix.vecMul_apply, dotProduct, Matrix.col_apply] using congr_arg (· * m k)
            (congr_fun (((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hcc).2 φ) k)
        have hsum_φ : (∑ i, Δ i * φ (q i)) * Δ k = 0 := by
          rw [Finset.sum_mul] at hφm ⊢
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hφm
          calc Δ i * φ (q i) * Δ k = φ (q i) * (Δ i * Δ k) := by ring
            _ = φ (q i) * Z i k * m k := by rw [← hZm1 i k]; ring
        rw [map_sum]; simpa [map_smul, smul_eq_mul] using (mul_eq_zero.mp hsum_φ).resolve_right hΔk
      refine ⟨hcc.isCollisionFree, Δ, hΔ_ne, hsum0, hsumq, fun i j hij ↦ ?_⟩
      have hij_eq := hZm1 i j
      rw [show Z i j = -m i * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) from
        shiftedWintnerConley_apply_ne m q lam hij] at hij_eq
      linarith
    · rintro ⟨hcf, Δ, hΔ_ne, hsum0, hsumq, hoff⟩
      have hA_eq : ∀ i j, (Z * Matrix.diagonal m) i j = Δ i * Δ j := fun i j ↦ by
        simp only [Matrix.mul_diagonal]
        by_cases hij : i = j
        · subst hij
          rw [show Z i i = ∑ k ∈ Finset.univ.erase i,
              m k * (1 / ‖q i - q k‖ ^ 3 - lam / totalMass m) from
            shiftedWintnerConley_apply_self_eq_sum hM q lam i, Finset.sum_mul]
          have hterm : ∑ k ∈ Finset.univ.erase i,
              m k * (1 / ‖q i - q k‖ ^ 3 - lam / totalMass m) * m i =
              ∑ k ∈ Finset.univ.erase i, -(Δ k * Δ i) := Finset.sum_congr rfl fun k hk ↦ by
            rw [norm_sub_rev, ← hoff k i (Finset.mem_erase.mp hk).1]; ring
          rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul,
            show ∑ k ∈ Finset.univ.erase i, Δ k = -Δ i by
              linarith [Finset.add_sum_erase Finset.univ Δ (Finset.mem_univ i)]]
          ring
        · rw [show Z i j = -m i * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) from
            shiftedWintnerConley_apply_ne m q lam hij]
          linarith [hoff i j hij]
      have hZrank : Z.rank = 1 := by
        rw [← rank_mul_diagonal_pos Z hm]; exact rank_of_eq_outer_self hΔ_ne hA_eq
      refine ⟨(isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mpr ⟨hcf, fun φ ↦ ?_⟩,
        hZrank⟩
      ext j
      have hmul : ((fun i ↦ φ (q i)) ᵥ* Z) j * m j = 0 := by
        simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Finset.sum_mul]
        have hrew : ∑ i : Fin N, φ (q i) * Z i j * m j = φ (∑ i, Δ i • q i) * Δ j := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : Z i j * m j = Δ i * Δ j := by simpa [Matrix.mul_diagonal] using hA_eq i j
          rw [map_smul, smul_eq_mul]
          calc φ (q i) * Z i j * m j = φ (q i) * (Z i j * m j) := by ring
            _ = Δ i * φ (q i) * Δ j := by rw [hij]; ring
        rw [hrew, hsumq, map_zero, zero_mul]
      exact (mul_eq_zero.mp hmul).resolve_right (hm j).ne'

/-- Existential-multiplier version of `Dynamics.rank_shiftedWintnerConley_eq_one_iff`: a
positive-mass configuration is central for some $\lambda$ with $\mathrm{rank}\, Z(m, q, \lambda)=1$
if and only if it is collision-free and satisfies Dziobek's equations for some $\lambda$ and
nonzero barycentric $\Delta$. -/
theorem isCentralConfig_and_rank_eq_one_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) {q : Fin N → E} :
    (∃ lam, IsCentralConfigWith m q lam ∧ (shiftedWintnerConley m q lam).rank = 1) ↔
      IsCollisionFree q ∧
        ∃ (lam : ℝ) (Δ : Fin N → ℝ), Δ ≠ 0 ∧ (∑ i, Δ i = 0) ∧ (∑ i, Δ i • q i = 0) ∧
          ∀ i j, i ≠ j →
            m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j) :=
  ⟨fun ⟨lam, hcc, h⟩ ↦ let ⟨hcf, Δ, hΔ⟩ := (rank_shiftedWintnerConley_eq_one_iff hm).mp ⟨hcc, h⟩
      ⟨hcf, lam, Δ, hΔ⟩,
   fun ⟨hcf, lam, Δ, hΔ⟩ ↦ ⟨lam, (rank_shiftedWintnerConley_eq_one_iff hm).mpr ⟨hcf, Δ, hΔ⟩⟩⟩

/-- **Dziobek's equations for fixed multiplier**: for $N \ge 2$ positive-mass bodies of affine
dimension $N - 2$, `Dynamics.IsCentralConfigWith m q lam` holds if and only if $q$ is
collision-free and admits a nonzero barycentric vector $\Delta$ satisfying Dziobek's equations for
$\lambda$. -/
theorem isCentralConfigWith_iff_dziobek_of_configDim_eq (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} (hdim : configDim q = N - 2) {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      IsCollisionFree q ∧
        ∃ Δ : Fin N → ℝ, Δ ≠ 0 ∧ (∑ i, Δ i = 0) ∧ (∑ i, Δ i • q i = 0) ∧
          ∀ i j, i ≠ j →
            m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j) := by
  rw [← rank_shiftedWintnerConley_eq_one_iff hm]
  refine ⟨fun hcc ↦ ⟨hcc, ?_⟩, fun h ↦ h.1⟩
  have hle := rank_shiftedWintnerConley_add_configDim_le hm (by omega) hcc
  by_contra hne
  have hrank0 : (shiftedWintnerConley m q lam).rank = 0 := by omega
  have hZ0 : shiftedWintnerConley m q lam = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hrank0
    ext i j; simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using
      congr_fun (LinearMap.congr_fun hrank0 (Pi.single j 1)) i
  have hdim_eq := configDim_eq_of_equilateral hcc.isCollisionFree
    ((shiftedWintnerConley_eq_zero_iff_equilateral hm hcc).mp hZ0)
  omega

/-- **Dziobek's equations**: for $N \ge 2$ positive-mass bodies of affine dimension $N - 2$,
`Dynamics.IsCentralConfig m q` holds if and only if $q$ is collision-free and admits a multiplier
$\lambda$ and a nonzero barycentric vector $\Delta$ satisfying Dziobek's equations. -/
theorem isCentralConfig_iff_dziobek_of_configDim_eq (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} (hdim : configDim q = N - 2) :
    IsCentralConfig m q ↔
      IsCollisionFree q ∧
        ∃ (lam : ℝ) (Δ : Fin N → ℝ), Δ ≠ 0 ∧ (∑ i, Δ i = 0) ∧ (∑ i, Δ i • q i = 0) ∧
          ∀ i j, i ≠ j →
            m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j) := by
  rw [isCentralConfig_iff]; simp only [isCentralConfigWith_iff_dziobek_of_configDim_eq hN hm hdim]
  exact ⟨fun ⟨lam, hcf, Δ, hΔ⟩ ↦ ⟨hcf, lam, Δ, hΔ⟩, fun ⟨hcf, lam, Δ, hΔ⟩ ↦ ⟨lam, hcf, Δ, hΔ⟩⟩

/-- If $N + 1$ collision-free positive-mass bodies satisfy Dziobek's equations with $\Delta_k = 0$,
then every other body lies at equal distance $(\lambda / M)^{-1/3}$ from $q_k$, and omitting
body $k$ yields an $N$-body central configuration with shifted Wintner–Conley rank $1$. -/
theorem dziobek_subconfig_of_delta_eq_zero {m : Fin (N + 1) → ℝ} (hm : ∀ j, 0 < m j)
    {q : Fin (N + 1) → E} {lam : ℝ} {Δ : Fin (N + 1) → ℝ}
    (hΔ_ne : Δ ≠ 0) (hΔ_sum : ∑ i, Δ i = 0) (hΔ_q : ∑ i, Δ i • q i = 0)
    (hDzi : ∀ i j, i ≠ j →
      m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j))
    (hcf : IsCollisionFree q) {k : Fin (N + 1)} (hk : Δ k = 0) :
    (∀ i : Fin (N + 1), i ≠ k → 1 / ‖q i - q k‖ ^ 3 = lam / totalMass m) ∧
      let m' : Fin N → ℝ := m ∘ k.succAbove
      let q' : Fin N → E := q ∘ k.succAbove
      let lam' : ℝ := (totalMass m' / totalMass m) * lam
      IsCentralConfigWith m' q' lam' ∧ (shiftedWintnerConley m' q' lam').rank = 1 := by
  refine ⟨fun i hik ↦ ?_, ?_⟩
  · have h := hDzi i k hik; rw [hk, mul_zero, neg_zero] at h
    linarith [(mul_eq_zero.mp h).resolve_left (mul_ne_zero (hm i).ne' (hm k).ne')]
  · let m' : Fin N → ℝ := m ∘ k.succAbove
    let q' : Fin N → E := q ∘ k.succAbove
    let Δ' : Fin N → ℝ := Δ ∘ k.succAbove
    let lam' : ℝ := (totalMass m' / totalMass m) * lam
    have hm' : ∀ j, 0 < m' j := fun j ↦ hm (k.succAbove j)
    have hΔ'_ne : Δ' ≠ 0 := fun h0 ↦ hΔ_ne <| funext fun i ↦ by
      by_cases hik : i = k
      · simp [hik, hk]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; exact congr_fun h0 j
    have hN_pos : 0 < N := by
      by_contra hN0; obtain rfl : N = 0 := by omega
      exact hΔ'_ne (funext fun j ↦ Fin.elim0 j)
    have hΔ'_sum : ∑ j, Δ' j = 0 := by
      have h := Fin.sum_univ_succAbove Δ k; rw [hΔ_sum, hk, zero_add] at h; exact h.symm
    have hΔ'_q : ∑ j, Δ' j • q' j = 0 := by
      have h := Fin.sum_univ_succAbove (fun i ↦ Δ i • q i) k
      rw [hΔ_q, hk, zero_smul, zero_add] at h; exact h.symm
    have hcf' : IsCollisionFree q' :=
      isCollisionFree_iff.mpr fun i j hij ↦ hcf.ne (k.succAbove_right_injective.ne hij)
    have hlam'_div : lam' / totalMass m' = lam / totalMass m := by
      dsimp [lam']; field_simp [(totalMass_ne_zero hN_pos hm')]
    refine (rank_shiftedWintnerConley_eq_one_iff hm').mpr ⟨hcf', Δ', hΔ'_ne, hΔ'_sum, hΔ'_q,
      fun i j hij ↦ ?_⟩
    rw [hlam'_div]
    exact hDzi (k.succAbove i) (k.succAbove j) (k.succAbove_right_injective.ne hij)

end DziobekRankOne



section CocircularAndBrehm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sq_affine_comb_sphere {v₀ v₁ v₂ : E} {r a b c : ℝ}
    (hv₀ : ‖v₀‖ = r) (hv₁ : ‖v₁‖ = r) (hv₂ : ‖v₂‖ = r) (hsum : a + b + c = 1) :
    ‖a • v₀ + b • v₁ + c • v₂‖ ^ 2 =
      r ^ 2 - (a * b * ‖v₀ - v₁‖ ^ 2 + b * c * ‖v₁ - v₂‖ ^ 2 + c * a * ‖v₂ - v₀‖ ^ 2) := by
  have h01 : 2 * ⟪v₀, v₁⟫_ℝ = 2 * r ^ 2 - ‖v₀ - v₁‖ ^ 2 := by
    have h := norm_sub_sq_real v₀ v₁; rw [hv₀, hv₁] at h; linarith
  have h12 : 2 * ⟪v₁, v₂⟫_ℝ = 2 * r ^ 2 - ‖v₁ - v₂‖ ^ 2 := by
    have h := norm_sub_sq_real v₁ v₂; rw [hv₁, hv₂] at h; linarith
  have h20 : 2 * ⟪v₂, v₀⟫_ℝ = 2 * r ^ 2 - ‖v₂ - v₀‖ ^ 2 := by
    have h := norm_sub_sq_real v₂ v₀; rw [hv₂, hv₀] at h; linarith
  have hsq_smul : ∀ (t : ℝ) (w : E), ‖w‖ = r → ‖t • w‖ ^ 2 = t ^ 2 * r ^ 2 := fun t w hw ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw]
  rw [norm_add_sq_real, norm_add_sq_real, hsq_smul a v₀ hv₀, hsq_smul b v₁ hv₁, hsq_smul c v₂ hv₂,
    inner_add_left]
  simp only [real_inner_smul_left, real_inner_smul_right]; rw [real_inner_comm v₂ v₀]
  have hsq1 : (a + b + c) ^ 2 = 1 := by rw [hsum, one_pow]
  linear_combination r ^ 2 * hsq1 + a * b * h01 + b * c * h12 + c * a * h20

private lemma not_configDim_le_one_of_four_on_sphere {q : Fin 4 → E} {O : E} {r : ℝ}
    (hcf : IsCollisionFree q) (hcirc : ∀ i, ‖q i - O‖ = r) : ¬ configDim q ≤ 1 := by
  intro hle1
  have h01 : q 1 - q 0 ≠ 0 := sub_ne_zero.mpr (hcf.ne (by decide))
  have hspan_le : Submodule.span ℝ {q 1 - q 0} ≤ vectorSpan ℝ (Set.range q) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)))
  have hfin1 : Module.finrank ℝ (Submodule.span ℝ {q 1 - q 0}) = 1 := finrank_span_singleton h01
  have hfin_V := finite_vectorSpan_range q 0
  have hspan_eq : Submodule.span ℝ {q 1 - q 0} = vectorSpan ℝ (Set.range q) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by
      have hge : 1 ≤ configDim q := by
        rw [configDim_def, ← hfin1]; exact Submodule.finrank_mono hspan_le
      rw [hfin1, ← configDim_def]; omega)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (hspan_eq ▸ vsub_mem_vectorSpan ℝ (Set.mem_range_self 2) (Set.mem_range_self 0))
  rw [vsub_eq_sub] at ht
  have h2eq : (1 - t) • (q 0 - O) + t • (q 1 - O) + (0 : ℝ) • (q 0 - O) = q 2 - O := by
    calc (1 - t) • (q 0 - O) + t • (q 1 - O) + (0 : ℝ) • (q 0 - O)
        = (q 0 - O) + t • (q 1 - q 0) := by module
      _ = q 2 - O := by rw [ht]; abel
  have hnsq := norm_sq_affine_comb_sphere (hcirc 0) (hcirc 1) (hcirc 0) (a := 1 - t) (b := t)
    (c := 0) (by ring)
  rw [h2eq, hcirc 2] at hnsq
  have h01_pos : 0 < ‖(q 0 - O) - (q 1 - O)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hcf.ne (by decide))))
  rcases mul_eq_zero.mp (show (1 - t) * t = 0 by nlinarith) with ht1 | ht0
  · rw [show t = 1 by linarith, one_smul] at ht
    exact hcf.ne (by decide : (1 : Fin 4) ≠ 2) (sub_left_inj.mp ht)
  · rw [ht0, zero_smul] at ht
    exact hcf.ne (by decide : (2 : Fin 4) ≠ 0) (sub_eq_zero.mp ht.symm)

private lemma not_three_nonneg_one_neg_on_sphere {v : Fin 4 → E} {r : ℝ} (hcf : IsCollisionFree v)
    (hsph : ∀ i, ‖v i‖ = r) {Δ : Fin 4 → ℝ} (hsum : ∑ i, Δ i = 0) (hv : ∑ i, Δ i • v i = 0)
    (τ : Fin 4 ≃ Fin 4) (hp₀ : 0 ≤ Δ (τ 0)) (hp₁ : 0 ≤ Δ (τ 1)) (hp₂ : 0 ≤ Δ (τ 2))
    (hn₃ : Δ (τ 3) < 0) : False := by
  have hsum4 : Δ (τ 0) + Δ (τ 1) + Δ (τ 2) + Δ (τ 3) = 0 := by
    have h := Equiv.sum_comp τ Δ; rw [hsum, Fin.sum_univ_four] at h; exact h
  have hv4 : Δ (τ 0) • v (τ 0) + Δ (τ 1) • v (τ 1) + Δ (τ 2) • v (τ 2) + Δ (τ 3) • v (τ 3) = 0 := by
    have h := Equiv.sum_comp τ (fun i ↦ Δ i • v i); rw [hv, Fin.sum_univ_four] at h; exact h
  set s : ℝ := -Δ (τ 3); have hs_pos : 0 < s := neg_pos.mpr hn₃
  let a := Δ (τ 0) / s; let b := Δ (τ 1) / s; let c := Δ (τ 2) / s
  have ha : 0 ≤ a := div_nonneg hp₀ hs_pos.le
  have hb : 0 ≤ b := div_nonneg hp₁ hs_pos.le
  have hc : 0 ≤ c := div_nonneg hp₂ hs_pos.le
  have habc : a + b + c = 1 := by
    dsimp [a, b, c]; rw [← add_div, ← add_div, div_eq_one_iff_eq hs_pos.ne']; linarith
  have hv_comb : a • v (τ 0) + b • v (τ 1) + c • v (τ 2) = v (τ 3) :=
    smul_right_injective E hs_pos.ne' <| by
      simp only [smul_add, smul_smul, a, b, c, mul_div_cancel₀ _ hs_pos.ne']
      rw [eq_neg_of_add_eq_zero_left hv4, ← neg_smul]
  have hnsq := norm_sq_affine_comb_sphere (hsph (τ 0)) (hsph (τ 1)) (hsph (τ 2)) habc
  rw [hv_comb, hsph (τ 3)] at hnsq
  have hd : ∀ i j : Fin 4, i ≠ j → 0 < ‖v (τ i) - v (τ j)‖ ^ 2 := fun i j hij ↦
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hcf.ne (τ.injective.ne hij))))
  have t01 : 0 ≤ a * b * ‖v (τ 0) - v (τ 1)‖ ^ 2 := by positivity
  have t12 : 0 ≤ b * c * ‖v (τ 1) - v (τ 2)‖ ^ 2 := by positivity
  have t20 : 0 ≤ c * a * ‖v (τ 2) - v (τ 0)‖ ^ 2 := by positivity
  have hab0 : a * b = 0 := (mul_eq_zero.mp (show a * b * ‖v (τ 0) - v (τ 1)‖ ^ 2 = 0 by
    linarith)).resolve_right (hd 0 1 (by decide)).ne'
  have hbc0 : b * c = 0 := (mul_eq_zero.mp (show b * c * ‖v (τ 1) - v (τ 2)‖ ^ 2 = 0 by
    linarith)).resolve_right (hd 1 2 (by decide)).ne'
  have hca0 : c * a = 0 := (mul_eq_zero.mp (show c * a * ‖v (τ 2) - v (τ 0)‖ ^ 2 = 0 by
    linarith)).resolve_right (hd 2 0 (by decide)).ne'
  rcases mul_eq_zero.mp hab0 with ha0 | hb0
  · rcases mul_eq_zero.mp hbc0 with hb0 | hc0
    · rw [ha0, hb0, show c = 1 by linarith] at hv_comb
      simp only [zero_smul, one_smul, zero_add] at hv_comb
      exact hcf.ne (τ.injective.ne (by decide)) hv_comb
    · rw [ha0, show b = 1 by linarith, hc0] at hv_comb
      simp only [zero_smul, one_smul, zero_add, add_zero] at hv_comb
      exact hcf.ne (τ.injective.ne (by decide)) hv_comb
  · rcases mul_eq_zero.mp hca0 with hc0 | ha0
    · rw [show a = 1 by linarith, hb0, hc0] at hv_comb
      simp only [zero_smul, one_smul, add_zero] at hv_comb
      exact hcf.ne (τ.injective.ne (by decide)) hv_comb
    · rw [ha0, hb0, show c = 1 by linarith] at hv_comb
      simp only [zero_smul, one_smul, zero_add] at hv_comb
      exact hcf.ne (τ.injective.ne (by decide)) hv_comb

private lemma card_filter_lt_zero_ge_two_on_sphere {v : Fin 4 → E} {r : ℝ}
    (hcf : IsCollisionFree v) (hsph : ∀ i, ‖v i‖ = r) {Δ : Fin 4 → ℝ}
    (hΔ_ne : Δ ≠ 0) (hsum : ∑ i, Δ i = 0) (hv : ∑ i, Δ i • v i = 0)
    [DecidablePred (fun i : Fin 4 ↦ Δ i < 0)] :
    2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0).card := by
  by_contra hlt
  have hle1 : (Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0).card ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0).card with hQ0 | hQ1
  · have hge : ∀ i, 0 ≤ Δ i := fun i ↦ not_lt.mp fun h ↦ by
      have hmem : i ∈ Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [Finset.card_eq_zero.mp hQ0] at hmem; exact Finset.notMem_empty i hmem
    exact hΔ_ne (funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge j).mp hsum i (Finset.mem_univ i))
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by omega :
      (Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0).card = 1)
    have hj_mem : j ∈ Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0 := by
      rw [hj]; exact Finset.mem_singleton_self j
    have hj_neg : Δ j < 0 := (Finset.mem_filter.mp hj_mem).2
    have hge : ∀ i, i ≠ j → 0 ≤ Δ i := fun i hij ↦ not_lt.mp fun h ↦ by
      have hmem : i ∈ Finset.univ.filter fun i : Fin 4 ↦ Δ i < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hj, Finset.mem_singleton] at hmem; exact hij hmem
    let τ : Fin 4 ≃ Fin 4 := Equiv.swap j 3
    have hne : ∀ k : Fin 4, k ≠ 3 → τ k ≠ j := fun k hk heq ↦
      hk (τ.injective (heq.trans (Equiv.swap_apply_right j 3).symm))
    exact not_three_nonneg_one_neg_on_sphere hcf hsph hsum hv τ
      (hge _ (hne 0 (by decide))) (hge _ (hne 1 (by decide))) (hge _ (hne 2 (by decide)))
      (by simpa [τ] using hj_neg)

private lemma exists_two_pos_two_neg_on_sphere {v : Fin 4 → E} {r : ℝ} (hcf : IsCollisionFree v)
    (hsph : ∀ i, ‖v i‖ = r) {Δ : Fin 4 → ℝ} (hΔ_ne : Δ ≠ 0) (hsum : ∑ i, Δ i = 0)
    (hv : ∑ i, Δ i • v i = 0) :
    ∃ σ : Fin 4 ≃ Fin 4, 0 < Δ (σ 0) ∧ 0 < Δ (σ 2) ∧ Δ (σ 1) < 0 ∧ Δ (σ 3) < 0 := by
  classical
  have hQ_ge2 := card_filter_lt_zero_ge_two_on_sphere hcf hsph hΔ_ne hsum hv
  have hP_ge2 : 2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ 0 < Δ i).card := by
    have hneg := card_filter_lt_zero_ge_two_on_sphere hcf hsph (Δ := -Δ)
      (fun h ↦ hΔ_ne (neg_eq_zero.mp h)) (by simp [Finset.sum_neg_distrib, hsum])
      (by simp [neg_smul, Finset.sum_neg_distrib, hv])
    simpa [Pi.neg_apply, neg_lt_zero] using hneg
  obtain ⟨p₀, hp₀, p₁, hp₁, hp01⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hP_ge2)
  obtain ⟨q₀, hq₀, q₁, hq₁, hq01⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hQ_ge2)
  have hp₀' : 0 < Δ p₀ := (Finset.mem_filter.mp hp₀).2
  have hp₁' : 0 < Δ p₁ := (Finset.mem_filter.mp hp₁).2
  have hq₀' : Δ q₀ < 0 := (Finset.mem_filter.mp hq₀).2
  have hq₁' : Δ q₁ < 0 := (Finset.mem_filter.mp hq₁).2
  have hne : p₀ ≠ q₀ ∧ p₀ ≠ q₁ ∧ p₁ ≠ q₀ ∧ p₁ ≠ q₁ :=
    ⟨fun h ↦ by linarith [h ▸ hp₀'], fun h ↦ by linarith [h ▸ hp₀'],
     fun h ↦ by linarith [h ▸ hp₁'], fun h ↦ by linarith [h ▸ hp₁']⟩
  let f : Fin 4 → Fin 4 := ![p₀, q₀, p₁, q₁]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first
      | rfl | exact absurd hij hp01 | exact absurd hij.symm hp01
      | exact absurd hij hq01 | exact absurd hij.symm hq01
      | exact absurd hij hne.1 | exact absurd hij.symm hne.1
      | exact absurd hij hne.2.1 | exact absurd hij.symm hne.2.1
      | exact absurd hij hne.2.2.1 | exact absurd hij.symm hne.2.2.1
      | exact absurd hij hne.2.2.2 | exact absurd hij.symm hne.2.2.2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
    by simp [f, hp₀', hp₁', hq₀', hq₁']⟩

private lemma unit_circle_quad_tau_neg_aux
    {x₁ y₁ x₂ y₂ x₃ y₃ a b c d τ : ℝ}
    (hu₁ : x₁ ^ 2 + y₁ ^ 2 = 1) (hu₂ : x₂ ^ 2 + y₂ ^ 2 = 1) (hu₃ : x₃ ^ 2 + y₃ ^ 2 = 1)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hsum : a + c = b + d)
    (hx_bal : a + c * x₂ = b * x₁ + d * x₃) (hy_bal : c * y₂ = b * y₁ + d * y₃)
    (hx₁_lt : x₁ < 1) (hx₃_lt : x₃ < 1) (h01 : τ < x₁) (h03 : τ < x₃)
    (h12 : τ < x₁ * x₂ + y₁ * y₂) (h23 : τ < x₂ * x₃ + y₂ * y₃)
    (h02 : x₂ < τ) (h13 : x₁ * x₃ + y₁ * y₃ < τ) (hy₁ : 0 < y₁) (hτ : 0 ≤ τ) : False := by
  have hx₁ : 0 < x₁ := lt_of_le_of_lt hτ h01; have hx₃ : 0 < x₃ := lt_of_le_of_lt hτ h03
  have hx₂_lt₁ : x₂ < x₁ := h02.trans h01; have hx₂_lt₃ : x₂ < x₃ := h02.trans h03
  have hy₃_ne : y₃ ≠ 0 := fun h0 ↦ by rw [h0] at hu₃; nlinarith
  rcases lt_or_gt_of_ne hy₃_ne with hy₃ | hy₃
  · have hpos_coeff : 0 < x₁ * (-y₃) + x₃ * y₁ :=
      add_pos (mul_pos hx₁ (neg_pos.mpr hy₃)) (mul_pos hx₃ hy₁)
    have hcomb : (x₁ * (-y₃) + x₃ * y₁) * x₂ =
        (-y₃) * (x₁ * x₂ + y₁ * y₂) + y₁ * (x₂ * x₃ + y₂ * y₃) := by ring
    have hrhs_pos : 0 < (-y₃) * (x₁ * x₂ + y₁ * y₂) + y₁ * (x₂ * x₃ + y₂ * y₃) :=
      add_pos (mul_pos (neg_pos.mpr hy₃) (lt_of_le_of_lt hτ h12))
        (mul_pos hy₁ (lt_of_le_of_lt hτ h23))
    have hx₂ : 0 < x₂ := pos_of_mul_pos_right (hcomb.symm ▸ hrhs_pos) hpos_coeff.le
    rcases le_or_gt 0 y₂ with hy₂ | hy₂
    · have hy₂_gt₁ : y₁ < y₂ := by nlinarith [hu₁, hu₂]
      have hneg := add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hx₂_lt₁) hx₃)
        (mul_neg_of_pos_of_neg (sub_pos.mpr hy₂_gt₁) hy₃)
      linarith
    · have hy₂_lt₃ : y₂ < y₃ := by nlinarith [hu₂, hu₃]
      have hneg := add_neg (mul_neg_of_neg_of_pos (sub_neg.mpr hx₂_lt₃) hx₁)
        (mul_neg_of_neg_of_pos (sub_neg.mpr hy₂_lt₃) hy₁)
      linarith
  · have hy₂ : 0 < y₂ :=
      pos_of_mul_pos_right (hy_bal.symm ▸ add_pos (mul_pos hb hy₁) (mul_pos hd hy₃)) hc.le
    have h1x₂ : 0 < 1 - x₂ := by linarith
    have h1x₁ : 0 < 1 - x₁ := by linarith
    have h1x₃ : 0 < 1 - x₃ := by linarith
    let f : ℝ → ℝ → ℝ := fun x y ↦ y₂ * (1 - x) - (1 - x₂) * y
    have hf_bal : b * f x₁ y₁ + d * f x₃ y₃ = 0 := by
      dsimp [f]; linear_combination -y₂ * hsum + y₂ * hx_bal + (1 - x₂) * hy_bal
    have hf1_prod : f x₁ y₁ * (y₂ * (1 - x₁) + (1 - x₂) * y₁) =
        2 * (1 - x₁) * (1 - x₂) * (x₂ - x₁) := by
      dsimp [f]; linear_combination (1 - x₁) ^ 2 * hu₂ - (1 - x₂) ^ 2 * hu₁
    have hf3_prod : f x₃ y₃ * (y₂ * (1 - x₃) + (1 - x₂) * y₃) =
        2 * (1 - x₃) * (1 - x₂) * (x₂ - x₃) := by
      dsimp [f]; linear_combination (1 - x₃) ^ 2 * hu₂ - (1 - x₂) ^ 2 * hu₃
    have hf1_neg : f x₁ y₁ < 0 := neg_of_mul_neg_left
      (hf1_prod.symm ▸ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx₂_lt₁))
      (add_pos (mul_pos hy₂ h1x₁) (mul_pos h1x₂ hy₁)).le
    have hf3_neg : f x₃ y₃ < 0 := neg_of_mul_neg_left
      (hf3_prod.symm ▸ mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx₂_lt₃))
      (add_pos (mul_pos hy₂ h1x₃) (mul_pos h1x₂ hy₃)).le
    linarith [mul_neg_of_pos_of_neg hb hf1_neg, mul_neg_of_pos_of_neg hd hf3_neg]

private lemma exists_orthonormal_pair_spanning {q : Fin 4 → E} (hcf : IsCollisionFree q)
    (hdim : configDim q ≤ 2) {O : E} {r : ℝ} (hr : 0 < r)
    (hO : O ∈ affineSpan ℝ (Set.range q)) (hcirc : ∀ i, ‖q i - O‖ = r) (i₀ : Fin 4) :
    ∃ e₁ e₂ : E, e₁ = r⁻¹ • (q i₀ - O) ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      ∀ i : Fin 4, r⁻¹ • (q i - O) =
        ⟪r⁻¹ • (q i - O), e₁⟫_ℝ • e₁ + ⟪r⁻¹ • (q i - O), e₂⟫_ℝ • e₂ := by
  have hnot_le1 : ¬ configDim q ≤ 1 := not_configDim_le_one_of_four_on_sphere hcf hcirc
  let V := vectorSpan ℝ (Set.range q); let u : Fin 4 → E := fun i ↦ r⁻¹ • (q i - O)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hcirc i, inv_mul_cancel₀ hr.ne']
  have hu_mem : ∀ i, u i ∈ V := fun i ↦ Submodule.smul_mem V r⁻¹ <| by
    simpa [V, direction_affineSpan] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (Set.mem_range_self i)) hO
  let e₁ : E := u i₀; have he₁_norm : ‖e₁‖ = 1 := hu_norm i₀
  have hnot_all : ∃ j : Fin 4, u j ∉ Submodule.span ℝ {e₁} := by
    by_contra hall; push Not at hall
    have hV_le : V ≤ Submodule.span ℝ {e₁} := by
      change vectorSpan ℝ (Set.range q) ≤ _
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ q i₀, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change q i -ᵥ q i₀ ∈ Submodule.span ℝ {e₁}
      rw [show q i -ᵥ q i₀ = r • (u i - u i₀) by
        simp only [u, ← smul_sub, smul_inv_smul₀ hr.ne', vsub_eq_sub, sub_sub_sub_cancel_right]]
      exact Submodule.smul_mem _ r (Submodule.sub_mem _ (hall i) (hall i₀))
    have hfin1 : Module.finrank ℝ (Submodule.span ℝ {e₁}) = 1 :=
      finrank_span_singleton (fun h ↦ by simp [h] at he₁_norm)
    have hle1 : configDim q ≤ 1 := by
      rw [configDim_def, ← hfin1]; exact Submodule.finrank_mono hV_le
    omega
  obtain ⟨j, hj⟩ := hnot_all; let w : E := u j - ⟪u j, e₁⟫_ℝ • e₁
  have hw_ne : w ≠ 0 := fun hw0 ↦ hj <| by
    rw [sub_eq_zero.mp hw0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₁))
  let e₂ : E := ‖w‖⁻¹ • w
  have he₂_norm : ‖e₂‖ = 1 := by
    simp [e₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simp only [e₂, w, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, he₁_norm,
      one_pow, mul_one, sub_self, mul_zero]
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have he₂_mem : e₂ ∈ V :=
    Submodule.smul_mem V _ (Submodule.sub_mem V (hu_mem j) (Submodule.smul_mem V _ (hu_mem i₀)))
  refine ⟨e₁, e₂, rfl, he₁_norm, he₂_norm, he₁₂, fun i ↦ ?_⟩
  let z : E := u i - (⟪u i, e₁⟫_ℝ • e₁ + ⟪u i, e₂⟫_ℝ • e₂)
  suffices hz : z = 0 from sub_eq_zero.mp hz
  by_contra hz_ne
  have hz1 : ⟪z, e₁⟫_ℝ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₁_norm, one_pow, mul_one, he₂₁, mul_zero, add_zero, sub_self]
  have hz2 : ⟪z, e₂⟫_ℝ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₂_norm, one_pow, mul_one, he₁₂, mul_zero, zero_add, sub_self]
  have hz1' : ⟪e₁, z⟫_ℝ = 0 := by rw [real_inner_comm, hz1]
  have hz2' : ⟪e₂, z⟫_ℝ = 0 := by rw [real_inner_comm, hz2]
  have hind : LinearIndependent ℝ ![e₁, e₂, z] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_three] at hc
    have h1 := congr_arg (fun x ↦ ⟪x, e₁⟫_ℝ) hc; have h2 := congr_arg (fun x ↦ ⟪x, e₂⟫_ℝ) hc
    have h3 := congr_arg (fun x ↦ ⟪x, z⟫_ℝ) hc
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, inner_add_left, real_inner_smul_left,
      inner_zero_left] at h1 h2 h3
    rw [real_inner_self_eq_norm_sq, he₁_norm, he₂₁, hz1] at h1
    rw [he₁₂, real_inner_self_eq_norm_sq, he₂_norm, hz2] at h2
    rw [hz1', hz2', real_inner_self_eq_norm_sq] at h3
    have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne))
    intro k; fin_cases k <;> dsimp <;> linarith
  have hspan_le : Submodule.span ℝ (Set.range ![e₁, e₂, z]) ≤ V := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · exact hu_mem i₀
    · exact he₂_mem
    · exact Submodule.sub_mem V (hu_mem i)
        (Submodule.add_mem V (Submodule.smul_mem V _ (hu_mem i₀)) (Submodule.smul_mem V _ he₂_mem))
  have hfin_V := finite_vectorSpan_range q i₀
  have h3le : 3 ≤ configDim q := by
    rw [configDim_def, ← show Module.finrank ℝ (Submodule.span ℝ (Set.range ![e₁, e₂, z])) = 3 by
      rw [finrank_span_eq_card hind, Fintype.card_fin]]
    exact Submodule.finrank_mono hspan_le
  omega

private lemma sqrt_two_mul_radius_lt_of_cocircular_signs {q : Fin 4 → E} {O : E} {r R : ℝ}
    (hcf : IsCollisionFree q) (hdim : configDim q ≤ 2) (hr : 0 < r) (hR : 0 < R)
    (hO : O ∈ affineSpan ℝ (Set.range q)) (hcirc : ∀ i, ‖q i - O‖ = r)
    {Δ : Fin 4 → ℝ} (hΔ_sum : ∑ i, Δ i = 0) (hΔ_q : ∑ i, Δ i • q i = 0)
    (σ : Fin 4 ≃ Fin 4) (hΔ0 : 0 < Δ (σ 0)) (hΔ2 : 0 < Δ (σ 2))
    (hΔ1 : Δ (σ 1) < 0) (hΔ3 : Δ (σ 3) < 0)
    (hlt_R : ∀ i j : Fin 4, i ≠ j → Δ i * Δ j < 0 → ‖q i - q j‖ < R)
    (hgt_R : ∀ i j : Fin 4, i ≠ j → 0 < Δ i * Δ j → R < ‖q i - q j‖) :
    Real.sqrt 2 * r < R := by
  obtain ⟨e₁, e₂, he₁_eq, he₁_norm, he₂_norm, he₁₂, hdecomp⟩ :=
    exists_orthonormal_pair_spanning hcf hdim hr hO hcirc (σ 0)
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  let u : Fin 4 → E := fun k ↦ r⁻¹ • (q (σ k) - O)
  let x : Fin 4 → ℝ := fun k ↦ ⟪u k, e₁⟫_ℝ; let y : Fin 4 → ℝ := fun k ↦ ⟪u k, e₂⟫_ℝ
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ by
    simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hcirc, inv_mul_cancel₀ hr.ne']
  have hinner_eq : ∀ k l, ⟪u k, u l⟫_ℝ = x k * x l + y k * y l := fun k l ↦ by
    dsimp [x, y, u]; rw [hdecomp (σ k), hdecomp (σ l)]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₁_norm, he₂_norm, one_pow, mul_one, he₁₂, he₂₁, mul_zero,
      add_zero, zero_add]
    ring
  have hunit : ∀ k, x k ^ 2 + y k ^ 2 = 1 := fun k ↦ by
    have h := hinner_eq k k; rw [real_inner_self_eq_norm_sq, hu_norm k, one_pow] at h; linarith
  have hx0 : x 0 = 1 := by
    dsimp [x, u]; rw [← he₁_eq, real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have hy0 : y 0 = 0 := by dsimp [y, u]; rw [← he₁_eq, he₁₂]
  have hdist_inner : ∀ k l, ‖q (σ k) - q (σ l)‖ ^ 2 =
      2 * r ^ 2 * (1 - (x k * x l + y k * y l)) := fun k l ↦ by
    have hsub : q (σ k) - q (σ l) = r • (u k - u l) := by
      simp only [u, ← smul_sub, smul_inv_smul₀ hr.ne', sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, norm_sub_sq_real, hu_norm k,
      hu_norm l, hinner_eq k l]; ring
  let τ : ℝ := 1 - R ^ 2 / (2 * r ^ 2); have h2r : 0 < 2 * r ^ 2 := by positivity
  have hside : ∀ k l, k ≠ l → Δ (σ k) * Δ (σ l) < 0 → τ < x k * x l + y k * y l := by
    intro k l hkl hprod
    have hsq := pow_lt_pow_left₀ (hlt_R (σ k) (σ l) (σ.injective.ne hkl) hprod) (norm_nonneg _)
      two_ne_zero
    rw [hdist_inner k l] at hsq
    have hdiv : 1 - (x k * x l + y k * y l) < R ^ 2 / (2 * r ^ 2) :=
      (lt_div_iff₀ h2r).mpr (by linarith)
    dsimp [τ]; linarith
  have hdiag : ∀ k l, k ≠ l → 0 < Δ (σ k) * Δ (σ l) → x k * x l + y k * y l < τ := by
    intro k l hkl hprod
    have hsq := pow_lt_pow_left₀ (hgt_R (σ k) (σ l) (σ.injective.ne hkl) hprod) hR.le two_ne_zero
    rw [hdist_inner k l] at hsq
    have hdiv : R ^ 2 / (2 * r ^ 2) < 1 - (x k * x l + y k * y l) :=
      (div_lt_iff₀ h2r).mpr (by linarith)
    dsimp [τ]; linarith
  have hsum_bal : Δ (σ 0) + Δ (σ 2) = -Δ (σ 1) + -Δ (σ 3) := by
    have h := Equiv.sum_comp σ Δ; rw [hΔ_sum, Fin.sum_univ_four] at h; linarith
  have hu_bal : ∑ k : Fin 4, Δ (σ k) • u k = 0 := by
    have hv_sum : ∑ i, Δ i • (q i - O) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hΔ_sum, zero_smul, sub_zero]
      exact hΔ_q
    have h := Equiv.sum_comp σ (fun i ↦ Δ i • (q i - O)); rw [hv_sum] at h
    rw [← smul_zero r⁻¹, ← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [u]; rw [smul_smul, smul_smul, mul_comm]
  have hx_bal : Δ (σ 0) + Δ (σ 2) * x 2 = (-Δ (σ 1)) * x 1 + (-Δ (σ 3)) * x 3 := by
    have h := congr_arg (fun z ↦ ⟪z, e₁⟫_ℝ) hu_bal
    rw [inner_zero_left, sum_inner, Fin.sum_univ_four] at h; simp only [real_inner_smul_left] at h
    change Δ (σ 0) * x 0 + Δ (σ 1) * x 1 + Δ (σ 2) * x 2 + Δ (σ 3) * x 3 = 0 at h
    rw [hx0, mul_one] at h; linarith
  have hy_bal : Δ (σ 2) * y 2 = (-Δ (σ 1)) * y 1 + (-Δ (σ 3)) * y 3 := by
    have h := congr_arg (fun z ↦ ⟪z, e₂⟫_ℝ) hu_bal
    rw [inner_zero_left, sum_inner, Fin.sum_univ_four] at h; simp only [real_inner_smul_left] at h
    change Δ (σ 0) * y 0 + Δ (σ 1) * y 1 + Δ (σ 2) * y 2 + Δ (σ 3) * y 3 = 0 at h
    rw [hy0, mul_zero, zero_add] at h; linarith
  have h01 : τ < x 1 := by
    simpa [hx0, hy0] using hside 0 1 (by decide) (mul_neg_of_pos_of_neg hΔ0 hΔ1)
  have h03 : τ < x 3 := by
    simpa [hx0, hy0] using hside 0 3 (by decide) (mul_neg_of_pos_of_neg hΔ0 hΔ3)
  have h12 : τ < x 1 * x 2 + y 1 * y 2 := hside 1 2 (by decide) (mul_neg_of_neg_of_pos hΔ1 hΔ2)
  have h23 : τ < x 2 * x 3 + y 2 * y 3 := hside 2 3 (by decide) (mul_neg_of_pos_of_neg hΔ2 hΔ3)
  have h02 : x 2 < τ := by simpa [hx0, hy0] using hdiag 0 2 (by decide) (mul_pos hΔ0 hΔ2)
  have h13 : x 1 * x 3 + y 1 * y 3 < τ := hdiag 1 3 (by decide) (mul_pos_of_neg_of_neg hΔ1 hΔ3)
  have hx_lt : ∀ k : Fin 4, k ≠ 0 → x k < 1 := fun k hk ↦ by
    have hsq := hdist_inner 0 k; rw [hx0, hy0, one_mul, zero_mul, add_zero] at hsq
    have hpos : 0 < 2 * r ^ 2 * (1 - x k) := hsq ▸
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hcf.ne (σ.injective.ne hk.symm))))
    exact sub_pos.mp (pos_of_mul_pos_right hpos h2r.le)
  have hτ_neg : τ < 0 := by
    by_contra hτ_ge; have hτ : 0 ≤ τ := not_lt.mp hτ_ge
    have hy1_ne : y 1 ≠ 0 := fun h0 ↦ by
      have hu1 := hunit 1; rw [h0, zero_pow two_ne_zero, add_zero] at hu1
      rcases sq_eq_one_iff.mp hu1 with h | h <;> linarith [hx_lt 1 (by decide)]
    rcases lt_or_gt_of_ne hy1_ne with hy1 | hy1
    · exact unit_circle_quad_tau_neg_aux (x₁ := x 1) (y₁ := -y 1) (x₂ := x 2) (y₂ := -y 2)
        (x₃ := x 3) (y₃ := -y 3) (by rw [neg_sq]; exact hunit 1) (by rw [neg_sq]; exact hunit 2)
        (by rw [neg_sq]; exact hunit 3) (neg_pos.mpr hΔ1) hΔ2 (neg_pos.mpr hΔ3) hsum_bal hx_bal
        (by linear_combination -hy_bal) (hx_lt 1 (by decide)) (hx_lt 3 (by decide)) h01 h03
        (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg]) h02 (by rwa [neg_mul_neg])
        (neg_pos.mpr hy1) hτ
    · exact unit_circle_quad_tau_neg_aux (hunit 1) (hunit 2) (hunit 3) (neg_pos.mpr hΔ1) hΔ2
        (neg_pos.mpr hΔ3) hsum_bal hx_bal hy_bal (hx_lt 1 (by decide)) (hx_lt 3 (by decide))
        h01 h03 h12 h23 h02 h13 hy1 hτ
  have hR2 : 2 * r ^ 2 < R ^ 2 := by
    dsimp [τ] at hτ_neg; rwa [sub_neg, one_lt_div h2r] at hτ_neg
  have hsq2 : (Real.sqrt 2 * r) ^ 2 < R ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; exact hR2
  nlinarith [Real.sqrt_nonneg 2]

/-- For a $4$-body positive-mass central configuration of affine dimension at most $2$ lying on
a sphere of radius $r > 0$ centered at a point $O$ in its affine span, any positive $R$ with
$1 / R^3 = \lambda / M$ satisfies $\sqrt{2}\,r < R < 2r$. -/
theorem cocircular_four_centralConfig_radius_bounds
    {m : Fin 4 → ℝ} (hm : ∀ k, 0 < m k) {q : Fin 4 → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hdim : configDim q ≤ 2)
    {O : E} {r : ℝ} (hr : 0 < r) (hO : O ∈ affineSpan ℝ (Set.range q))
    (hcirc : ∀ i, ‖q i - O‖ = r) :
    ∀ R : ℝ, 0 < R → 1 / R ^ 3 = lam / totalMass m → Real.sqrt 2 * r < R ∧ R < 2 * r := by
  intro R hR hR3
  have hnot1 := not_configDim_le_one_of_four_on_sphere hq.isCollisionFree hcirc
  have hdim_eq : configDim q = 2 := by omega
  obtain ⟨_, Δ, hΔ_ne, hΔ_sum, hΔ_q, hDzi⟩ :=
    (isCentralConfigWith_iff_dziobek_of_configDim_eq (by omega) hm hdim_eq).mp hq
  let v : Fin 4 → E := fun i ↦ q i - O
  have hv_cf : IsCollisionFree v := isCollisionFree_iff.mpr fun i j hij h ↦
    hq.isCollisionFree.ne hij (sub_left_inj.mp h)
  have hv_sum : ∑ i, Δ i • v i = 0 := by
    simp only [v, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hΔ_sum, zero_smul, sub_zero]
    exact hΔ_q
  obtain ⟨σ, hΔ0, hΔ2, hΔ1, hΔ3⟩ := exists_two_pos_two_neg_on_sphere hv_cf hcirc hΔ_ne hΔ_sum hv_sum
  have hlt_R : ∀ i j : Fin 4, i ≠ j → Δ i * Δ j < 0 → ‖q i - q j‖ < R := fun i j hij hprod ↦ by
    have h := hDzi i j hij
    have hpos : 0 < 1 / ‖q i - q j‖ ^ 3 - 1 / R ^ 3 := by
      rw [hR3]; nlinarith [mul_pos (hm i) (hm j)]
    have hq_pos : 0 < ‖q i - q j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hij))
    have hcube := (one_div_lt_one_div (pow_pos hR 3) (pow_pos hq_pos 3)).mp (by linarith)
    by_contra hge; linarith [pow_le_pow_left₀ hR.le (not_lt.mp hge) 3]
  have hgt_R : ∀ i j : Fin 4, i ≠ j → 0 < Δ i * Δ j → R < ‖q i - q j‖ := fun i j hij hprod ↦ by
    have h := hDzi i j hij
    have hneg : 1 / ‖q i - q j‖ ^ 3 - 1 / R ^ 3 < 0 := by
      rw [hR3]; nlinarith [mul_pos (hm i) (hm j)]
    have hq_pos : 0 < ‖q i - q j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hij))
    have hcube := (one_div_lt_one_div (pow_pos hq_pos 3) (pow_pos hR 3)).mp (by linarith)
    by_contra hge; linarith [pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hge) 3]
  refine ⟨sqrt_two_mul_radius_lt_of_cocircular_signs hq.isCollisionFree hdim hr hR hO hcirc
    hΔ_sum hΔ_q σ hΔ0 hΔ2 hΔ1 hΔ3 hlt_R hgt_R, ?_⟩
  have h02 : R < ‖q (σ 0) - q (σ 2)‖ :=
    hgt_R (σ 0) (σ 2) (σ.injective.ne (by decide)) (mul_pos hΔ0 hΔ2)
  have htri : ‖q (σ 0) - q (σ 2)‖ ≤ 2 * r := by
    calc ‖q (σ 0) - q (σ 2)‖ = ‖(q (σ 0) - O) - (q (σ 2) - O)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖q (σ 0) - O‖ + ‖q (σ 2) - O‖ := norm_sub_le _ _
      _ = 2 * r := by rw [hcirc, hcirc]; ring
  exact lt_of_lt_of_le h02 htri

private lemma plane_vectorSpan_eq_orth [FiniteDimensional ℝ E]
    (hfin : Module.finrank ℝ E = 3) (q₄ : Fin 4 → E) {O n : E} (hn : ‖n‖ = 1)
    (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0) (hcf : IsCollisionFree q₄)
    {r : ℝ} (hcirc : ∀ i, ‖q₄ i - O‖ = r) :
    vectorSpan ℝ (Set.range q₄) = (Submodule.span ℝ ({n} : Set E))ᗮ ∧
      configDim q₄ = 2 ∧ O ∈ affineSpan ℝ (Set.range q₄) := by
  have hV_le_P : vectorSpan ℝ (Set.range q₄) ≤ (Submodule.span ℝ ({n} : Set E))ᗮ := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ q₄ 0, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      show q₄ i - q₄ 0 = (q₄ i - O) - (q₄ 0 - O) by abel, inner_sub_left, hplane i, hplane 0,
      sub_zero]
  have hP_fin : Module.finrank ℝ (Submodule.span ℝ ({n} : Set E))ᗮ = 2 := by
    have hadd := (Submodule.span ℝ ({n} : Set E)).finrank_add_finrank_orthogonal
    have hn_ne : n ≠ 0 := fun h ↦ by simp [h] at hn
    rw [finrank_span_singleton hn_ne, hfin] at hadd
    omega
  have hdim_le : configDim q₄ ≤ 2 := by
    rw [configDim_def, ← hP_fin]; exact Submodule.finrank_mono hV_le_P
  have hnot_col := not_configDim_le_one_of_four_on_sphere hcf hcirc
  have hdim_eq : configDim q₄ = 2 := by omega
  have hV_eq_P : vectorSpan ℝ (Set.range q₄) = (Submodule.span ℝ ({n} : Set E))ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hV_le_P (by rw [← configDim_def, hdim_eq, hP_fin])
  have hO_mem : O ∈ affineSpan ℝ (Set.range q₄) := by
    have hv : O -ᵥ q₄ 0 ∈ (affineSpan ℝ (Set.range q₄)).direction := by
      rw [direction_affineSpan, hV_eq_P, vsub_eq_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_left,
        show O - q₄ 0 = -(q₄ 0 - O) by abel, inner_neg_left, hplane 0, neg_zero]
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))
  exact ⟨hV_eq_P, hdim_eq, hO_mem⟩

private lemma snoc_plane_configDim_eq_three
    (hfin : Module.finrank ℝ E = 3) (q₄ : Fin 4 → E) {O n : E}
    (hV_eq : vectorSpan ℝ (Set.range q₄) = (Submodule.span ℝ ({n} : Set E))ᗮ)
    {q₅ : E} (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0) (hz : ⟪q₅ - O, n⟫_ℝ ≠ 0) :
    configDim (Fin.snoc q₄ q₅) = 3 := by
  have hsub :
      (Submodule.span ℝ ({n} : Set E))ᗮ ≤ vectorSpan ℝ (Set.range (Fin.snoc q₄ q₅)) := by
    rw [← hV_eq]; exact vectorSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩)
  have hmem5 : q₅ - q₄ 0 ∈ vectorSpan ℝ (Set.range (Fin.snoc q₄ q₅)) := by
    have h1 : q₅ = Fin.snoc (α := fun _ ↦ E) q₄ q₅ (Fin.last 4) := by rw [Fin.snoc_last]
    have h0 : q₄ 0 = Fin.snoc (α := fun _ ↦ E) q₄ q₅ (0 : Fin 4).castSucc := by
      rw [Fin.snoc_castSucc]
    rw [h1, h0]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
  have htop : vectorSpan ℝ (Set.range (Fin.snoc q₄ q₅)) = ⊤ := by
    rw [eq_top_iff]; intro v _; let t : ℝ := ⟪v, n⟫_ℝ / ⟪q₅ - O, n⟫_ℝ
    have hvP : v - t • (q₅ - q₄ 0) ∈ (Submodule.span ℝ ({n} : Set E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
        show q₅ - q₄ 0 = (q₅ - O) - (q₄ 0 - O) by abel, inner_sub_left, hplane 0, sub_zero,
        div_mul_cancel₀ _ hz, sub_self]
    simpa [sub_add_cancel] using (vectorSpan ℝ (Set.range (Fin.snoc q₄ q₅))).add_mem (hsub hvP)
      ((vectorSpan ℝ (Set.range (Fin.snoc q₄ q₅))).smul_mem t hmem5)
  rw [configDim_def, htop, finrank_top, hfin]

private lemma snoc_mass_pos {m₄ : Fin 4 → ℝ} (hm₄ : ∀ k, 0 < m₄ k) {m₅ : ℝ} (hm₅ : 0 < m₅) :
    ∀ k : Fin 5, 0 < Fin.snoc (α := fun _ ↦ ℝ) m₄ m₅ k := fun k ↦ by
  induction k using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact hm₅
  | cast i => rw [Fin.snoc_castSucc]; exact hm₄ i

private lemma norm_eq_of_inv_cube_eq {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (heq : 1 / x ^ 3 = 1 / R ^ 3) : x = R := by
  have hcube : x ^ 3 = R ^ 3 := by
    have h := (div_eq_div_iff (pow_pos hx 3).ne' (pow_pos hR 3).ne').mp heq; linarith
  exact (pow_left_inj₀ hx.le hR.le (by decide : 3 ≠ 0)).mp hcube

private lemma brehm_pyramid_exists_aux
    (hfin : Module.finrank ℝ E = 3)
    {m₄ : Fin 4 → ℝ} (hm₄ : ∀ k, 0 < m₄ k) {q₄ : Fin 4 → E} {O n : E} (hn : ‖n‖ = 1)
    (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0)
    (hV_eq : vectorSpan ℝ (Set.range q₄) = (Submodule.span ℝ ({n} : Set E))ᗮ)
    {lam₄ : ℝ} (hq₄ : IsCentralConfigWith m₄ q₄ lam₄) (hdim₄ : configDim q₄ = 2)
    {r R h : ℝ} (hcirc : ∀ i, ‖q₄ i - O‖ = r) (hR_pos : 0 < R)
    (hR3 : 1 / R ^ 3 = lam₄ / totalMass m₄) (hh_sq : h ^ 2 = R ^ 2 - r ^ 2)
    {m₅ : ℝ} (hm₅ : 0 < m₅) {s : ℝ} (hs : s = h ∨ s = -h) (hh_pos : 0 < h) :
    configDim (Fin.snoc q₄ (O + s • n)) = 3 ∧
      IsCentralConfig (Fin.snoc m₄ m₅) (Fin.snoc q₄ (O + s • n)) ∧
      ∀ i : Fin 4, ‖q₄ i - (O + s • n)‖ = R := by
  have hs_sq : s ^ 2 = h ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> linarith
  let q₅ : E := O + s • n
  have hdist5 : ∀ i : Fin 4, ‖q₄ i - q₅‖ = R := fun i ↦ by
    have hsq : ‖q₄ i - q₅‖ ^ 2 = R ^ 2 := by
      rw [show q₄ i - q₅ = (q₄ i - O) - s • n by dsimp [q₅]; abel, norm_sub_sq_real, hcirc i,
        real_inner_smul_right, hplane i, mul_zero, norm_smul, Real.norm_eq_abs, hn, mul_one,
        sq_abs, hs_sq, hh_sq]; ring
    nlinarith [norm_nonneg (q₄ i - q₅)]
  have hq5_z : ⟪q₅ - O, n⟫_ℝ = s := by
    rw [show q₅ - O = s • n by dsimp [q₅]; abel, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hdim5 : configDim (Fin.snoc q₄ q₅) = 3 :=
    snoc_plane_configDim_eq_three hfin q₄ hV_eq hplane (hq5_z.symm ▸ hs_ne)
  have hm5_pos : ∀ k : Fin 5, 0 < Fin.snoc (α := fun _ ↦ ℝ) m₄ m₅ k := snoc_mass_pos hm₄ hm₅
  have hM₄_pos : 0 < totalMass m₄ := totalMass_pos (by omega) hm₄
  have hM5_pos : 0 < totalMass (Fin.snoc m₄ m₅) := totalMass_pos (by omega) hm5_pos
  obtain ⟨_, Δ₄, hΔ₄_ne, hΔ₄_sum, hΔ₄_q, hDzi₄⟩ :=
    (isCentralConfigWith_iff_dziobek_of_configDim_eq (by omega) hm₄ hdim₄).mp hq₄
  let lam₅ : ℝ := (totalMass (Fin.snoc m₄ m₅) / totalMass m₄) * lam₄
  let Δ₅ : Fin 5 → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Δ₄ 0
  have hΔ₅_last : Δ₅ (Fin.last 4) = 0 := Fin.snoc_last (α := fun _ ↦ ℝ) 0 Δ₄
  have hΔ₅_cast : ∀ i : Fin 4, Δ₅ i.castSucc = Δ₄ i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 0 Δ₄ i
  have hm₅_cast : ∀ i : Fin 4, Fin.snoc (α := fun _ ↦ ℝ) m₄ m₅ i.castSucc = m₄ i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) m₅ m₄ i
  have hq₅_last : Fin.snoc (α := fun _ ↦ E) q₄ q₅ (Fin.last 4) = q₅ :=
    Fin.snoc_last (α := fun _ ↦ E) q₅ q₄
  have hq₅_cast : ∀ i : Fin 4, Fin.snoc (α := fun _ ↦ E) q₄ q₅ i.castSucc = q₄ i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ E) q₅ q₄ i
  have hcf5 : IsCollisionFree (Fin.snoc q₄ q₅) := isCollisionFree_iff.mpr <|
    Fin.lastCases
      (Fin.lastCases (fun h _ ↦ absurd rfl h) fun j' _ heq ↦ by
        rw [hq₅_last, hq₅_cast] at heq
        have := hdist5 j'; rw [← heq, sub_self, norm_zero] at this; linarith)
      (fun i' ↦ Fin.lastCases
        (fun _ heq ↦ by
          rw [hq₅_last, hq₅_cast] at heq
          have := hdist5 i'; rw [heq, sub_self, norm_zero] at this; linarith)
        (fun j' hij heq ↦ by
          rw [hq₅_cast, hq₅_cast] at heq
          exact hq₄.isCollisionFree.ne (fun h ↦ hij (congrArg Fin.castSucc h)) heq))
  have hlam5_div : lam₅ / totalMass (Fin.snoc m₄ m₅) = lam₄ / totalMass m₄ := by
    dsimp [lam₅]; field_simp [hM5_pos.ne', hM₄_pos.ne']
  have hcc5 : IsCentralConfigWith (Fin.snoc m₄ m₅) (Fin.snoc q₄ q₅) lam₅ :=
    (isCentralConfigWith_iff_dziobek_of_configDim_eq (by omega) hm5_pos hdim5).mpr
      ⟨hcf5, Δ₅, fun h0 ↦ hΔ₄_ne (funext fun i ↦ by rw [← hΔ₅_cast i, h0]; rfl),
        by rw [Fin.sum_univ_castSucc]; simp_rw [hΔ₅_cast, hΔ₅_last, hΔ₄_sum, add_zero],
        by rw [Fin.sum_univ_castSucc]; simp_rw [hΔ₅_cast, hΔ₅_last, hq₅_cast, hq₅_last, hΔ₄_q,
          zero_smul, add_zero],
        Fin.lastCases
          (Fin.lastCases (fun h ↦ absurd rfl h) fun j' _ ↦ by
            rw [hΔ₅_last, hΔ₅_cast, hq₅_last, hq₅_cast, hlam5_div, norm_sub_rev, hdist5 j', hR3]
            simp)
          (fun i' ↦ Fin.lastCases
            (fun _ ↦ by
              rw [hΔ₅_last, hΔ₅_cast, hq₅_last, hq₅_cast, hlam5_div, hdist5 i', hR3]
              simp)
            (fun j' hij ↦ by
              rw [hΔ₅_cast, hΔ₅_cast, hm₅_cast, hm₅_cast, hq₅_cast, hq₅_cast, hlam5_div]
              exact hDzi₄ i' j' fun h ↦ hij (congrArg Fin.castSucc h)))⟩
  exact ⟨hdim5, hcc5.isCentralConfig, hdist5⟩

private lemma brehm_pyramid_unique_aux
    {m₄ : Fin 4 → ℝ} (hm₄ : ∀ k, 0 < m₄ k) {q₄ : Fin 4 → E} {O n : E} (hn : ‖n‖ = 1)
    (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0)
    (hV_eq : vectorSpan ℝ (Set.range q₄) = (Submodule.span ℝ ({n} : Set E))ᗮ)
    {lam₄ : ℝ} (hq₄ : IsCentralConfigWith m₄ q₄ lam₄) (hdim₄ : configDim q₄ = 2)
    {r R h : ℝ} (hcirc : ∀ i, ‖q₄ i - O‖ = r) (hR_pos : 0 < R)
    (hR3 : 1 / R ^ 3 = lam₄ / totalMass m₄) (hh_pos : 0 < h) (hh_sq : h ^ 2 = R ^ 2 - r ^ 2)
    {m₅ : ℝ} (hm₅ : 0 < m₅) {q₅ : E} (hdim5 : configDim (Fin.snoc q₄ q₅) = 3)
    (hcc : IsCentralConfig (Fin.snoc m₄ m₅) (Fin.snoc q₄ q₅)) :
    (q₅ = O + h • n ∨ q₅ = O - h • n) ∧ (∀ i : Fin 4, ‖q₄ i - q₅‖ = R) ∧
      |⟪q₅ - O, n⟫_ℝ| = h := by
  have hm5_pos : ∀ k : Fin 5, 0 < Fin.snoc (α := fun _ ↦ ℝ) m₄ m₅ k := snoc_mass_pos hm₄ hm₅
  have hM₄_pos : 0 < totalMass m₄ := totalMass_pos (by omega) hm₄
  have hM5_pos : 0 < totalMass (Fin.snoc m₄ m₅) := totalMass_pos (by omega) hm5_pos
  obtain ⟨_, Δ₄, hΔ₄_ne, hΔ₄_sum, hΔ₄_q, _⟩ :=
    (isCentralConfigWith_iff_dziobek_of_configDim_eq (by omega) hm₄ hdim₄).mp hq₄
  obtain ⟨lam₅, hcc5⟩ := isCentralConfig_iff.mp hcc
  obtain ⟨hcf5, Δ, hΔ_ne, hΔ_sum, hΔ_q, hDzi5⟩ :=
    (isCentralConfigWith_iff_dziobek_of_configDim_eq (by omega) hm5_pos hdim5).mp hcc5
  let Δ₀ : Fin 5 → ℝ := Fin.snoc (α := fun _ ↦ ℝ) Δ₄ 0
  have hΔ₀_last : Δ₀ (Fin.last 4) = 0 := Fin.snoc_last (α := fun _ ↦ ℝ) 0 Δ₄
  have hΔ₀_cast : ∀ i : Fin 4, Δ₀ i.castSucc = Δ₄ i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) 0 Δ₄ i
  have hq₅_last : Fin.snoc (α := fun _ ↦ E) q₄ q₅ (Fin.last 4) = q₅ :=
    Fin.snoc_last (α := fun _ ↦ E) q₅ q₄
  have hq₅_cast : ∀ i : Fin 4, Fin.snoc (α := fun _ ↦ E) q₄ q₅ i.castSucc = q₄ i :=
    fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ E) q₅ q₄ i
  obtain ⟨c, hc⟩ := barycentric_eq_smul_of_configDim_eq (by omega) hdim5 (Δ₁ := Δ₀)
    (fun h0 ↦ hΔ₄_ne (funext fun i ↦ by rw [← hΔ₀_cast i, h0]; rfl))
    (by rw [Fin.sum_univ_castSucc]; simp_rw [hΔ₀_cast, hΔ₀_last, hΔ₄_sum, add_zero])
    (by rw [Fin.sum_univ_castSucc]; simp_rw [hΔ₀_cast, hΔ₀_last, hq₅_cast, hq₅_last, hΔ₄_q,
      zero_smul, add_zero]) hΔ_sum hΔ_q
  obtain ⟨hequid, hcc4', _⟩ := dziobek_subconfig_of_delta_eq_zero hm5_pos hΔ_ne hΔ_sum hΔ_q
    hDzi5 hcf5 (k := Fin.last 4) (by rw [hc, Pi.smul_apply, hΔ₀_last, smul_zero])
  rw [show Fin.snoc (α := fun _ ↦ ℝ) m₄ m₅ ∘ (Fin.last 4).succAbove = m₄ from funext fun i ↦ by
      rw [Function.comp_apply, Fin.succAbove_last]
      exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) m₅ m₄ i,
    show Fin.snoc (α := fun _ ↦ E) q₄ q₅ ∘ (Fin.last 4).succAbove = q₄ from
      funext fun i ↦ by rw [Function.comp_apply, Fin.succAbove_last]; exact hq₅_cast i] at hcc4'
  have hlam5_div : lam₅ / totalMass (Fin.snoc m₄ m₅) = 1 / R ^ 3 := by
    rw [hR3, ← hcc4'.unique_lam (by omega) hq₄]; field_simp [hM5_pos.ne', hM₄_pos.ne']
  have hdist5 : ∀ i : Fin 4, ‖q₄ i - q₅‖ = R := fun i ↦ by
    have hne : q₄ i ≠ q₅ := by
      have h := hcf5.ne (Fin.castSucc_ne_last i); rwa [hq₅_cast, hq₅_last] at h
    refine norm_eq_of_inv_cube_eq (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hR_pos ?_
    have heq := hequid i.castSucc (Fin.castSucc_ne_last i)
    rwa [hq₅_cast, hq₅_last, hlam5_div] at heq
  let z : ℝ := ⟪q₅ - O, n⟫_ℝ
  let p : E := q₅ - z • n
  have hp_orth : ⟪p - O, n⟫_ℝ = 0 := by
    rw [show p - O = (q₅ - O) - z • n by dsimp [p]; abel, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]
  have hp_dist : ∀ i : Fin 4, ‖q₄ i - p‖ ^ 2 = R ^ 2 - z ^ 2 := fun i ↦ by
    have horth : ⟪q₄ i - p, n⟫_ℝ = 0 := by
      rw [show q₄ i - p = (q₄ i - O) - (p - O) by abel, inner_sub_left, hplane i, hp_orth,
        sub_zero]
    have hsq : ‖q₄ i - q₅‖ ^ 2 = ‖q₄ i - p‖ ^ 2 + z ^ 2 := by
      rw [show q₄ i - q₅ = (q₄ i - p) - z • n by dsimp [p]; abel, norm_sub_sq_real,
        real_inner_smul_right, horth, mul_zero, norm_smul, Real.norm_eq_abs, hn, mul_one,
        sq_abs]; ring
    rw [hdist5 i] at hsq; linarith
  have hp_eq_O : p = O := by
    have horth_diff : ∀ i : Fin 4, ⟪q₄ i - q₄ 0, p - O⟫_ℝ = 0 := fun i ↦ by
      have h1 : ‖(q₄ i - O) - (p - O)‖ ^ 2 = ‖(q₄ 0 - O) - (p - O)‖ ^ 2 := by
        simp only [sub_sub_sub_cancel_right, hp_dist]
      rw [norm_sub_sq_real (q₄ i - O) (p - O), norm_sub_sq_real (q₄ 0 - O) (p - O),
        hcirc i, hcirc 0] at h1
      have h2 : ⟪q₄ i - q₄ 0, p - O⟫_ℝ = ⟪q₄ i - O, p - O⟫_ℝ - ⟪q₄ 0 - O, p - O⟫_ℝ := by
        rw [← inner_sub_left, sub_sub_sub_cancel_right]
      linarith
    have hmem : p - O ∈ Submodule.span ℝ (Set.range fun i : Fin 4 ↦ q₄ i -ᵥ q₄ 0) := by
      rw [← vectorSpan_range_eq_span_range_vsub_right ℝ q₄ 0, hV_eq,
        Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hp_orth
    have hself_gen : ∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin 4 ↦ q₄ i -ᵥ q₄ 0),
        ⟪w, p - O⟫_ℝ = 0 := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; exact horth_diff i
      | zero => exact inner_zero_left _
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul r _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hself_gen (p - O) hmem))
  have hq₅_eq : q₅ = O + z • n := by dsimp [p] at hp_eq_O; rw [← hp_eq_O]; abel
  have hz_sq : z ^ 2 = h ^ 2 := by have h0 := hp_dist 0; rw [hp_eq_O, hcirc 0] at h0; linarith
  have hz_abs : |z| = h := by rw [← sq_abs] at hz_sq; nlinarith [abs_nonneg z]
  refine ⟨?_, hdist5, hz_abs⟩
  rcases eq_or_eq_neg_of_sq_eq_sq z h hz_sq with hz | hz
  · left; rw [hq₅_eq, hz]
  · right; rw [hq₅_eq, hz, neg_smul, ← sub_eq_add_neg]

/-- **Brehm pyramid existence, uniqueness, and height bounds**: given a $4$-body positive-mass
central configuration lying on a sphere of radius $r > 0$ centered at $O$ inside the $2$-plane
through $O$ with unit normal $n$ in a $3$-dimensional real inner-product space, and a fifth
positive mass $m_5$, the two apexes $O \pm h \cdot n$ with
$R = (M_4 / \lambda_4)^{1/3}$ and $h = \sqrt{R^2 - r^2}$ yield the unique $3$-dimensional
$5$-body central configurations extending $(m_4, q_4)$ with mass $m_5$, equidistant at $R$ from
the base bodies and satisfying $R\sqrt{2}/2 < h < R\sqrt{3}/2$ and $r < h < \sqrt{3}\,r$. -/
theorem brehm_pyramid_exists_unique [FiniteDimensional ℝ E]
    (hfin : Module.finrank ℝ E = 3)
    {m₄ : Fin 4 → ℝ} (hm₄ : ∀ k, 0 < m₄ k)
    {q₄ : Fin 4 → E} {O n : E} (hn : ‖n‖ = 1) (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0)
    {lam₄ : ℝ} (hq₄ : IsCentralConfigWith m₄ q₄ lam₄)
    {r : ℝ} (hr : 0 < r) (hcirc : ∀ i, ‖q₄ i - O‖ = r) {m₅ : ℝ} (hm₅ : 0 < m₅) :
    let R : ℝ := (totalMass m₄ / lam₄) ^ ((1 : ℝ) / 3)
    let h : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
    0 < R ∧ 0 < h ∧ R * Real.sqrt 2 / 2 < h ∧ h < R * Real.sqrt 3 / 2 ∧
      r < h ∧ h < Real.sqrt 3 * r ∧
      (∀ s : ℝ, s = h ∨ s = -h →
        configDim (Fin.snoc q₄ (O + s • n)) = 3 ∧
          IsCentralConfig (Fin.snoc m₄ m₅) (Fin.snoc q₄ (O + s • n)) ∧
          ∀ i : Fin 4, ‖q₄ i - (O + s • n)‖ = R) ∧
      (∀ q₅ : E,
        configDim (Fin.snoc q₄ q₅) = 3 →
        IsCentralConfig (Fin.snoc m₄ m₅) (Fin.snoc q₄ q₅) →
          (q₅ = O + h • n ∨ q₅ = O - h • n) ∧ (∀ i : Fin 4, ‖q₄ i - q₅‖ = R) ∧
          R * Real.sqrt 2 / 2 < |⟪q₅ - O, n⟫_ℝ| ∧ |⟪q₅ - O, n⟫_ℝ| < R * Real.sqrt 3 / 2) := by
  obtain ⟨hV_eq, hdim₄, hO_mem⟩ :=
    plane_vectorSpan_eq_orth hfin q₄ hn hplane hq₄.isCollisionFree hcirc
  have hM₄_pos : 0 < totalMass m₄ := totalMass_pos (by omega) hm₄
  have hlam₄_pos : 0 < lam₄ := hq₄.lam_pos hm₄ (by omega)
  let R : ℝ := (totalMass m₄ / lam₄) ^ ((1 : ℝ) / 3)
  let h : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hM₄_pos hlam₄_pos) _
  have hR_cube : R ^ 3 = totalMass m₄ / lam₄ := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hM₄_pos hlam₄_pos).le]; norm_num
  have hR3 : 1 / R ^ 3 = lam₄ / totalMass m₄ := by rw [hR_cube, one_div_div]
  obtain ⟨hR_lo, hR_hi⟩ := cocircular_four_centralConfig_radius_bounds hm₄ hq₄ hdim₄.le hr hO_mem
    hcirc R hR_pos hR3
  have hR2_lo : 2 * r ^ 2 < R ^ 2 := by
    have hsq := pow_lt_pow_left₀ hR_lo (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hR2_hi : R ^ 2 < 4 * r ^ 2 := by
    have hsq := pow_lt_pow_left₀ hR_hi hR_pos.le two_ne_zero
    linarith
  have hh_sq : h ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by nlinarith)
  have hh_lo_R : R * Real.sqrt 2 / 2 < h := lt_of_pow_lt_pow_left₀ 2 hh_pos.le <| by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, hh_sq]; nlinarith
  have hh_hi_R : h < R * Real.sqrt 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hh_sq]; nlinarith
  have hh_lo_r : r < h := lt_of_pow_lt_pow_left₀ 2 hh_pos.le (by nlinarith)
  have hh_hi_r : h < Real.sqrt 3 * r := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hh_sq]; nlinarith
  refine ⟨hR_pos, hh_pos, hh_lo_R, hh_hi_R, hh_lo_r, hh_hi_r,
    fun s hs ↦ brehm_pyramid_exists_aux hfin hm₄ hn hplane hV_eq hq₄ hdim₄ hcirc hR_pos hR3 hh_sq
      hm₅ hs hh_pos,
    fun q₅ hdim5 hcc5 ↦ ?_⟩
  obtain ⟨hq₅, hdist, habs⟩ := brehm_pyramid_unique_aux hm₄ hn hplane hV_eq hq₄ hdim₄ hcirc
    hR_pos hR3 hh_pos hh_sq hm₅ hdim5 hcc5
  exact ⟨hq₅, hdist, habs.symm ▸ hh_lo_R, habs.symm ▸ hh_hi_R⟩

/-- **Brehm's pyramid height inequalities**: in any $3$-dimensional $5$-body positive-mass
central configuration whose first four bodies form a cocircular central configuration on a sphere
of radius $r > 0$ around $O$ in the $2$-plane through $O$ with unit normal $n$, the fifth body
$q_5$ is equidistant from the base bodies and its height $|\langle q_5 - O, n \rangle|$ satisfies
$\|q_4(0) - q_5\|\sqrt{2}/2 < |\langle q_5 - O, n \rangle| < \|q_4(0) - q_5\|\sqrt{3}/2$ and
$r < |\langle q_5 - O, n \rangle| < \sqrt{3}\,r$. -/
theorem brehm_height_bounds [FiniteDimensional ℝ E]
    (hfin : Module.finrank ℝ E = 3)
    {m₄ : Fin 4 → ℝ} (hm₄ : ∀ k, 0 < m₄ k)
    {q₄ : Fin 4 → E} {O n : E} (hn : ‖n‖ = 1) (hplane : ∀ i, ⟪q₄ i - O, n⟫_ℝ = 0)
    {lam₄ : ℝ} (hq₄ : IsCentralConfigWith m₄ q₄ lam₄)
    {r : ℝ} (hr : 0 < r) (hcirc : ∀ i, ‖q₄ i - O‖ = r)
    {m₅ : ℝ} (hm₅ : 0 < m₅) {q₅ : E}
    (hdim : configDim (Fin.snoc q₄ q₅) = 3)
    (hcc : IsCentralConfig (Fin.snoc m₄ m₅) (Fin.snoc q₄ q₅)) :
    (∀ i : Fin 4, ‖q₄ i - q₅‖ = ‖q₄ 0 - q₅‖) ∧
      ‖q₄ 0 - q₅‖ * Real.sqrt 2 / 2 < |⟪q₅ - O, n⟫_ℝ| ∧
      |⟪q₅ - O, n⟫_ℝ| < ‖q₄ 0 - q₅‖ * Real.sqrt 3 / 2 ∧
      r < |⟪q₅ - O, n⟫_ℝ| ∧ |⟪q₅ - O, n⟫_ℝ| < Real.sqrt 3 * r := by
  obtain ⟨_, _, _, _, hlo_r, hhi_r, _, huniq⟩ :=
    brehm_pyramid_exists_unique hfin hm₄ hn hplane hq₄ hr hcirc hm₅
  obtain ⟨hq₅, hdist, hlo_R, hhi_R⟩ := huniq q₅ hdim hcc
  have h0 : ‖q₄ 0 - q₅‖ = (totalMass m₄ / lam₄) ^ ((1 : ℝ) / 3) := hdist 0
  have hz_eq :
      |⟪q₅ - O, n⟫_ℝ| = Real.sqrt (((totalMass m₄ / lam₄) ^ ((1 : ℝ) / 3)) ^ 2 - r ^ 2) := by
    rcases hq₅ with rfl | rfl
    · simp [real_inner_smul_left, hn, abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp [sub_eq_add_neg, real_inner_smul_left, hn, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨fun i ↦ (hdist i).trans h0.symm, h0.symm ▸ hlo_R, h0.symm ▸ hhi_R,
    hz_eq ▸ hlo_r, hz_eq ▸ hhi_r⟩

end CocircularAndBrehm



section FlatDziobekObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A $5$-body positive-mass central configuration of affine dimension at most $2$ cannot satisfy
Dziobek's equations with any vanishing barycentric coordinate $\Delta_k = 0$. -/
theorem not_flat_dziobek_five_of_delta_zero
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {q : Fin 5 → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hdim : configDim q ≤ 2)
    {Δ : Fin 5 → ℝ} (hΔ_ne : Δ ≠ 0) (hΔ_sum : ∑ i, Δ i = 0) (hΔ_q : ∑ i, Δ i • q i = 0)
    (hDzi : ∀ i j, i ≠ j →
      m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) = -(Δ i * Δ j))
    {k : Fin 5} (hk : Δ k = 0) : False := by
  obtain ⟨hequid, hcc', _⟩ :=
    dziobek_subconfig_of_delta_eq_zero hm hΔ_ne hΔ_sum hΔ_q hDzi hq.isCollisionFree hk
  let m' : Fin 4 → ℝ := m ∘ k.succAbove
  let q' : Fin 4 → E := q ∘ k.succAbove
  let lam' : ℝ := (totalMass m' / totalMass m) * lam
  have hm' : ∀ j, 0 < m' j := fun j ↦ hm (k.succAbove j)
  have hlam'_div : lam' / totalMass m' = lam / totalMass m := by
    dsimp [lam']; field_simp [(totalMass_pos (by omega) hm').ne']
  set R : ℝ := ‖q' 0 - q k‖
  have hR_pos : 0 < R :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne (k.succAbove_ne 0)))
  have hR3 : 1 / R ^ 3 = lam' / totalMass m' := by
    rw [hlam'_div]; exact hequid (k.succAbove 0) (k.succAbove_ne 0)
  have hcirc : ∀ i : Fin 4, ‖q' i - q k‖ = R := fun i ↦
    norm_eq_of_inv_cube_eq
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne (k.succAbove_ne i)))) hR_pos
      ((hequid (k.succAbove i) (k.succAbove_ne i)).trans
        (hequid (k.succAbove 0) (k.succAbove_ne 0)).symm)
  have hV_sub : vectorSpan ℝ (Set.range q') ≤ vectorSpan ℝ (Set.range q) :=
    vectorSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact ⟨k.succAbove i, rfl⟩)
  have hfin_V := finite_vectorSpan_range q 0
  have hdim_mono : configDim q' ≤ configDim q := by
    rw [configDim_def, configDim_def]; exact Submodule.finrank_mono hV_sub
  have hnot_col' : ¬ configDim q' ≤ 1 :=
    not_configDim_le_one_of_four_on_sphere hcc'.isCollisionFree hcirc
  have hV_eq : vectorSpan ℝ (Set.range q') = vectorSpan ℝ (Set.range q) :=
    Submodule.eq_of_le_of_finrank_eq hV_sub (by rw [← configDim_def, ← configDim_def]; omega)
  have hqk_mem : q k ∈ affineSpan ℝ (Set.range q') := by
    have hv : q k -ᵥ q' 0 ∈ (affineSpan ℝ (Set.range q')).direction := by
      rw [direction_affineSpan, hV_eq]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self k) (Set.mem_range_self (k.succAbove 0))
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))
  obtain ⟨hlo, _⟩ := cocircular_four_centralConfig_radius_bounds hm' hcc' (hdim_mono.trans hdim)
    hR_pos hqk_mem hcirc R hR_pos hR3
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  nlinarith

/-- Every $5$-body positive-mass central configuration of affine dimension at most $2$ whose
shifted Wintner–Conley matrix has rank $1$ admits a barycentric vector $\Delta$ with all
$\Delta_i \ne 0$ satisfying Dziobek's distance equations. -/
theorem dziobek_of_planar_five_rank_one
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k) {q : Fin 5 → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hdim : configDim q ≤ 2)
    (hrank : (shiftedWintnerConley m q lam).rank = 1) :
    ∃ Δ : Fin 5 → ℝ, (∀ i, Δ i ≠ 0) ∧ (∑ i, Δ i = 0) ∧ (∑ i, Δ i • q i = 0) ∧
      ∀ i j, i ≠ j →
        1 / ‖q i - q j‖ ^ 3 = lam / totalMass m - (Δ i / m i) * (Δ j / m j) := by
  obtain ⟨_, Δ, hΔ_ne, hΔ_sum, hΔ_q, hDzi⟩ :=
    (rank_shiftedWintnerConley_eq_one_iff hm).mp ⟨hq, hrank⟩
  refine ⟨Δ, fun k hk ↦ not_flat_dziobek_five_of_delta_zero hm hq hdim hΔ_ne hΔ_sum hΔ_q hDzi hk,
    hΔ_sum, hΔ_q, fun i j hij ↦ ?_⟩
  have h := hDzi i j hij; have hmi : m i ≠ 0 := (hm i).ne'; have hmj : m j ≠ 0 := (hm j).ne'
  have hmul : m i * m j * (1 / ‖q i - q j‖ ^ 3) =
      m i * m j * (lam / totalMass m - (Δ i / m i) * (Δ j / m j)) := by
    have hdiv : m i * m j * ((Δ i / m i) * (Δ j / m j)) = Δ i * Δ j := by field_simp [hmi, hmj]
    linarith
  exact mul_left_cancel₀ (mul_ne_zero hmi hmj) hmul

end FlatDziobekObstruction



section BrehmWitness


/-- For any positive fifth mass $m_5$, placing four unit-mass bodies at the vertices of a unit
horizontal square and a fifth body on the vertical axis above the origin yields a $3$-dimensional
$5$-body central configuration satisfying Brehm's height inequalities. -/
theorem exists_brehm_square_pyramid {m₅ : ℝ} (hm₅ : 0 < m₅) :
    ∃ (q₄ : Fin 4 → EuclideanSpace ℝ (Fin 3)) (q₅ : EuclideanSpace ℝ (Fin 3)),
      (∀ i, q₄ i 2 = 0) ∧ (∀ i, ‖q₄ i‖ = 1) ∧ configDim (Fin.snoc q₄ q₅) = 3 ∧
      IsCentralConfig (Fin.snoc (fun _ : Fin 4 ↦ (1 : ℝ)) m₅) (Fin.snoc q₄ q₅) ∧
      ‖q₄ 0 - q₅‖ * Real.sqrt 2 / 2 < |q₅ 2| ∧ |q₅ 2| < ‖q₄ 0 - q₅‖ * Real.sqrt 3 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let q₄ : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁]
  let m₄ : Fin 4 → ℝ := fun _ ↦ 1
  have hm₄ : ∀ k, 0 < m₄ k := fun _ ↦ zero_lt_one
  have hplane : ∀ i : Fin 4, q₄ i 2 = 0 := fun i ↦ by fin_cases i <;> simp [q₄, e₀, e₁]
  have hn : ‖n‖ = 1 := by simp [n]
  have hplane' : ∀ i : Fin 4, ⟪q₄ i - 0, n⟫_ℝ = 0 := fun i ↦ by
    simp [n, EuclideanSpace.inner_single_right, hplane i]
  have hfin3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hcirc : ∀ i : Fin 4, ‖q₄ i - 0‖ = 1 := fun i ↦ by
    fin_cases i <;> simp [q₄, he0_norm, he1_norm]
  have hside : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫_ℝ = 0 →
      ‖u - v‖ = Real.sqrt 2 := fun u v hu hv huv ↦ by
    have hsq : ‖u - v‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hu, hv, huv]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiag : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → ‖u - (-u)‖ = 2 := fun u hu ↦ by
    rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, Real.norm_of_nonneg zero_le_two, hu, mul_one]
  have hdist : ∀ i j : Fin 4, i ≠ j →
      (‖q₄ i - q₄ j‖ = Real.sqrt 2 ∧ (i.val + j.val) % 2 = 1) ∨
      (‖q₄ i - q₄ j‖ = 2 ∧ (i.val + j.val) % 2 = 0) := by
    have hs01 := hside e₀ e₁ he0_norm he1_norm he01
    have hs12 := hside e₁ (-e₀) he1_norm (by simp [he0_norm])
      (by rw [inner_neg_right, real_inner_comm, he01, neg_zero])
    have hs23 := hside (-e₀) (-e₁) (by simp [he0_norm]) (by simp [he1_norm])
      (by rw [inner_neg_left, inner_neg_right, neg_neg, he01])
    have hs30 := hside (-e₁) e₀ (by simp [he1_norm]) he0_norm
      (by rw [inner_neg_left, real_inner_comm, he01, neg_zero])
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [q₄] at hij ⊢
    all_goals first
      | exact absurd rfl hij
      | exact Or.inl ⟨hs01, rfl⟩ | exact Or.inl ⟨by rw [norm_sub_rev]; exact hs01, rfl⟩
      | exact Or.inl ⟨hs12, rfl⟩ | exact Or.inl ⟨by rw [norm_sub_rev]; exact hs12, rfl⟩
      | exact Or.inl ⟨hs23, rfl⟩ | exact Or.inl ⟨by rw [norm_sub_rev]; exact hs23, rfl⟩
      | exact Or.inl ⟨hs30, rfl⟩ | exact Or.inl ⟨by rw [norm_sub_rev]; exact hs30, rfl⟩
      | exact Or.inr ⟨hdiag e₀ he0_norm, rfl⟩
      | exact Or.inr ⟨by rw [norm_sub_rev]; exact hdiag e₀ he0_norm, rfl⟩
      | exact Or.inr ⟨hdiag e₁ he1_norm, rfl⟩
      | exact Or.inr ⟨by rw [norm_sub_rev]; exact hdiag e₁ he1_norm, rfl⟩
  have hcf4 : IsCollisionFree q₄ := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 : ‖q₄ i - q₄ j‖ = 0 := by rw [heq, sub_self, norm_zero]
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rcases hdist i j hij with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  let lam₄ : ℝ := 4 * (1 / (Real.sqrt 2) ^ 3 + 1 / 8) / 2
  have hdiff_pos : 0 < (1 / (Real.sqrt 2) ^ 3 - 1 / 8) / 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hle2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    have h1 : (1 : ℝ) / 8 < 1 / (Real.sqrt 2) ^ 3 :=
      one_div_lt_one_div_of_lt (pow_pos (Real.sqrt_pos.mpr zero_lt_two) 3) (by nlinarith)
    linarith
  let c : ℝ := Real.sqrt ((1 / (Real.sqrt 2) ^ 3 - 1 / 8) / 2)
  have hc_sq : c ^ 2 = (1 / (Real.sqrt 2) ^ 3 - 1 / 8) / 2 := Real.sq_sqrt hdiff_pos.le
  let Δ : Fin 4 → ℝ := ![c, -c, c, -c]
  have hM4 : totalMass m₄ = 4 := by rw [totalMass_def, Fin.sum_univ_four]; norm_num [m₄]
  have hcc4 : IsCentralConfigWith m₄ q₄ lam₄ := by
    refine ((rank_shiftedWintnerConley_eq_one_iff hm₄).mpr ⟨hcf4, Δ,
      fun h0 ↦ (Real.sqrt_pos.mpr hdiff_pos).ne' (by simpa [Δ, c] using congr_fun h0 0),
      by rw [Fin.sum_univ_four]; simp [Δ],
      by rw [Fin.sum_univ_four]; simp [Δ, q₄], fun i j hij ↦ ?_⟩).1
    rw [hM4]
    have hΔ_prod : ∀ a b : Fin 4, ((a.val + b.val) % 2 = 1 → Δ a * Δ b = -(c ^ 2)) ∧
        ((a.val + b.val) % 2 = 0 → Δ a * Δ b = c ^ 2) := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [Δ] <;> ring
    rcases hdist i j hij with ⟨hnorm, hpar⟩ | ⟨hnorm, hpar⟩
    · rw [hnorm, (hΔ_prod i j).1 hpar]; dsimp [m₄, lam₄]; rw [hc_sq]; ring
    · rw [hnorm, (hΔ_prod i j).2 hpar]; dsimp [m₄, lam₄]; rw [hc_sq]; ring
  obtain ⟨_, _, _, _, _, _, hex, _⟩ :=
    brehm_pyramid_exists_unique hfin3 hm₄ hn hplane' hcc4 zero_lt_one hcirc hm₅
  let R : ℝ := (totalMass m₄ / lam₄) ^ ((1 : ℝ) / 3)
  let h : ℝ := Real.sqrt (R ^ 2 - 1 ^ 2)
  let q₅ : EuclideanSpace ℝ (Fin 3) := (0 : EuclideanSpace ℝ (Fin 3)) + h • n
  obtain ⟨hdim5, hcc5, _⟩ := hex h (Or.inl rfl)
  obtain ⟨_, hlo, hhi, _, _⟩ :=
    brehm_height_bounds hfin3 hm₄ hn hplane' hcc4 zero_lt_one hcirc hm₅ hdim5 hcc5
  have hq5_z : ⟪q₅ - 0, n⟫_ℝ = q₅ 2 := by simp [n, EuclideanSpace.inner_single_right]
  rw [hq5_z] at hlo hhi
  exact ⟨q₄, q₅, hplane, fun i ↦ by simpa using hcirc i, hdim5, hcc5, hlo, hhi⟩

end BrehmWitness

end Dynamics

end Papers.«arxiv_2308_12901»
