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

public import PaperLib.Analysis.Normed.SubmultiplicativeRay

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Direction Cones, Opposite Quadrants, Integral $\mathbb{Z}^3$ Bases, and Norm Expansion

This module formalizes the geometric, lattice-theoretic, and norm-expansion primitives for
constructing displacement vectors with prescribed direction cones and congruence classes:

- **Direction cones (`coneRegion`)**: the double cone $\Omega(\theta, \delta)$ of rays at angle
  $\beta \in [\theta - \delta, \theta + \delta]$, closedness, scaling invariance, open interior
  criterion via rotation and `Real.arctan`, and existence of nonzero coprime integer points in
  $\mathrm{int}\,\Omega(\theta, \delta)$.
- **Unit directions and opposite quadrants (`unitDir`, `InOppositeQuadrants`)**: normalized
  directions with respect to an arbitrary definite seminorm `N` on $\mathbb{R}^d$, opposite
  quadrants on $\mathbb{R}^2$, and eventual preservation of opposite quadrants and cone interior
  membership under convergence of `unitDir N`.
- **Integral $\mathbb{Z}^3$ bases and primitive pairs (`IsIntLatticeBasis3`,
  `IsPrimitivePair3`)**: unimodular basis characterization, row permutations and linear recurrence
  updates, unique integer coordinates, real linear independence, span equivalence, unit-square
  primitivity criterion, and base triples for induction.
- **General-dimension norm expansion (`tendsto_unitDir_norm_lt_norm_add`)**: arbitrary-norm
  expansion inequality $N(a_k) < N(a_k + b_k)$ along convergent rays, together with ray
  direction convergence (`tendsto_unitDir_of_ray`).
- **Concrete benchmark witnesses**: positive and negative cone, $\mathbb{Z}^3$ basis, primitive
  pair, and norm-expansion ray witnesses.

## Main declarations

- **Direction cones**: `coneRegion`, `coneRegion_def`, `mem_coneRegion_iff`, `zero_mem_coneRegion`,
  `smul_mem_coneRegion`, `neg_mem_coneRegion_iff`, `smul_mem_interior_coneRegion`,
  `neg_mem_interior_coneRegion_iff`, `isClosed_coneRegion`, `mem_interior_coneRegion_of_Ioo`,
  `exists_coprime_mem_interior_coneRegion`.
- **Unit directions & opposite quadrants**: `unitDir`, `unitDir_def`, `unitDir_apply`,
  `unitDir_zero`, `unitDir_neg`, `norm_unitDir_of_pos`, `unitDir_smul_of_pos`,
  `norm_smul_unitDir_of_pos`, `InOppositeQuadrants`, `inOppositeQuadrants_def`,
  `inOppositeQuadrants_iff`, `InOppositeQuadrants.symm`, `InOppositeQuadrants.ne_zero_left`,
  `InOppositeQuadrants.ne_zero_right`, `inOppositeQuadrants_self_neg_iff`,
  `InOppositeQuadrants.smul_of_pos_left`, `InOppositeQuadrants.smul_of_pos_right`,
  `eventually_inOppositeQuadrants_of_tendsto_unitDir`,
  `eventually_mem_interior_coneRegion_of_tendsto_unitDir`,
  `eventually_mem_interior_coneRegion_of_tendsto_unitDir_neg`.
- **$\mathbb{Z}^3$ lattice bases & primitive pairs**: `IsIntLatticeBasis3`,
  `isIntLatticeBasis3_def`, `isIntLatticeBasis3_iff`, `IsIntLatticeBasis3.swap_01`,
  `IsIntLatticeBasis3.swap_12`, `IsIntLatticeBasis3.perm`, `IsIntLatticeBasis3.linearUpdate`,
  `IsIntLatticeBasis3.linearUpdate_sub`, `IsIntLatticeBasis3.exists_unique_coords`,
  `IsIntLatticeBasis3.linearIndependent_real`,
  `isIntLatticeBasis3_iff_linearIndependent_span_eq_top`, `IsPrimitivePair3`,
  `isPrimitivePair3_def`, `isPrimitivePair3_iff`, `IsIntLatticeBasis3.isPrimitivePair3`,
  `IsPrimitivePair3.symm`, `IsPrimitivePair3.linearIndependent`,
  `IsPrimitivePair3.mem_span_int_of_mem_span_real`, `isPrimitivePair3_iff_span_real_inter`,
  `isPrimitivePair3_iff_unitSquare`, `exists_intLatticeBasis3_base`.
- **Norm expansion & ray direction convergence**: `tendsto_unitDir_norm_lt_norm_add`,
  `tendsto_unitDir_of_tendsto_euclid`, `tendsto_unitDir_of_ray`, `eventually_ne_zero_of_ray`.
- **Concrete benchmark witnesses**: `mem_interior_coneRegion_pi_div_four`,
  `not_mem_coneRegion_zero_one`, `isIntLatticeBasis3_std_witness`,
  `not_isPrimitivePair3_two_witness`, `norm_lt_norm_add_ray_witness`.

## Source correspondence

- `main.tex`, lines 148–194: $\Omega(\theta, \delta)$
  (`coneRegion`) and consecutive displacement vectors in opposite quadrants
  (`InOppositeQuadrants`).
- `main.tex`, lines 498–536: base vectors
  $\vec{w}_0, \vec{w}_{-1}, \vec{w}_{-2}$ (`exists_intLatticeBasis3_base`), primitive sets
  (`IsPrimitivePair3`, `isPrimitivePair3_iff_span_real_inter`, `isPrimitivePair3_iff_unitSquare`),
  and lattice basis updates (`IsIntLatticeBasis3.linearUpdate`).
- `main.tex`, lines 1388–1412 (`\label{Lemma14}`): general-dimension
  norm expansion (`tendsto_unitDir_norm_lt_norm_add`).

-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Direction Cone `coneRegion` -/

section ConeRegion

/-- The double direction cone $\Omega(\theta, \delta) \subseteq \mathbb{R}^2$ consisting of all
vectors $(r \cos \beta, r \sin \beta)$ with $r \in \mathbb{R}$ and
$\theta - \delta \le \beta \le \theta + \delta$. -/
def coneRegion (θ δ : ℝ) : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | ∃ r β : ℝ, θ - δ ≤ β ∧ β ≤ θ + δ ∧ u = ![r * Real.cos β, r * Real.sin β]}

/-- Definitional unfolding of `coneRegion`. -/
theorem coneRegion_def (θ δ : ℝ) :
    coneRegion θ δ =
      {u : Fin 2 → ℝ |
        ∃ r β : ℝ, θ - δ ≤ β ∧ β ≤ θ + δ ∧ u = ![r * Real.cos β, r * Real.sin β]} := rfl

/-- Membership characterization of `coneRegion`. -/
@[simp, grind =]
theorem mem_coneRegion_iff (θ δ : ℝ) (u : Fin 2 → ℝ) :
    u ∈ coneRegion θ δ ↔
      ∃ r β : ℝ, θ - δ ≤ β ∧ β ≤ θ + δ ∧ u = ![r * Real.cos β, r * Real.sin β] := Iff.rfl

/-- The origin belongs to `coneRegion θ δ` whenever `0 ≤ δ`. -/
theorem zero_mem_coneRegion {θ δ : ℝ} (hδ : 0 ≤ δ) : (0 : Fin 2 → ℝ) ∈ coneRegion θ δ := by
  refine ⟨0, θ, by linarith, by linarith, ?_⟩
  ext i; fin_cases i <;> simp

/-- Any scalar multiple of a vector in `coneRegion θ δ` remains in `coneRegion θ δ`. -/
theorem smul_mem_coneRegion {θ δ : ℝ} (c : ℝ) {u : Fin 2 → ℝ} (hu : u ∈ coneRegion θ δ) :
    c • u ∈ coneRegion θ δ := by
  rcases hu with ⟨r, β, hlo, hhi, rfl⟩
  refine ⟨c * r, β, hlo, hhi, ?_⟩
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Negation preserves membership in `coneRegion θ δ`. -/
theorem neg_mem_coneRegion_iff (θ δ : ℝ) (u : Fin 2 → ℝ) :
    -u ∈ coneRegion θ δ ↔ u ∈ coneRegion θ δ :=
  ⟨fun hu ↦ by simpa using smul_mem_coneRegion (-1 : ℝ) hu,
   fun hu ↦ by simpa using smul_mem_coneRegion (-1 : ℝ) hu⟩

/-- Nonzero scalar multiplication preserves membership in `interior (coneRegion θ δ)`. -/
theorem smul_mem_interior_coneRegion {θ δ c : ℝ} (hc : c ≠ 0) {u : Fin 2 → ℝ}
    (hu : u ∈ interior (coneRegion θ δ)) : c • u ∈ interior (coneRegion θ δ) := by
  rw [mem_interior_iff_mem_nhds] at hu ⊢
  have hcont : ContinuousAt (fun x : Fin 2 → ℝ ↦ c⁻¹ • x) (c • u) :=
    Continuous.continuousAt (by fun_prop)
  have hpre : (fun x : Fin 2 → ℝ ↦ c⁻¹ • x) ⁻¹' coneRegion θ δ ∈ 𝓝 (c • u) :=
    hcont.preimage_mem_nhds (by simpa [smul_smul, inv_mul_cancel₀ hc] using hu)
  exact Filter.mem_of_superset hpre fun x hx ↦ by
    simpa [smul_smul, mul_inv_cancel₀ hc] using smul_mem_coneRegion c hx

/-- Negation preserves membership in `interior (coneRegion θ δ)`. -/
theorem neg_mem_interior_coneRegion_iff (θ δ : ℝ) (u : Fin 2 → ℝ) :
    -u ∈ interior (coneRegion θ δ) ↔ u ∈ interior (coneRegion θ δ) :=
  ⟨fun hu ↦ by simpa using smul_mem_interior_coneRegion (c := (-1 : ℝ)) (by norm_num) hu,
   fun hu ↦ by simpa using smul_mem_interior_coneRegion (c := (-1 : ℝ)) (by norm_num) hu⟩

/-- For every `θ, δ : ℝ`, `coneRegion θ δ` is closed in `Fin 2 → ℝ`. -/
theorem isClosed_coneRegion (θ δ : ℝ) : IsClosed (coneRegion θ δ) := by
  let K := Set.Icc (θ - δ) (θ + δ)
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set ((Fin 2 → ℝ) × K) := {p | p.1 0 * Real.sin p.2.1 = p.1 1 * Real.cos p.2.1}
  have hS_closed : IsClosed S := isClosed_eq
    (((continuous_apply 0).comp continuous_fst).mul
      (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_snd)))
    (((continuous_apply 1).comp continuous_fst).mul
      (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_snd)))
  have himg : Prod.fst '' S = coneRegion θ δ := by
    ext u; constructor
    · rintro ⟨⟨v, ⟨β, hlo, hhi⟩⟩, hvS, huv⟩
      change v 0 * Real.sin β = v 1 * Real.cos β at hvS
      dsimp at huv; subst huv
      refine ⟨v 0 * Real.cos β + v 1 * Real.sin β, β, hlo, hhi, ?_⟩
      ext i; fin_cases i
      · calc v 0 = v 0 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = v 0 * Real.cos β * Real.cos β + (v 0 * Real.sin β) * Real.sin β := by ring
          _ = (v 0 * Real.cos β + v 1 * Real.sin β) * Real.cos β := by rw [hvS]; ring
      · calc v 1 = v 1 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (v 1 * Real.cos β) * Real.cos β + v 1 * Real.sin β * Real.sin β := by ring
          _ = (v 0 * Real.cos β + v 1 * Real.sin β) * Real.sin β := by rw [← hvS]; ring
    · rintro ⟨r, β, hlo, hhi, rfl⟩
      refine ⟨(![r * Real.cos β, r * Real.sin β], ⟨β, hlo, hhi⟩), ?_, rfl⟩
      change (r * Real.cos β) * Real.sin β = (r * Real.sin β) * Real.cos β; ring
  rw [← himg]
  exact @isClosedMap_fst_of_compactSpace (Fin 2 → ℝ) K _ _ hK S hS_closed

/-- Every nonzero point on a ray strictly inside the angle interval `(θ - δ, θ + δ)` lies in
`interior (coneRegion θ δ)`. -/
theorem mem_interior_coneRegion_of_Ioo {θ δ r β : ℝ} (hr : r ≠ 0) (hlo : θ - δ < β)
    (hhi : β < θ + δ) :
    ![r * Real.cos β, r * Real.sin β] ∈ interior (coneRegion θ δ) := by
  let u₀ : Fin 2 → ℝ := ![r * Real.cos β, r * Real.sin β]
  let xRot : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 * Real.cos β + u 1 * Real.sin β
  let yRot : (Fin 2 → ℝ) → ℝ := fun u ↦ -u 0 * Real.sin β + u 1 * Real.cos β
  let ε : ℝ := min (β - (θ - δ)) ((θ + δ) - β)
  have hε : 0 < ε := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hx₀ : xRot u₀ = r := by
    calc r * Real.cos β * Real.cos β + r * Real.sin β * Real.sin β
        = r * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
      _ = r := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hy₀ : yRot u₀ = 0 := by dsimp [yRot, u₀]; ring
  have hx_cont : Continuous xRot :=
    ((continuous_apply 0).mul continuous_const).add ((continuous_apply 1).mul continuous_const)
  have hy_cont : Continuous yRot :=
    (((continuous_apply 0).neg).mul continuous_const).add
      ((continuous_apply 1).mul continuous_const)
  have hα_cont : ContinuousAt (fun u ↦ Real.arctan (yRot u / xRot u)) u₀ :=
    Real.continuous_arctan.continuousAt.comp
      (hy_cont.continuousAt.div hx_cont.continuousAt (hx₀ ▸ hr))
  have hα₀ : Real.arctan (yRot u₀ / xRot u₀) = 0 := by rw [hy₀, zero_div, Real.arctan_zero]
  have hx_ev : ∀ᶠ u in 𝓝 u₀, xRot u ≠ 0 := hx_cont.continuousAt.eventually_ne (hx₀ ▸ hr)
  have hα_ev : ∀ᶠ u in 𝓝 u₀, Real.arctan (yRot u / xRot u) ∈ Ioo (-ε) ε :=
    hα_cont.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (hx_ev.and hα_ev) ?_
  rintro u ⟨hx_ne, hφ_lo, hφ_hi⟩
  set φ : ℝ := Real.arctan (yRot u / xRot u)
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  let r' : ℝ := xRot u / Real.cos φ
  have hr'cos : r' * Real.cos φ = xRot u := div_mul_cancel₀ (xRot u) hcosφ.ne'
  have hr'sin : r' * Real.sin φ = yRot u := by
    calc r' * Real.sin φ = xRot u * (Real.sin φ / Real.cos φ) := by dsimp [r']; ring
      _ = xRot u * (yRot u / xRot u) := by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      _ = yRot u := mul_div_cancel₀ (yRot u) hx_ne
  refine ⟨r', β + φ, by linarith [min_le_left (β - (θ - δ)) ((θ + δ) - β)],
    by linarith [min_le_right (β - (θ - δ)) ((θ + δ) - β)], ?_⟩
  ext i; fin_cases i
  · dsimp; rw [Real.cos_add]
    calc u 0 = u 0 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = xRot u * Real.cos β - yRot u * Real.sin β := by dsimp [xRot, yRot]; ring
      _ = r' * (Real.cos β * Real.cos φ - Real.sin β * Real.sin φ) := by
        rw [← hr'cos, ← hr'sin]; ring
  · dsimp; rw [Real.sin_add]
    calc u 1 = u 1 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = xRot u * Real.sin β + yRot u * Real.cos β := by dsimp [xRot, yRot]; ring
      _ = r' * (Real.sin β * Real.cos φ + Real.cos β * Real.sin φ) := by
        rw [← hr'cos, ← hr'sin]; ring

private lemma exists_angle_cos_sin_ne_zero (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, θ - δ < β ∧ β < θ + δ ∧ Real.cos β ≠ 0 ∧ Real.sin β ≠ 0 := by
  let ε : ℝ := min (δ / 2) (Real.pi / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_le_pi4 : ε ≤ Real.pi / 4 := min_le_right _ _
  by_cases h0 : Real.sin (2 * θ) = 0
  · refine ⟨θ + ε, by linarith, by linarith, ?_⟩
    have hne : Real.sin (2 * (θ + ε)) ≠ 0 := by
      intro h1; rw [Real.sin_eq_zero_iff] at h0 h1
      rcases h0 with ⟨k₀, hk₀⟩; rcases h1 with ⟨k₁, hk₁⟩
      have hdiff : ((k₁ - k₀ : ℤ) : ℝ) * Real.pi = 2 * ε := by push_cast; linarith
      have hpos : (0 : ℝ) < (k₁ - k₀ : ℤ) := (mul_pos_iff_of_pos_right Real.pi_pos).mp (by linarith)
      have hlt1 : ((k₁ - k₀ : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_right
        (by rw [hdiff]; linarith [Real.pi_pos] : ((k₁ - k₀ : ℤ) : ℝ) * Real.pi < 1 * Real.pi)
        Real.pi_pos.le
      have hk_int : (0 : ℤ) < k₁ - k₀ ∧ k₁ - k₀ < 1 :=
        ⟨Int.cast_pos.mp hpos, Int.cast_lt.mp (by simpa using hlt1)⟩
      omega
    have hmul : 2 * Real.sin (θ + ε) * Real.cos (θ + ε) ≠ 0 := by rwa [← Real.sin_two_mul]
    exact ⟨fun hc ↦ hmul (by simp [hc]), fun hs ↦ hmul (by simp [hs])⟩
  · refine ⟨θ, by linarith, by linarith, ?_⟩
    have hmul : 2 * Real.sin θ * Real.cos θ ≠ 0 := by rwa [← Real.sin_two_mul]
    exact ⟨fun hc ↦ hmul (by simp [hc]), fun hs ↦ hmul (by simp [hs])⟩

/-- Every open cone `interior (coneRegion θ δ)` (`0 < δ`) contains a coprime integer vector with
both coordinates nonzero. -/
theorem exists_coprime_mem_interior_coneRegion (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Fin 2 → ℤ,
      Int.gcd (p 0) (p 1) = 1 ∧ p 0 ≠ 0 ∧ p 1 ≠ 0 ∧
        (fun i ↦ (p i : ℝ)) ∈ interior (coneRegion θ δ) := by
  obtain ⟨β, hlo, hhi, hcos_ne, hsin_ne⟩ := exists_angle_cos_sin_ne_zero θ hδ
  let u₀ : Fin 2 → ℝ := ![Real.cos β, Real.sin β]
  have hu₀_mem : u₀ ∈ interior (coneRegion θ δ) := by
    simpa [u₀] using mem_interior_coneRegion_of_Ioo (θ := θ) (δ := δ) one_ne_zero hlo hhi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u₀ hu₀_mem
  let η : ℝ := min ε (min (|u₀ 0|) (|u₀ 1|))
  have hη : 0 < η := lt_min hε (lt_min (abs_pos.mpr (by simpa [u₀] using hcos_ne))
    (abs_pos.mpr (by simpa [u₀] using hsin_ne)))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN_pos : (0 : ℝ) < N := (one_div_pos.mpr hη).trans hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hinv_lt : (1 : ℝ) / N < η := by rw [div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hη] at hN; linarith
  let q : Fin 2 → ℤ := fun i ↦ ⌊(N : ℝ) * u₀ i⌋
  have hq_dist (i : Fin 2) : |(q i : ℝ) / N - u₀ i| < η := by
    have hfl_le := Int.floor_le ((N : ℝ) * u₀ i)
    have hlt_fl := Int.lt_floor_add_one ((N : ℝ) * u₀ i)
    have hsub_nn : 0 ≤ u₀ i - (q i : ℝ) / N := by rw [sub_nonneg, div_le_iff₀ hN_pos]; linarith
    have hsub_lt : u₀ i - (q i : ℝ) / N < 1 / N := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]; linarith
    rw [abs_sub_comm, abs_of_nonneg hsub_nn]; exact hsub_lt.trans hinv_lt
  let v : Fin 2 → ℝ := (N : ℝ)⁻¹ • fun i ↦ (q i : ℝ)
  have hv_dist : dist v u₀ < η := by
    rw [dist_pi_lt_iff hη]; intro i
    rw [Real.dist_eq, show v i = (q i : ℝ) / N from by simp [v, div_eq_mul_inv, mul_comm]]
    exact hq_dist i
  have hq_int : (fun i ↦ (q i : ℝ)) ∈ interior (coneRegion θ δ) := by
    rw [show (fun i ↦ (q i : ℝ)) = (N : ℝ) • v from by ext i; simp [v, hN_ne]]
    exact smul_mem_interior_coneRegion hN_ne
      (hball (mem_ball.mpr (hv_dist.trans_le (min_le_left _ _))))
  have hq_ne : ∀ i : Fin 2, q i ≠ 0 := by
    rw [Fin.forall_fin_two]; constructor <;> intro h0
    · have hd := ((hq_dist 0).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
      simp [h0] at hd
    · have hd := ((hq_dist 1).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
      simp [h0] at hd
  let g : ℕ := Int.gcd (q 0) (q 1)
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left _ (hq_ne 0)
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  let p : Fin 2 → ℤ := fun i ↦ q i / (g : ℤ)
  have hgp (i : Fin 2) : (g : ℤ) * p i = q i := Int.mul_ediv_cancel' (by
    fin_cases i; exacts [Int.gcd_dvd_left (q 0) (q 1), Int.gcd_dvd_right (q 0) (q 1)])
  refine ⟨p, ?_, fun hp0 ↦ hq_ne 0 (by simpa [hp0] using (hgp 0).symm),
    fun hp1 ↦ hq_ne 1 (by simpa [hp1] using (hgp 1).symm), ?_⟩
  · by_contra hne; let k : ℕ := Int.gcd (p 0) (p 1)
    have hkdvd : k * g ∣ g := Nat.dvd_gcd
      (by have : g * (p 0).natAbs = (q 0).natAbs := by
            have := congrArg Int.natAbs (hgp 0); simpa [Int.natAbs_mul] using this
          rw [← this, mul_comm]
          exact Nat.mul_dvd_mul_left g (Int.natCast_dvd.mp (Int.gcd_dvd_left _ _)))
      (by have : g * (p 1).natAbs = (q 1).natAbs := by
            have := congrArg Int.natAbs (hgp 1); simpa [Int.natAbs_mul] using this
          rw [← this, mul_comm]
          exact Nat.mul_dvd_mul_left g (Int.natCast_dvd.mp (Int.gcd_dvd_right _ _)))
    have hk1 : k ≤ 1 := by have := Nat.le_of_dvd hg_pos hkdvd; nlinarith
    have hk_pos : 0 < k := Int.gcd_pos_of_ne_zero_left _ fun hp0 ↦
      hq_ne 0 (by simpa [hp0] using (hgp 0).symm)
    exact hne (by omega : k = 1)
  · have heq : (fun i ↦ (p i : ℝ)) = (g : ℝ)⁻¹ • fun i ↦ (q i : ℝ) := by
      ext i; have hR : (g : ℝ) * (p i : ℝ) = (q i : ℝ) := by exact_mod_cast hgp i
      simp only [Pi.smul_apply, smul_eq_mul]; rw [← hR, inv_mul_cancel_left₀ hg_ne]
    rw [heq]; exact smul_mem_interior_coneRegion (inv_ne_zero hg_ne) hq_int

end ConeRegion

/-! ### Section 2: Unit Directions and Opposite Quadrants -/

section UnitDirAndOppositeQuadrants

/-- The normalized unit direction of `x` with respect to a seminorm `N` on `Fin d → ℝ`,
defined as `(N x)⁻¹ • x` (defaulting to `0` when `N x = 0`). -/
noncomputable def unitDir {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) : Fin d → ℝ :=
  (N x)⁻¹ • x

/-- Definitional unfolding of `unitDir`. -/
theorem unitDir_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    unitDir N x = (N x)⁻¹ • x := rfl

/-- Coordinate evaluation of `unitDir`. -/
@[simp, grind =]
theorem unitDir_apply {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) (i : Fin d) :
    unitDir N x i = (N x)⁻¹ * x i := rfl

/-- The unit direction of `0` is `0`. -/
@[simp]
theorem unitDir_zero {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : unitDir N 0 = 0 := by
  simp [unitDir_def]

/-- Negating a vector negates its `unitDir`. -/
@[simp, grind =]
theorem unitDir_neg {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    unitDir N (-x) = -unitDir N x := by
  simp [unitDir_def, map_neg_eq_map]

/-- Whenever `0 < N x`, the unit direction has `N`-seminorm `1`. -/
theorem norm_unitDir_of_pos {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : 0 < N x) : N (unitDir N x) = 1 := by
  rw [unitDir_def, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']

/-- Positive scaling preserves `unitDir`. -/
theorem unitDir_smul_of_pos {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) {c : ℝ} (hc : 0 < c)
    (x : Fin d → ℝ) : unitDir N (c • x) = unitDir N x := by
  rw [unitDir_def, unitDir_def, map_smul_eq_mul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- Whenever `0 < N x`, scaling `unitDir N x` by `N x` recovers `x`. -/
theorem norm_smul_unitDir_of_pos {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : 0 < N x) : N x • unitDir N x = x := by
  rw [unitDir_def, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

/-- Two planar vectors `u, w : Fin 2 → ℝ` lie in **opposite quadrants** if both coordinates
have strictly opposite signs: `u 0 * w 0 < 0 ∧ u 1 * w 1 < 0`. -/
def InOppositeQuadrants (u w : Fin 2 → ℝ) : Prop :=
  u 0 * w 0 < 0 ∧ u 1 * w 1 < 0

/-- Definitional unfolding of `InOppositeQuadrants`. -/
theorem inOppositeQuadrants_def (u w : Fin 2 → ℝ) :
    InOppositeQuadrants u w = (u 0 * w 0 < 0 ∧ u 1 * w 1 < 0) := rfl

/-- Characterization of `InOppositeQuadrants`. -/
@[simp, grind =]
theorem inOppositeQuadrants_iff (u w : Fin 2 → ℝ) :
    InOppositeQuadrants u w ↔ u 0 * w 0 < 0 ∧ u 1 * w 1 < 0 := Iff.rfl

/-- `InOppositeQuadrants` is symmetric. -/
theorem InOppositeQuadrants.symm {u w : Fin 2 → ℝ} (h : InOppositeQuadrants u w) :
    InOppositeQuadrants w u :=
  ⟨by linarith [mul_comm (u 0) (w 0) ▸ h.1], by linarith [mul_comm (u 1) (w 1) ▸ h.2]⟩

/-- The left vector of an opposite-quadrant pair is nonzero. -/
theorem InOppositeQuadrants.ne_zero_left {u w : Fin 2 → ℝ} (h : InOppositeQuadrants u w) :
    u ≠ 0 := fun hu ↦ by have := h.1; simp [hu] at this

/-- The right vector of an opposite-quadrant pair is nonzero. -/
theorem InOppositeQuadrants.ne_zero_right {u w : Fin 2 → ℝ} (h : InOppositeQuadrants u w) :
    w ≠ 0 := h.symm.ne_zero_left

/-- A vector `u` and its negation `-u` lie in opposite quadrants iff both coordinates of `u`
are nonzero. -/
theorem inOppositeQuadrants_self_neg_iff (u : Fin 2 → ℝ) :
    InOppositeQuadrants u (-u) ↔ u 0 ≠ 0 ∧ u 1 ≠ 0 := by
  simp only [inOppositeQuadrants_iff, Pi.neg_apply, mul_neg, neg_lt_zero, ← sq]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨fun hz ↦ by simp [hz] at h0, fun hz ↦ by simp [hz] at h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨sq_pos_of_ne_zero h0, sq_pos_of_ne_zero h1⟩⟩

/-- Scaling the left vector by a positive scalar preserves `InOppositeQuadrants`. -/
theorem InOppositeQuadrants.smul_of_pos_left {c : ℝ} (hc : 0 < c) {u w : Fin 2 → ℝ}
    (h : InOppositeQuadrants u w) : InOppositeQuadrants (c • u) w :=
  ⟨by simpa [mul_assoc] using mul_neg_of_pos_of_neg hc h.1,
   by simpa [mul_assoc] using mul_neg_of_pos_of_neg hc h.2⟩

/-- Scaling the right vector by a positive scalar preserves `InOppositeQuadrants`. -/
theorem InOppositeQuadrants.smul_of_pos_right {c : ℝ} (hc : 0 < c) {u w : Fin 2 → ℝ}
    (h : InOppositeQuadrants u w) : InOppositeQuadrants u (c • w) :=
  (h.symm.smul_of_pos_left hc).symm

/-- If `x k → u` with `u 0 ≠ 0, u 1 ≠ 0` and `unitDir N (y k) → unitDir N (-u)` for a definite
seminorm `N` (`y k ≠ 0` eventually), then `x k` and `y k` eventually lie in opposite quadrants. -/
theorem eventually_inOppositeQuadrants_of_tendsto_unitDir {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : N.IsDefinite) {x y : ℕ → Fin 2 → ℝ} {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) (hx : Tendsto x atTop (𝓝 u))
    (hy_ne : ∀ᶠ k in atTop, y k ≠ 0)
    (hy_dir : Tendsto (fun k ↦ unitDir N (y k)) atTop (𝓝 (unitDir N (-u)))) :
    ∀ᶠ k in atTop, InOppositeQuadrants (x k) (y k) := by
  have hNu_pos : 0 < N (-u) := hN.pos_of_ne_zero (neg_ne_zero.mpr fun h ↦ hu0 (by simp [h]))
  have hcoord (i : Fin 2) (hui : u i ≠ 0) : ∀ᶠ k in atTop, x k i * unitDir N (y k) i < 0 := by
    have hx_i := (continuous_apply i).continuousAt.tendsto.comp hx
    have hy_i := (continuous_apply i).continuousAt.tendsto.comp hy_dir
    have hlim_neg : u i * unitDir N (-u) i < 0 := by
      simp only [unitDir_apply, Pi.neg_apply, mul_neg]
      rw [← mul_assoc, mul_comm (u i), mul_assoc, ← sq]
      exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr hNu_pos) (sq_pos_of_ne_zero hui))
    exact (hx_i.mul hy_i).eventually (gt_mem_nhds hlim_neg)
  filter_upwards [hcoord 0 hu0, hcoord 1 hu1, hy_ne] with k hk0 hk1 hyk
  have hNyk : 0 < N (y k) := hN.pos_of_ne_zero hyk
  simpa [norm_smul_unitDir_of_pos hNyk] using
    (show InOppositeQuadrants (x k) (unitDir N (y k)) from ⟨hk0, hk1⟩).smul_of_pos_right hNyk

/-- If `u₀ ∈ interior (coneRegion θ δ)`, `u₀ ≠ 0`, `y k ≠ 0` eventually, and
`unitDir N (y k) → unitDir N u₀` for a definite seminorm `N`, then `y k ∈ interior (coneRegion θ δ)`
eventually. -/
theorem eventually_mem_interior_coneRegion_of_tendsto_unitDir {θ δ : ℝ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) {y : ℕ → Fin 2 → ℝ} {u₀ : Fin 2 → ℝ}
    (hu₀_mem : u₀ ∈ interior (coneRegion θ δ)) (hu₀_ne : u₀ ≠ 0)
    (hy_ne : ∀ᶠ k in atTop, y k ≠ 0)
    (hy_dir : Tendsto (fun k ↦ unitDir N (y k)) atTop (𝓝 (unitDir N u₀))) :
    ∀ᶠ k in atTop, y k ∈ interior (coneRegion θ δ) := by
  have hdir_mem : unitDir N u₀ ∈ interior (coneRegion θ δ) :=
    smul_mem_interior_coneRegion (inv_ne_zero (hN.ne_zero_of_ne_zero hu₀_ne)) hu₀_mem
  filter_upwards [hy_dir.eventually (isOpen_interior.mem_nhds hdir_mem), hy_ne] with k hk_dir hyk
  have hNyk : 0 < N (y k) := hN.pos_of_ne_zero hyk
  simpa [norm_smul_unitDir_of_pos hNyk] using smul_mem_interior_coneRegion hNyk.ne' hk_dir

/-- Negative-direction variant of `eventually_mem_interior_coneRegion_of_tendsto_unitDir`. -/
theorem eventually_mem_interior_coneRegion_of_tendsto_unitDir_neg {θ δ : ℝ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite) {y : ℕ → Fin 2 → ℝ} {u₀ : Fin 2 → ℝ}
    (hu₀_mem : u₀ ∈ interior (coneRegion θ δ)) (hu₀_ne : u₀ ≠ 0)
    (hy_ne : ∀ᶠ k in atTop, y k ≠ 0)
    (hy_dir : Tendsto (fun k ↦ unitDir N (y k)) atTop (𝓝 (unitDir N (-u₀)))) :
    ∀ᶠ k in atTop, y k ∈ interior (coneRegion θ δ) :=
  eventually_mem_interior_coneRegion_of_tendsto_unitDir hN
    ((neg_mem_interior_coneRegion_iff θ δ u₀).mpr hu₀_mem) (neg_ne_zero.mpr hu₀_ne) hy_ne hy_dir

end UnitDirAndOppositeQuadrants

/-! ### Section 3: Three-Dimensional `ℤ³` Bases and Primitive Pairs -/

section IntLatticeBasis3

/-- Three integer vectors `w₀, w₁, w₂ : Fin 3 → ℤ` form a **basis of the lattice $\mathbb{Z}^3$**
if the $3 \times 3$ matrix with rows `w₀, w₁, w₂` has determinant $\pm 1$. -/
def IsIntLatticeBasis3 (w₀ w₁ w₂ : Fin 3 → ℤ) : Prop :=
  |(Matrix.of ![w₀, w₁, w₂]).det| = 1

/-- Definitional unfolding of `IsIntLatticeBasis3`. -/
theorem isIntLatticeBasis3_def (w₀ w₁ w₂ : Fin 3 → ℤ) :
    IsIntLatticeBasis3 w₀ w₁ w₂ = (|(Matrix.of ![w₀, w₁, w₂]).det| = 1) := rfl

/-- Characterization of `IsIntLatticeBasis3`. -/
@[simp, grind =]
theorem isIntLatticeBasis3_iff (w₀ w₁ w₂ : Fin 3 → ℤ) :
    IsIntLatticeBasis3 w₀ w₁ w₂ ↔ |(Matrix.of ![w₀, w₁, w₂]).det| = 1 := Iff.rfl

private lemma det_matrix_of_fin3 {R : Type*} [CommRing R] (w₀ w₁ w₂ : Fin 3 → R) :
    (Matrix.of ![w₀, w₁, w₂]).det =
      w₀ 0 * w₁ 1 * w₂ 2 - w₀ 0 * w₁ 2 * w₂ 1 - w₀ 1 * w₁ 0 * w₂ 2 +
        w₀ 1 * w₁ 2 * w₂ 0 + w₀ 2 * w₁ 0 * w₂ 1 - w₀ 2 * w₁ 1 * w₂ 0 := by
  rw [Matrix.det_fin_three]; simp [Matrix.of_apply]

/-- Swapping the first two vectors of a $\mathbb{Z}^3$-basis preserves `IsIntLatticeBasis3`. -/
theorem IsIntLatticeBasis3.swap_01 {w₀ w₁ w₂ : Fin 3 → ℤ} (h : IsIntLatticeBasis3 w₀ w₁ w₂) :
    IsIntLatticeBasis3 w₁ w₀ w₂ := by
  rw [isIntLatticeBasis3_iff] at h ⊢
  have hdet : (Matrix.of ![w₁, w₀, w₂]).det = -(Matrix.of ![w₀, w₁, w₂]).det := by
    simp only [det_matrix_of_fin3]; ring
  rwa [hdet, abs_neg]

/-- Swapping the last two vectors of a $\mathbb{Z}^3$-basis preserves `IsIntLatticeBasis3`. -/
theorem IsIntLatticeBasis3.swap_12 {w₀ w₁ w₂ : Fin 3 → ℤ} (h : IsIntLatticeBasis3 w₀ w₁ w₂) :
    IsIntLatticeBasis3 w₀ w₂ w₁ := by
  rw [isIntLatticeBasis3_iff] at h ⊢
  have hdet : (Matrix.of ![w₀, w₂, w₁]).det = -(Matrix.of ![w₀, w₁, w₂]).det := by
    simp only [det_matrix_of_fin3]; ring
  rwa [hdet, abs_neg]

/-- Any permutation of the three vectors of a $\mathbb{Z}^3$-basis remains a
$\mathbb{Z}^3$-basis. -/
theorem IsIntLatticeBasis3.perm {w₀ w₁ w₂ : Fin 3 → ℤ} (h : IsIntLatticeBasis3 w₀ w₁ w₂)
    (σ : Equiv.Perm (Fin 3)) :
    IsIntLatticeBasis3 (![w₀, w₁, w₂] (σ 0)) (![w₀, w₁, w₂] (σ 1)) (![w₀, w₁, w₂] (σ 2)) := by
  rw [isIntLatticeBasis3_iff] at h ⊢
  have hmat :
      Matrix.of ![![w₀, w₁, w₂] (σ 0), ![w₀, w₁, w₂] (σ 1), ![w₀, w₁, w₂] (σ 2)] =
        (Matrix.of ![w₀, w₁, w₂]).submatrix σ id := by
    ext i j; fin_cases i <;> rfl
  rw [hmat, Matrix.det_permute, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using h

/-- Linear basis update with `+ w₀`: if `(w₀, w₁, w₂)` is a $\mathbb{Z}^3$-basis, then so is
`(s • w₂ + i • w₁ + w₀, w₂, w₁)`. -/
theorem IsIntLatticeBasis3.linearUpdate {w₀ w₁ w₂ : Fin 3 → ℤ} (s i : ℤ)
    (h : IsIntLatticeBasis3 w₀ w₁ w₂) :
    IsIntLatticeBasis3 (s • w₂ + i • w₁ + w₀) w₂ w₁ := by
  rw [isIntLatticeBasis3_iff] at h ⊢
  have hdet :
      (Matrix.of ![s • w₂ + i • w₁ + w₀, w₂, w₁]).det = -(Matrix.of ![w₀, w₁, w₂]).det := by
    simp only [det_matrix_of_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hdet, abs_neg]

/-- Linear basis update with `- w₀`: if `(w₀, w₁, w₂)` is a $\mathbb{Z}^3$-basis, then so is
`(s • w₂ + i • w₁ - w₀, w₂, w₁)`. -/
theorem IsIntLatticeBasis3.linearUpdate_sub {w₀ w₁ w₂ : Fin 3 → ℤ} (s i : ℤ)
    (h : IsIntLatticeBasis3 w₀ w₁ w₂) :
    IsIntLatticeBasis3 (s • w₂ + i • w₁ - w₀) w₂ w₁ := by
  rw [isIntLatticeBasis3_iff] at h ⊢
  have hdet :
      (Matrix.of ![s • w₂ + i • w₁ - w₀, w₂, w₁]).det = (Matrix.of ![w₀, w₁, w₂]).det := by
    simp only [det_matrix_of_fin3, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hdet]

private lemma isUnit_of_abs_eq_one {d : ℤ} (hd : |d| = 1) : IsUnit d :=
  Int.isUnit_iff.mpr (abs_eq (by norm_num) |>.mp hd)

private lemma mulVec_transpose_eq {R : Type*} [CommRing R] (v : Fin 3 → Fin 3 → R)
    (c : Fin 3 → R) :
    (Matrix.of v)ᵀ.mulVec c = c 0 • v 0 + c 1 • v 1 + c 2 • v 2 := by
  ext j
  simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
    Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every vector `z : Fin 3 → ℤ` has unique integer coordinates in a $\mathbb{Z}^3$-basis
`(w₀, w₁, w₂)`. -/
theorem IsIntLatticeBasis3.exists_unique_coords {w₀ w₁ w₂ : Fin 3 → ℤ}
    (h : IsIntLatticeBasis3 w₀ w₁ w₂) (z : Fin 3 → ℤ) :
    ∃! c : Fin 3 → ℤ, c 0 • w₀ + c 1 • w₁ + c 2 • w₂ = z := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![w₀, w₁, w₂]
  have hdet : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_of_abs_eq_one h
  have hmv (c : Fin 3 → ℤ) : Mᵀ.mulVec c = c 0 • w₀ + c 1 • w₁ + c 2 • w₂ := by
    simpa [M] using mulVec_transpose_eq ![w₀, w₁, w₂] c
  refine ⟨Mᵀ⁻¹.mulVec z, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    rw [← hmv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hdet, Matrix.one_mulVec]
  · dsimp only at hc; rw [← hmv] at hc
    calc c = (1 : Matrix (Fin 3) (Fin 3) ℤ).mulVec c := (Matrix.one_mulVec c).symm
      _ = (Mᵀ⁻¹ * Mᵀ).mulVec c := by rw [Matrix.nonsing_inv_mul Mᵀ hdet]
      _ = Mᵀ⁻¹.mulVec (Mᵀ.mulVec c) := (Matrix.mulVec_mulVec c Mᵀ⁻¹ Mᵀ).symm
      _ = Mᵀ⁻¹.mulVec z := by rw [hc]

/-- The real casts of a $\mathbb{Z}^3$-basis `(w₀, w₁, w₂)` are linearly independent over `ℝ`. -/
theorem IsIntLatticeBasis3.linearIndependent_real {w₀ w₁ w₂ : Fin 3 → ℤ}
    (h : IsIntLatticeBasis3 w₀ w₁ w₂) :
    LinearIndependent ℝ (fun i : Fin 3 ↦ fun j : Fin 3 ↦ (![w₀, w₁, w₂] i j : ℝ)) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (![w₀, w₁, w₂] i j : ℝ)
  have hdet_eq : M.det = ((Matrix.of ![w₀, w₁, w₂]).det : ℝ) := by
    simp only [M, Matrix.det_fin_three, Matrix.of_apply]; push_cast; ring
  have hdet_ne : Mᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, hdet_eq]
    exact_mod_cast (abs_pos.mp (by rw [h]; norm_num : 0 < |(Matrix.of ![w₀, w₁, w₂]).det|))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hmul : Mᵀ.mulVec c = 0 := by
    rw [mulVec_transpose_eq]; simpa [Fin.sum_univ_three, add_assoc] using hc
  have hc0 : c = 0 := by
    calc c = (Mᵀ⁻¹ * Mᵀ).mulVec c := by
          rw [Matrix.nonsing_inv_mul Mᵀ (Ne.isUnit hdet_ne), Matrix.one_mulVec]
      _ = Mᵀ⁻¹.mulVec (Mᵀ.mulVec c) := (Matrix.mulVec_mulVec c Mᵀ⁻¹ Mᵀ).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro i; exact congr_fun hc0 i

/-- `(w₀, w₁, w₂)` satisfies `IsIntLatticeBasis3` iff it is linearly independent over `ℤ` and
spans `Fin 3 → ℤ`. -/
theorem isIntLatticeBasis3_iff_linearIndependent_span_eq_top (w₀ w₁ w₂ : Fin 3 → ℤ) :
    IsIntLatticeBasis3 w₀ w₁ w₂ ↔
      LinearIndependent ℤ ![w₀, w₁, w₂] ∧ Submodule.span ℤ (Set.range ![w₀, w₁, w₂]) = ⊤ := by
  constructor
  · intro h; refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]; intro c hc
      have hsum : c 0 • w₀ + c 1 • w₁ + c 2 • w₂ = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have hc0 := (h.exists_unique_coords 0).unique (y₁ := c) (y₂ := 0) hsum (by simp)
      intro i; exact congr_fun hc0 i
    · rw [eq_top_iff]; intro z _
      obtain ⟨c, hc, _⟩ := h.exists_unique_coords z; rw [← hc]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  · rintro ⟨_, hspan⟩
    have hcoeff (j : Fin 3) :
        ∃ c : Fin 3 → ℤ, ∑ i : Fin 3, c i • ![w₀, w₁, w₂] i = Pi.single j (1 : ℤ) := by
      have hmem : Pi.single j (1 : ℤ) ∈ Submodule.span ℤ (Set.range ![w₀, w₁, w₂]) := by
        rw [hspan]; trivial
      rwa [Submodule.mem_span_range_iff_exists_fun] at hmem
    choose B hB using hcoeff
    let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![w₀, w₁, w₂]
    let BM : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of B
    have hprod : BM * M = 1 := by
      ext j k
      simpa [BM, M, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, Finset.sum_apply,
        smul_eq_mul, eq_comm] using congr_fun (hB j) k
    have hdet : BM.det * M.det = 1 := by rw [← Matrix.det_mul, hprod, Matrix.det_one]
    have hunit : IsUnit M.det := isUnit_iff_exists_inv.mpr ⟨BM.det, mul_comm BM.det M.det ▸ hdet⟩
    rcases Int.isUnit_iff.mp hunit with hd | hd <;> simp [isIntLatticeBasis3_iff, M, hd]

/-- A pair `(u₁, u₂)` of integer vectors in `ℤ³` is **primitive** if it can be completed to a
$\mathbb{Z}^3$-basis `(u₁, u₂, u₃)`. -/
def IsPrimitivePair3 (u₁ u₂ : Fin 3 → ℤ) : Prop :=
  ∃ u₃ : Fin 3 → ℤ, IsIntLatticeBasis3 u₁ u₂ u₃

/-- Definitional unfolding of `IsPrimitivePair3`. -/
theorem isPrimitivePair3_def (u₁ u₂ : Fin 3 → ℤ) :
    IsPrimitivePair3 u₁ u₂ = (∃ u₃ : Fin 3 → ℤ, IsIntLatticeBasis3 u₁ u₂ u₃) := rfl

/-- Characterization of `IsPrimitivePair3`. -/
@[simp, grind =]
theorem isPrimitivePair3_iff (u₁ u₂ : Fin 3 → ℤ) :
    IsPrimitivePair3 u₁ u₂ ↔ ∃ u₃ : Fin 3 → ℤ, IsIntLatticeBasis3 u₁ u₂ u₃ := Iff.rfl

/-- Any first two vectors of a $\mathbb{Z}^3$-basis form a primitive pair. -/
theorem IsIntLatticeBasis3.isPrimitivePair3 {u₁ u₂ u₃ : Fin 3 → ℤ}
    (h : IsIntLatticeBasis3 u₁ u₂ u₃) : IsPrimitivePair3 u₁ u₂ := ⟨u₃, h⟩

/-- `IsPrimitivePair3` is symmetric. -/
theorem IsPrimitivePair3.symm {u₁ u₂ : Fin 3 → ℤ} (h : IsPrimitivePair3 u₁ u₂) :
    IsPrimitivePair3 u₂ u₁ :=
  let ⟨u₃, hu₃⟩ := h; ⟨u₃, hu₃.swap_01⟩

/-- Every primitive pair in `ℤ³` is linearly independent over `ℤ`. -/
theorem IsPrimitivePair3.linearIndependent {u₁ u₂ : Fin 3 → ℤ} (h : IsPrimitivePair3 u₁ u₂) :
    LinearIndependent ℤ ![u₁, u₂] := by
  rcases h with ⟨u₃, hu₃⟩
  have hli := ((isIntLatticeBasis3_iff_linearIndependent_span_eq_top u₁ u₂ u₃).mp hu₃).1
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro c hc i
  let c' : Fin 3 → ℤ := ![c 0, c 1, 0]
  have hc' : ∑ k : Fin 3, c' k • ![u₁, u₂, u₃] k = 0 := by
    simpa [c', Fin.sum_univ_three, Fin.sum_univ_two] using hc
  fin_cases i; exacts [hli c' hc' 0, hli c' hc' 1]

private lemma mem_span_real_pair_iff {u₁ u₂ : Fin 3 → ℤ} {v : Fin 3 → ℝ} :
    v ∈ Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![u₁, u₂] i j : ℝ))) ↔
      ∃ α β : ℝ, α • (fun j ↦ (u₁ j : ℝ)) + β • (fun j ↦ (u₂ j : ℝ)) = v := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩,
    fun ⟨α, β, h⟩ ↦ ⟨![α, β], by simpa [Fin.sum_univ_two] using h⟩⟩

private lemma mem_span_int_pair_iff {u₁ u₂ z : Fin 3 → ℤ} :
    z ∈ Submodule.span ℤ (Set.range ![u₁, u₂]) ↔ ∃ a b : ℤ, a • u₁ + b • u₂ = z := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, by simpa [Fin.sum_univ_two] using hc⟩,
    fun ⟨a, b, h⟩ ↦ ⟨![a, b], by simpa [Fin.sum_univ_two] using h⟩⟩

/-- Every integer vector in the real span of a primitive pair lies in its integer span. -/
theorem IsPrimitivePair3.mem_span_int_of_mem_span_real {u₁ u₂ : Fin 3 → ℤ}
    (h : IsPrimitivePair3 u₁ u₂) {z : Fin 3 → ℤ}
    (hz : (fun j ↦ (z j : ℝ)) ∈
      Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![u₁, u₂] i j : ℝ)))) :
    z ∈ Submodule.span ℤ (Set.range ![u₁, u₂]) := by
  rcases h with ⟨u₃, hu₃⟩; obtain ⟨c, hc, _⟩ := hu₃.exists_unique_coords z
  obtain ⟨α, β, hαβ⟩ := mem_span_real_pair_iff.mp hz
  have hli := hu₃.linearIndependent_real; rw [Fintype.linearIndependent_iff] at hli
  have hd : ∑ i : Fin 3, (![α - c 0, β - c 1, -(c 2 : ℝ)] i) •
      (fun j ↦ (![u₁, u₂, u₃] i j : ℝ)) = 0 := by
    ext j
    have hαj : α * (u₁ j : ℝ) + β * (u₂ j : ℝ) = (z j : ℝ) := congr_fun hαβ j
    have hcjR : (c 0 : ℝ) * (u₁ j : ℝ) + (c 1 : ℝ) * (u₂ j : ℝ) + (c 2 : ℝ) * (u₃ j : ℝ) =
        (z j : ℝ) := by exact_mod_cast congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Pi.zero_apply]
    change (α - (c 0 : ℝ)) * (u₁ j : ℝ) + (β - (c 1 : ℝ)) * (u₂ j : ℝ) +
      -(c 2 : ℝ) * (u₃ j : ℝ) = 0
    linarith
  have hc2 : c 2 = 0 := by
    exact_mod_cast neg_eq_zero.mp (by simpa using hli _ hd 2)
  rw [← hc, hc2, zero_smul, add_zero]
  exact mem_span_int_pair_iff.mpr ⟨c 0, c 1, rfl⟩

private def crossInt3 (u₁ u₂ : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1, u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0]

private lemma det_eq_dot_crossInt3 (u₁ u₂ u₃ : Fin 3 → ℤ) :
    (Matrix.of ![u₁, u₂, u₃]).det =
      u₃ 0 * crossInt3 u₁ u₂ 0 + u₃ 1 * crossInt3 u₁ u₂ 1 + u₃ 2 * crossInt3 u₁ u₂ 2 := by
  rw [det_matrix_of_fin3]; simp only [crossInt3]; dsimp; ring

private lemma crossInt3_ne_zero {u₁ u₂ : Fin 3 → ℤ} (hli : LinearIndependent ℤ ![u₁, u₂]) :
    crossInt3 u₁ u₂ ≠ 0 := by
  intro hc; rw [Fintype.linearIndependent_iff] at hli
  by_cases hu₁ : u₁ = 0
  · have := hli ![1, 0] (by simp [hu₁, Fin.sum_univ_two]) 0; simp at this
  · obtain ⟨k, hk⟩ : ∃ k : Fin 3, u₁ k ≠ 0 := by
      by_contra hall; push Not at hall; exact hu₁ (funext hall)
    have hc0 : u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 = 0 := congr_fun hc 0
    have hc1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := congr_fun hc 1
    have hc2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := congr_fun hc 2
    have hcomb : (-u₂ k) • u₁ + u₁ k • u₂ = 0 := by
      ext j; fin_cases k <;> fin_cases j <;> dsimp <;> linarith
    have := hli ![-u₂ k, u₁ k] (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    exact hk (by fin_cases k <;> exact this)

private lemma dvd_smul_sub_smul_of_dvd_crossInt3 {u₁ u₂ : Fin 3 → ℤ} {p : ℤ}
    (h0 : p ∣ crossInt3 u₁ u₂ 0) (h1 : p ∣ crossInt3 u₁ u₂ 1) (h2 : p ∣ crossInt3 u₁ u₂ 2)
    (k j : Fin 3) : p ∣ (u₁ k * u₂ j - u₂ k * u₁ j) := by
  dsimp [crossInt3] at h0 h1 h2
  fin_cases k <;> fin_cases j <;> dsimp
  · simp [mul_comm]
  · convert h2 using 1; ring
  · convert dvd_neg.mpr h1 using 1; ring
  · convert dvd_neg.mpr h2 using 1; ring
  · simp [mul_comm]
  · convert h0 using 1; ring
  · convert h1 using 1; ring
  · convert dvd_neg.mpr h0 using 1; ring
  · simp [mul_comm]

/-- Two linearly independent vectors `u₁, u₂ : Fin 3 → ℤ` form a primitive pair iff every
integer vector in their real span lies in their integer span. -/
theorem isPrimitivePair3_iff_span_real_inter {u₁ u₂ : Fin 3 → ℤ}
    (hli : LinearIndependent ℤ ![u₁, u₂]) :
    IsPrimitivePair3 u₁ u₂ ↔
      ∀ z : Fin 3 → ℤ,
        (fun j ↦ (z j : ℝ)) ∈
          Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![u₁, u₂] i j : ℝ))) →
        z ∈ Submodule.span ℤ (Set.range ![u₁, u₂]) := by
  refine ⟨fun h _ hz ↦ h.mem_span_int_of_mem_span_real hz, fun hinter ↦ ?_⟩
  let c := crossInt3 u₁ u₂; have hc_ne : c ≠ 0 := crossInt3_ne_zero hli
  let g₁₂ : ℕ := Int.gcd (c 0) (c 1); let d : ℕ := Int.gcd (g₁₂ : ℤ) (c 2)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have h01 := Int.gcd_eq_zero_iff.mp (by exact_mod_cast (Int.gcd_eq_zero_iff.mp hd_eq).1 :
      Int.gcd (c 0) (c 1) = 0)
    exact hc_ne (funext fun j ↦ by
      fin_cases j <;> simp [h01.1, h01.2, (Int.gcd_eq_zero_iff.mp hd_eq).2])
  have hd_eq_one : d = 1 := by
    by_contra hd_ne
    let p : ℕ := d.minFac; have hp_prime : Nat.Prime p := Nat.minFac_prime hd_ne
    have hp_gt : 1 < p := hp_prime.one_lt
    have hp_dvd_d : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast Nat.minFac_dvd d
    have hp_dvd_g : (p : ℤ) ∣ (g₁₂ : ℤ) := hp_dvd_d.trans (Int.gcd_dvd_left _ _)
    have hp_dvd_c0 := hp_dvd_g.trans (Int.gcd_dvd_left _ _)
    have hp_dvd_c1 := hp_dvd_g.trans (Int.gcd_dvd_right _ _)
    have hp_dvd_c2 := hp_dvd_d.trans (Int.gcd_dvd_right _ _)
    have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hall : ∀ j : Fin 3, (p : ℤ) ∣ u₁ j
    · let w : Fin 3 → ℤ := fun j ↦ u₁ j / (p : ℤ)
      have hpw : (p : ℤ) • w = u₁ := by ext j; exact Int.mul_ediv_cancel' (hall j)
      have hw_real : (fun j ↦ (w j : ℝ)) ∈
          Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![u₁, u₂] i j : ℝ))) :=
        mem_span_real_pair_iff.mpr ⟨(p : ℝ)⁻¹, 0, by
          ext j; have hpwj : (p : ℝ) * (w j : ℝ) = (u₁ j : ℝ) := by exact_mod_cast congr_fun hpw j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hpwj, inv_mul_cancel_left₀ hpR_ne]; simp⟩
      obtain ⟨a₀, a₁, ha⟩ := mem_span_int_pair_iff.mp (hinter w hw_real)
      have hcomb : (((p : ℤ) * a₀ - 1) : ℤ) • u₁ + ((p : ℤ) * a₁) • u₂ = 0 := by
        ext j; have h1 := congr_fun hpw j; have h2 := congr_fun ha j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; nlinarith
      have h0 := hli ![((p : ℤ) * a₀ - 1), (p : ℤ) * a₁]
        (by simpa [Fin.sum_univ_two] using hcomb) 0
      simp only [Matrix.cons_val_zero] at h0
      have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨a₀, by linarith⟩
      have : p ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hp_dvd1
      omega
    · push Not at hall; obtain ⟨k, hk⟩ := hall
      let w : Fin 3 → ℤ := fun j ↦ (u₁ k * u₂ j - u₂ k * u₁ j) / (p : ℤ)
      have hpw (j : Fin 3) : (p : ℤ) * w j = u₁ k * u₂ j - u₂ k * u₁ j :=
        Int.mul_ediv_cancel' (dvd_smul_sub_smul_of_dvd_crossInt3 hp_dvd_c0 hp_dvd_c1 hp_dvd_c2 k j)
      have hw_real : (fun j ↦ (w j : ℝ)) ∈
          Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![u₁, u₂] i j : ℝ))) :=
        mem_span_real_pair_iff.mpr ⟨-(u₂ k : ℝ) / (p : ℝ), (u₁ k : ℝ) / (p : ℝ), by
          ext j
          have hpwj : (p : ℝ) * (w j : ℝ) = (u₁ k : ℝ) * (u₂ j : ℝ) - (u₂ k : ℝ) * (u₁ j : ℝ) := by
            exact_mod_cast hpw j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hpR_ne]; linarith⟩
      obtain ⟨a₀, a₁, ha⟩ := mem_span_int_pair_iff.mp (hinter w hw_real)
      have hcomb : ((p : ℤ) * a₀ + u₂ k) • u₁ + ((p : ℤ) * a₁ - u₁ k) • u₂ = 0 := by
        ext j; have h1 := hpw j; have h2 := congr_fun ha j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢; nlinarith
      have h1 := hli ![((p : ℤ) * a₀ + u₂ k), ((p : ℤ) * a₁ - u₁ k)]
        (by simpa [Fin.sum_univ_two] using hcomb) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      exact hk ⟨a₁, by linarith⟩
  let x := Int.gcdA (g₁₂ : ℤ) (c 2); let y := Int.gcdB (g₁₂ : ℤ) (c 2)
  let a := Int.gcdA (c 0) (c 1); let b := Int.gcdB (c 0) (c 1)
  refine ⟨![x * a, x * b, y], ?_⟩
  rw [isIntLatticeBasis3_iff, det_eq_dot_crossInt3]
  have hdot : (x * a) * c 0 + (x * b) * c 1 + y * c 2 = 1 := by
    have hg_bez := Int.gcd_eq_gcd_ab (c 0) (c 1); have hd_bez := Int.gcd_eq_gcd_ab (g₁₂ : ℤ) (c 2)
    have hd1 : (d : ℤ) = 1 := by exact_mod_cast hd_eq_one
    calc (x * a) * c 0 + (x * b) * c 1 + y * c 2
        = (c 0 * a + c 1 * b) * x + c 2 * y := by ring
      _ = (g₁₂ : ℤ) * x + c 2 * y := by rw [hg_bez]
      _ = 1 := hd_bez.symm.trans hd1
  change |(x * a) * c 0 + (x * b) * c 1 + y * c 2| = 1
  rw [hdot, abs_one]

private lemma linearIndependent_of_unitSquare {u₁ u₂ : Fin 3 → ℤ}
    (hsq : ∀ α β : ℝ, α ∈ Icc 0 1 → β ∈ Icc 0 1 →
      ¬ ((α = 0 ∨ α = 1) ∧ (β = 0 ∨ β = 1)) →
      ¬ ∃ z : Fin 3 → ℤ,
        α • (fun j ↦ (u₁ j : ℝ)) + β • (fun j ↦ (u₂ j : ℝ)) = fun j ↦ (z j : ℝ)) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ fun j : Fin 3 ↦ (![u₁, u₂] i j : ℝ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcomb : c 0 • (fun j ↦ (u₁ j : ℝ)) + c 1 • (fun j ↦ (u₂ j : ℝ)) = 0 := by
    simpa [Fin.sum_univ_two] using hc
  by_contra hne
  have hne_pair : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hne fun i ↦ by fin_cases i <;> simp [h0]
  have hden_pos : 0 < 2 * (|c 0| + |c 1|) := by
    rcases hne_pair with h0 | h1
    · linarith [abs_pos.mpr h0, abs_nonneg (c 1)]
    · linarith [abs_pos.mpr h1, abs_nonneg (c 0)]
  let s : ℝ := (2 * (|c 0| + |c 1|))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hden_pos
  let a : ℝ := s * c 0; let b : ℝ := s * c 1
  have hab : a • (fun j ↦ (u₁ j : ℝ)) + b • (fun j ↦ (u₂ j : ℝ)) = 0 := by
    dsimp [a, b]; rw [← smul_smul, ← smul_smul, ← smul_add, hcomb, smul_zero]
  have hab_sum_ne : |c 0| + |c 1| ≠ 0 := by linarith
  have hs_eq : s * (|c 0| + |c 1|) = 1 / 2 := by
    dsimp [s]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hab_sum_ne, mul_one, one_div]
  have ha_abs : |a| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      hs_pos.le).trans_eq hs_eq
  have hb_abs : |b| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      hs_pos.le).trans_eq hs_eq
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := hne_pair.imp (mul_ne_zero hs_pos.ne') (mul_ne_zero hs_pos.ne')
  have ha_bounds := abs_le.mp ha_abs; have hb_bounds := abs_le.mp hb_abs
  rcases le_or_gt 0 a with ha_nn | ha_neg <;> rcases le_or_gt 0 b with hb_nn | hb_neg
  · refine hsq a b ⟨ha_nn, by linarith⟩ ⟨hb_nn, by linarith⟩ ?_
      ⟨0, by ext j; simpa using congr_fun hab j⟩
    rintro ⟨ha01, hb01⟩; rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1
    · exact hab_ne.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
    all_goals linarith
  · refine hsq a (1 + b) ⟨ha_nn, by linarith⟩ ⟨by linarith, by linarith⟩
      (fun ⟨_, hb01⟩ ↦ by rcases hb01 with hb0 | hb1 <;> linarith)
      ⟨u₂, by rw [add_smul, one_smul, add_left_comm, hab, add_zero]⟩
  · refine hsq (1 + a) b ⟨by linarith, by linarith⟩ ⟨hb_nn, by linarith⟩
      (fun ⟨ha01, _⟩ ↦ by rcases ha01 with ha0 | ha1 <;> linarith)
      ⟨u₁, by rw [add_smul, one_smul, add_assoc, hab, add_zero]⟩
  · refine hsq (-a) (-b) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (fun ⟨ha01, hb01⟩ ↦ by rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1 <;> linarith)
      ⟨0, by ext j; have := congr_fun hab j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Int.cast_zero] at this ⊢; linarith⟩

/-- Unit-square characterization of `IsPrimitivePair3`: `{u₁, u₂}` is primitive in `ℤ³` iff
no point `(α, β) ∈ [0, 1]² \ {(0,0), (0,1), (1,0), (1,1)}` satisfies
`α u₁ + β u₂ ∈ ℤ³`. -/
theorem isPrimitivePair3_iff_unitSquare (u₁ u₂ : Fin 3 → ℤ) :
    IsPrimitivePair3 u₁ u₂ ↔
      ∀ α β : ℝ, α ∈ Icc 0 1 → β ∈ Icc 0 1 →
        ¬ ((α = 0 ∨ α = 1) ∧ (β = 0 ∨ β = 1)) →
        ¬ ∃ z : Fin 3 → ℤ,
          α • (fun j ↦ (u₁ j : ℝ)) + β • (fun j ↦ (u₂ j : ℝ)) = fun j ↦ (z j : ℝ) := by
  constructor
  · intro h α β hα hβ hnot ⟨z, hz⟩
    obtain ⟨a₀, a₁, ha⟩ := mem_span_int_pair_iff.mp
      (h.mem_span_int_of_mem_span_real (mem_span_real_pair_iff.mpr ⟨α, β, hz⟩))
    rcases h with ⟨u₃, hu₃⟩; have hli := hu₃.linearIndependent_real
    rw [Fintype.linearIndependent_iff] at hli
    have hdiff : ∑ i : Fin 3, (![α - a₀, β - a₁, 0] i) •
        (fun j ↦ (![u₁, u₂, u₃] i j : ℝ)) = 0 := by
      ext j; have h1 := congr_fun hz j
      have h2 : (a₀ : ℝ) * (u₁ j : ℝ) + (a₁ : ℝ) * (u₂ j : ℝ) = (z j : ℝ) := by
        exact_mod_cast congr_fun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Pi.zero_apply]
      change (α - (a₀ : ℝ)) * (u₁ j : ℝ) + (β - (a₁ : ℝ)) * (u₂ j : ℝ) + 0 * (u₃ j : ℝ) = 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1; linarith
    have hα_eq : α = (a₀ : ℝ) := sub_eq_zero.mp (by simpa using hli _ hdiff 0)
    have hβ_eq : β = (a₁ : ℝ) := sub_eq_zero.mp (by simpa using hli _ hdiff 1)
    have ha0_bnd : 0 ≤ a₀ ∧ a₀ ≤ 1 := by exact_mod_cast And.intro (hα_eq ▸ hα.1) (hα_eq ▸ hα.2)
    have ha1_bnd : 0 ≤ a₁ ∧ a₁ ≤ 1 := by exact_mod_cast And.intro (hβ_eq ▸ hβ.1) (hβ_eq ▸ hβ.2)
    have hα01 : α = 0 ∨ α = 1 := by
      rcases (by omega : a₀ = 0 ∨ a₀ = 1) with h0 | h1
      · simp [hα_eq, h0]
      · simp [hα_eq, h1]
    have hβ01 : β = 0 ∨ β = 1 := by
      rcases (by omega : a₁ = 0 ∨ a₁ = 1) with h0 | h1
      · simp [hβ_eq, h0]
      · simp [hβ_eq, h1]
    exact hnot ⟨hα01, hβ01⟩
  · intro hsq
    have hliR := linearIndependent_of_unitSquare hsq
    have hliZ : LinearIndependent ℤ ![u₁, u₂] := by
      rw [Fintype.linearIndependent_iff] at hliR ⊢; intro c hc i
      have hcR : ∑ k : Fin 2, (c k : ℝ) • (fun j ↦ (![u₁, u₂] k j : ℝ)) = 0 := by
        ext j; have hcj := congr_fun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
          Pi.zero_apply] at hcj ⊢
        exact_mod_cast hcj
      exact_mod_cast hliR (fun k ↦ (c k : ℝ)) hcR i
    rw [isPrimitivePair3_iff_span_real_inter hliZ]; intro z hz
    obtain ⟨c₀, c₁, hc⟩ := mem_span_real_pair_iff.mp hz
    let α : ℝ := Int.fract c₀; let β : ℝ := Int.fract c₁
    let w : Fin 3 → ℤ := z - ⌊c₀⌋ • u₁ - ⌊c₁⌋ • u₂
    have hα_lt := Int.fract_lt_one c₀; have hβ_lt := Int.fract_lt_one c₁
    have hfrac_comb : α • (fun j ↦ (u₁ j : ℝ)) + β • (fun j ↦ (u₂ j : ℝ)) =
        fun j ↦ (w j : ℝ) := by
      ext j; have hcj : c₀ * (u₁ j : ℝ) + c₁ * (u₂ j : ℝ) = (z j : ℝ) := congr_fun hc j
      have hfl0 := Int.floor_add_fract c₀; have hfl1 := Int.floor_add_fract c₁
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, Pi.sub_apply, Int.cast_sub,
        Int.cast_mul]
      rw [← hfl0, ← hfl1] at hcj; linarith
    have hcorner : (α = 0 ∨ α = 1) ∧ (β = 0 ∨ β = 1) := by
      by_contra hnot
      exact hsq α β ⟨Int.fract_nonneg _, hα_lt.le⟩ ⟨Int.fract_nonneg _, hβ_lt.le⟩
        hnot ⟨w, hfrac_comb⟩
    have hα0 : α = 0 := hcorner.1.resolve_right hα_lt.ne
    have hβ0 : β = 0 := hcorner.2.resolve_right hβ_lt.ne
    have hw0 : w = 0 := by
      ext j; have h := congr_fun hfrac_comb j
      simp only [hα0, hβ0, zero_smul, add_zero, Pi.zero_apply] at h; exact_mod_cast h.symm
    exact mem_span_int_pair_iff.mpr ⟨⌊c₀⌋, ⌊c₁⌋, by
      ext j; have hj := congr_fun hw0 j
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.add_apply] at hj ⊢
      linarith⟩

/-- Existence of the inductive base triple `w₀ = (1, 0, 0)`, `w_{-1} = (0, p₁ 0, p₁ 1)`,
`w_{-2} = (0, p₂ 0, p₂ 1)` forming a $\mathbb{Z}^3$-basis with `(p₁ 0, p₁ 1)` coprime, both
coordinates nonzero, and lying in `interior (coneRegion θ δ)`. -/
theorem exists_intLatticeBasis3_base (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₁ p₂ : Fin 2 → ℤ,
      Int.gcd (p₁ 0) (p₁ 1) = 1 ∧ p₁ 0 ≠ 0 ∧ p₁ 1 ≠ 0 ∧
        (fun i ↦ (p₁ i : ℝ)) ∈ interior (coneRegion θ δ) ∧
        IsIntLatticeBasis3 ![1, 0, 0] ![0, p₁ 0, p₁ 1] ![0, p₂ 0, p₂ 1] := by
  obtain ⟨p₁, hgcd, hp0, hp1, hmem⟩ := exists_coprime_mem_interior_coneRegion θ hδ
  let p₂ : Fin 2 → ℤ := ![-Int.gcdB (p₁ 0) (p₁ 1), Int.gcdA (p₁ 0) (p₁ 1)]
  refine ⟨p₁, p₂, hgcd, hp0, hp1, hmem, ?_⟩
  rw [isIntLatticeBasis3_iff]
  have hbez := Int.gcd_eq_gcd_ab (p₁ 0) (p₁ 1)
  rw [hgcd, Nat.cast_one] at hbez
  have hdet :
      (Matrix.of ![![(1 : ℤ), 0, 0], ![0, p₁ 0, p₁ 1], ![0, p₂ 0, p₂ 1]]).det = 1 := by
    rw [det_matrix_of_fin3]; dsimp [p₂]; linarith
  rw [hdet, abs_one]

end IntLatticeBasis3

/-! ### Section 4: General-Dimension Norm Expansion Lemma (`\label{Lemma14}`) -/

section NormExpansion

private lemma seminorm_le_sum_norm {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    N x ≤ (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N x = N (∑ i : Fin d, x i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N (x i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |x i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg N _)
    _ = (∑ i : Fin d, N (Pi.single i (1 : ℝ))) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma seminorm_continuous {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have habs : |N x - N y| ≤ N (x - y) := abs_sub_le_iff.mpr ⟨by
    simpa using map_add_le_add N (x - y) y, by
    have h := map_add_le_add N (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h; linarith⟩
  exact habs.trans (seminorm_le_sum_norm N (x - y))

/-- Convergence in the standard topology on `Fin d → ℝ` to a nonzero limit `w` implies
convergence of `unitDir N` with respect to any definite seminorm `N`. -/
theorem tendsto_unitDir_of_tendsto_euclid {α : Type*} {l : Filter α} {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite) {b : α → Fin d → ℝ} {w : Fin d → ℝ}
    (hb : Tendsto b l (𝓝 w)) (hw : w ≠ 0) :
    Tendsto (fun k ↦ unitDir N (b k)) l (𝓝 (unitDir N w)) :=
  (((seminorm_continuous N).continuousAt.tendsto.comp hb).inv₀
    (hN.ne_zero_of_ne_zero hw)).smul hb

/-- Along a ray `b k = r k • w + rest k` with `w ≠ 0`, `r k → ∞`, and `rest k` bounded, the
normalized direction `unitDir N (b k)` converges to `unitDir N w`. -/
theorem tendsto_unitDir_of_ray {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} (hN : N.IsDefinite)
    {b rest : ℕ → Fin d → ℝ} {r : ℕ → ℝ} {w : Fin d → ℝ} (hw : w ≠ 0)
    (hb : ∀ᶠ k in atTop, b k = r k • w + rest k)
    (hr : Tendsto r atTop atTop)
    (hrest : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖rest k‖)) :
    Tendsto (fun k ↦ unitDir N (b k)) atTop (𝓝 (unitDir N w)) := by
  obtain ⟨C, hC⟩ := hrest
  have hr_pos : ∀ᶠ k in atTop, 0 < r k := hr.eventually (eventually_gt_atTop 0)
  have hscaled : Tendsto (fun k ↦ w + (r k)⁻¹ • rest k) atTop (𝓝 w) := by
    have h0 : Tendsto (fun k ↦ (r k)⁻¹ • rest k) atTop (𝓝 (0 : Fin d → ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun k ↦ (r k)⁻¹ * max C 0) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hr).mul_const (max C 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hr_pos, hC] with k hrk hCk
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le)]
      exact mul_le_mul_of_nonneg_left (hCk.trans (le_max_left C 0)) (inv_nonneg.mpr hrk.le)
    simpa using tendsto_const_nhds.add h0
  have heq : ∀ᶠ k in atTop, unitDir N (w + (r k)⁻¹ • rest k) = unitDir N (b k) := by
    filter_upwards [hb, hr_pos] with k hbk hrk
    conv_rhs =>
      rw [hbk, ← unitDir_smul_of_pos N (inv_pos.mpr hrk), smul_add, smul_smul,
        inv_mul_cancel₀ hrk.ne', one_smul]
  exact (tendsto_unitDir_of_tendsto_euclid hN hscaled hw).congr' heq

/-- Along a ray `b k = r k • w + rest k` with `w ≠ 0`, `r k → ∞`, and `rest k` bounded,
`b k ≠ 0` holds eventually. -/
theorem eventually_ne_zero_of_ray {d : ℕ} {b rest : ℕ → Fin d → ℝ} {r : ℕ → ℝ} {w : Fin d → ℝ}
    (hw : w ≠ 0) (hb : ∀ᶠ k in atTop, b k = r k • w + rest k)
    (hr : Tendsto r atTop atTop)
    (hrest : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖rest k‖)) :
    ∀ᶠ k in atTop, b k ≠ 0 := by
  obtain ⟨C, hC⟩ := hrest
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hr_big : ∀ᶠ k in atTop, (max C 0 + 1) / ‖w‖ < r k :=
    hr.eventually (eventually_gt_atTop ((max C 0 + 1) / ‖w‖))
  filter_upwards [hb, hC, hr_big] with k hbk hCk hrk h0
  have h1 : ‖r k • w‖ = ‖rest k‖ := by
    have : r k • w = -rest k := eq_neg_of_add_eq_zero_left (hbk ▸ h0)
    rw [this, norm_neg]
  rw [norm_smul, Real.norm_of_nonneg ((div_nonneg (by positivity) hw_pos.le).trans hrk.le)] at h1
  have hmul : max C 0 + 1 < r k * ‖w‖ := (div_lt_iff₀ hw_pos).mp hrk
  linarith [hCk.trans (le_max_left C 0)]

/-- **General-dimension norm expansion lemma**: for any definite seminorm `N` on `Fin d → ℝ`,
if `a k → t` (`t ≠ 0`), `b k ≠ 0` for all `k`, and `unitDir N (b k) → unitDir N t`, then
`N (a k) < N (a k + b k)` holds eventually. -/
theorem tendsto_unitDir_norm_lt_norm_add {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : N.IsDefinite) {a b : ℕ → Fin d → ℝ} {t : Fin d → ℝ}
    (ha : Tendsto a atTop (𝓝 t)) (ht : t ≠ 0) (hb : ∀ k, b k ≠ 0)
    (hb_dir : Tendsto (fun k ↦ unitDir N (b k)) atTop (𝓝 (unitDir N t))) :
    ∀ᶠ k : ℕ in atTop, N (a k) < N (a k + b k) := by
  have hNt_pos : 0 < N t := hN.pos_of_ne_zero ht
  have hNa : Tendsto (fun k ↦ N (a k)) atTop (𝓝 (N t)) :=
    (seminorm_continuous N).continuousAt.tendsto.comp ha
  let rem : ℕ → Fin d → ℝ := fun k ↦ N (a k) • unitDir N (b k) - a k
  have hrem : Tendsto rem atTop (𝓝 (0 : Fin d → ℝ)) := by
    have hlim : N t • unitDir N t - t = 0 := by rw [norm_smul_unitDir_of_pos hNt_pos, sub_self]
    simpa [rem, hlim] using (hNa.smul hb_dir).sub ha
  have hNrem : Tendsto (fun k ↦ N (rem k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, map_zero] using
      (seminorm_continuous N).continuousAt.tendsto.comp hrem
  have hNa_pos : ∀ᶠ k in atTop, 0 < N (a k) := hNa.eventually (lt_mem_nhds hNt_pos)
  have hlt_rem : ∀ᶠ k in atTop, N (rem k) < N (a k) :=
    ((hNa.sub hNrem).eventually (lt_mem_nhds (by simpa using hNt_pos))).mono fun _ hk ↦ by
      linarith
  filter_upwards [hNa_pos, hlt_rem] with k hNak hremk
  have hNbk : 0 < N (b k) := hN.pos_of_ne_zero (hb k)
  let s : ℝ := N (b k) / N (a k)
  have hs_pos : 0 < s := div_pos hNbk hNak
  have hsum_eq : a k + b k = (1 + s) • a k + s • rem k := by
    have hbk_eq : b k = s • (N (a k) • unitDir N (b k)) := by
      rw [smul_smul, show s * N (a k) = N (b k) from div_mul_cancel₀ _ hNak.ne',
        norm_smul_unitDir_of_pos hNbk]
    have hrem_eq : N (a k) • unitDir N (b k) = a k + rem k := by dsimp [rem]; abel
    rw [hbk_eq, hrem_eq, smul_add, add_smul, one_smul]; abel
  have htri : N ((1 + s) • a k) ≤ N (a k + b k) + N (-(s • rem k)) := by
    calc N ((1 + s) • a k) = N ((a k + b k) + -(s • rem k)) := by congr 1; rw [hsum_eq]; abel
      _ ≤ N (a k + b k) + N (-(s • rem k)) := map_add_le_add N _ _
  have hLHS : N ((1 + s) • a k) = (1 + s) * N (a k) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hRHS : N (-(s • rem k)) = s * N (rem k) := by
    rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg hs_pos.le]
  rw [hLHS, hRHS] at htri; nlinarith

end NormExpansion

/-! ### Section 5: Concrete Benchmark Witnesses -/

section ConcreteWitnesses

/-- Positive cone witness: `(1, 1)` lies in the interior of $\Omega(\pi/4, \pi/8)$. -/
theorem mem_interior_coneRegion_pi_div_four :
    ![(1 : ℝ), 1] ∈ interior (coneRegion (Real.pi / 4) (Real.pi / 8)) := by
  have hvec : ![(1 : ℝ), 1] =
      ![Real.sqrt 2 * Real.cos (Real.pi / 4), Real.sqrt 2 * Real.sin (Real.pi / 4)] := by
    ext i; fin_cases i <;> dsimp
    · rw [Real.cos_pi_div_four, mul_div_assoc', Real.mul_self_sqrt (by norm_num),
        div_self (by norm_num)]
    · rw [Real.sin_pi_div_four, mul_div_assoc', Real.mul_self_sqrt (by norm_num),
        div_self (by norm_num)]
  rw [hvec]
  exact mem_interior_coneRegion_of_Ioo (Real.sqrt_ne_zero'.mpr (by norm_num))
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Negative cone witness: `(0, 1)` does not belong to $\Omega(0, \pi/4)$. -/
theorem not_mem_coneRegion_zero_one : ![(0 : ℝ), 1] ∉ coneRegion 0 (Real.pi / 4) := by
  rintro ⟨r, β, hlo, hhi, hvec⟩
  have h0 : (0 : ℝ) = r * Real.cos β := congr_fun hvec 0
  have h1 : (1 : ℝ) = r * Real.sin β := congr_fun hvec 1
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hr : r = 0 := (mul_eq_zero.mp h0.symm).resolve_right hcos_pos.ne'
  simp [hr] at h1

/-- Positive $\mathbb{Z}^3$-basis witness: `![1, 0, 0]`, `![0, 1, 1]`, `![0, 0, 1]` form a basis
of $\mathbb{Z}^3$. -/
theorem isIntLatticeBasis3_std_witness :
    IsIntLatticeBasis3 ![1, 0, 0] ![0, 1, 1] ![0, 0, 1] := by
  rw [isIntLatticeBasis3_iff, det_matrix_of_fin3]; norm_num

/-- Negative primitive-pair witness: `![0, 2, 0]` and `![0, 0, 2]` do not form a primitive pair
in $\mathbb{Z}^3$. -/
theorem not_isPrimitivePair3_two_witness : ¬ IsPrimitivePair3 ![0, 2, 0] ![0, 0, 2] := by
  rintro ⟨u₃, hu₃⟩
  rw [isIntLatticeBasis3_iff, det_matrix_of_fin3] at hu₃
  have hdet : |4 * u₃ 0| = 1 := by
    convert hu₃ using 2; dsimp; ring
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> omega

/-- Concrete intended-domain witness combining `tendsto_unitDir_of_ray`,
`tendsto_unitDir_norm_lt_norm_add`, `eventually_inOppositeQuadrants_of_tendsto_unitDir`, and
`eventually_mem_interior_coneRegion_of_tendsto_unitDir_neg` on `Fin 2 → ℝ`. -/
theorem norm_lt_norm_add_ray_witness :
    let N := normSeminorm ℝ (Fin 2 → ℝ)
    let t : Fin 2 → ℝ := ![1, 1]
    let a : ℕ → Fin 2 → ℝ := fun k ↦ t + ((1 : ℝ) / (k + 1 : ℝ)) • ![1, -1]
    let b : ℕ → Fin 2 → ℝ := fun k ↦ ((k : ℝ) + 1) • t + ![1, -2]
    (∀ᶠ k in atTop, N (a k) < N (a k + b k)) ∧
      (∀ᶠ k in atTop, InOppositeQuadrants (a k) (-b k)) ∧
      (∀ᶠ k in atTop, -b k ∈ interior (coneRegion (Real.pi / 4) (Real.pi / 8))) := by
  intro N t a b
  have hN : N.IsDefinite := Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)
  have ht_ne : t ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [t] at this
  have ha : Tendsto a atTop (𝓝 t) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hvec : Tendsto (fun _ : ℕ ↦ (![1, -1] : Fin 2 → ℝ)) atTop (𝓝 ![1, -1]) :=
      tendsto_const_nhds
    simpa [a] using tendsto_const_nhds.add (hinv.smul hvec)
  have hb_ne : ∀ k, b k ≠ 0 := fun k h ↦ by
    have h0 := congr_fun h 0
    simp only [b, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
      Pi.zero_apply] at h0
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb_dir : Tendsto (fun k ↦ unitDir N (b k)) atTop (𝓝 (unitDir N t)) :=
    tendsto_unitDir_of_ray hN ht_ne (Eventually.of_forall fun _ ↦ rfl)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) isBoundedUnder_const
  have hnb_ne : ∀ᶠ k in atTop, -b k ≠ 0 :=
    Eventually.of_forall fun k ↦ neg_ne_zero.mpr (hb_ne k)
  have hnb_dir : Tendsto (fun k ↦ unitDir N (-b k)) atTop (𝓝 (unitDir N (-t))) := by
    simpa [unitDir_neg] using hb_dir.neg
  refine ⟨tendsto_unitDir_norm_lt_norm_add hN ha ht_ne hb_ne hb_dir, ?_, ?_⟩
  · exact eventually_inOppositeQuadrants_of_tendsto_unitDir hN (by simp [t]) (by simp [t]) ha
      hnb_ne hnb_dir
  · exact eventually_mem_interior_coneRegion_of_tendsto_unitDir_neg hN
      mem_interior_coneRegion_pi_div_four ht_ne hnb_ne hnb_dir

end ConcreteWitnesses

end Papers.arxiv_2308_03049
