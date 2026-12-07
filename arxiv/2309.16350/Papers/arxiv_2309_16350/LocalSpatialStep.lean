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

public import Papers.arxiv_2309_16350.LocalSpatialCommutator

import Mathlib.Topology.Compactness.Compact

/-!
# Local Non-Homogeneous Spatial Derivative Step (`step_XBi_of_IH_loc`)

Combines the local eight-box commutator loop (`LocalSpatialCommutator`), the six-step
Kolmogorov connecting map (`exists_connectMap_eq`), and `localTaylor_of_part1_compact` to prove
the spatial derivative identity
$X_{B, j} u = \sum_{i=1}^d (B_{12}^{-1} e_j)_i \big(Z_{B, i} Y_B u - Y_B Z_{B, i} u -
Z_{B, B_{22} e_i} u\big)$
on open $\Omega$ for $\delta > 1 + \vartheta$, together with its uniform inhomogeneous-norm step
estimate (`step_XBi_of_IH_loc`), its homogeneous constant-$1$ Galilean specialization
(`step_XBi_galilean_of_IH_loc`), and the compact-domain spatial partial induction helper
(`partialXB_seminorm_le_of_step_on`) from Section 5 of `arXiv:2309.16350v2` under standard
Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 5 (`eq:commutator2`, `th:main_loc`): `step_XBi_of_IH_loc`,
    `step_XBi_galilean_of_IH_loc`, `partialXB_seminorm_le_of_step_on`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_16350

open Finset Filter KineticTransport Metric Set Topology
open scoped NNReal

variable {d : ℕ}

/-! ### 1. Trajectory Rewrites, Uniform $Y_B$-Tail Helper, and Eight-Box Estimate -/

private lemma trajZ2_eq_st (B : BlockDrift d) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₂ B w τ z = expZB B w τ z := rfl

private lemma trajZ3_eq_st (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₃ B θ w τ z = expYB B (τ ^ θ) (trajZ₂ B w τ z) := rfl

private lemma trajZ4_eq_st (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) : trajZ₄ B θ w τ z = expZB B w (-τ) (trajZ₃ B θ w τ z) := rfl

private lemma trajZ5_eq_st (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₅ B θ w τ z = expYB B (-(τ ^ θ)) (trajZ₄ B θ w τ z) := rfl

private lemma trajZ6_eq_st (B : BlockDrift d) (θ : ℝ) (w : VecSpace d) (τ : ℝ)
    (z : KolmogorovGroup B.toCLM) :
    trajZ₆ B θ w τ z = expZB B (B.B₂₂ w) (-(τ ^ (θ + 1))) (trajZ₅ B θ w τ z) := rfl

private lemma loopSjk_mem_pos_st {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ) :
    (1, 1) ∈ (((Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)) ×ˢ
      ((Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k))).filter
        (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ) ∧
    (∀ p ∈ (((Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)) ×ˢ
        ((Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k))).filter
          (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ),
      0 < δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ∧
        δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ≤ δ - (1 + θ) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) := by
  have h1J : 1 ∈ (Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one, one_lt_div hθ]; linarith)),
        le_rfl⟩
  have h1K : 1 ∈ (Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith)), le_rfl⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1J, h1K⟩, by push_cast; linarith⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
  have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
  have hp2 : 1 ≤ p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
  have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
  have hp2_r : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
  exact ⟨sub_pos.mpr hlt, by nlinarith, hp1, hp2⟩

private lemma loop_YB_tail_uniform_loc {B : BlockDrift d} {Ω K₁ : Set (KolmogorovGroup B.toCLM)}
    (hΩ : IsOpen Ω) (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    ∃ C_y ≥ 0, ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
      ∀ {p : KolmogorovGroup B.toCLM}, p ∈ K₁ → ∀ {τ : ℝ}, 0 < τ →
        τ ^ θ < domainExitRadius B Ω K₁ →
        |f (expYB B (-(τ ^ θ)) p) - f p -
            ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
              ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p| ≤
          C_y * localIntrinsicHolderSeminorm B Ω K₁ θ a f * τ ^ a := by
  obtain ⟨C_y, hCy, hbd⟩ := abs_sub_taylorYB_of_pos_loc (B := B) hΩ hK₁ hK₁ne hK₁Ω hθ ha
  refine ⟨C_y, hCy.le, fun {f} hf p hp τ hτ hτθ ↦ ?_⟩
  have hsum : ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p =
      (∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p) - f p := by
    rw [(ceil_decomp_loc ha hθ).1, sum_Icc1_eq_sub_zero_loc]; simp
  rw [show f (expYB B (-(τ ^ θ)) p) - f p -
      ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p =
      f (expYB B (-(τ ^ θ)) p) - ∑ j ∈ Finset.range ((Nat.ceil (a / θ) - 1) + 1),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p by rw [hsum]; ring]
  have htb := hbd hf hp (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ)])
  rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), ← Real.rpow_mul hτ.le,
    mul_div_cancel₀ a hθ.ne'] at htb

private lemma commutator_eight_box_bound_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω K₀ K₁ K₂ : Set (KolmogorovGroup B.toCLM)} {ρ₁ ρ₂ θ δ : ℝ}
    (hΩ : IsOpen Ω) (_hK₀ : IsCompact K₀) (_hK₀ne : K₀.Nonempty)
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁Ω : K₁ ⊆ Ω)
    (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty) (hK₂Ω : K₂ ⊆ Ω)
    (hρ₁ : 0 < ρ₁)
    (hthick₁ : ∀ q ∈ K₀, ∀ q' : KolmogorovGroup B.toCLM, dist (q.t, q.ξ) (q'.t, q'.ξ) ≤ ρ₁ →
      q' ∈ K₁)
    (hρ₂ : 0 < ρ₂)
    (hthick₂ : ∀ q ∈ K₁, ∀ q' : KolmogorovGroup B.toCLM, dist (q.t, q.ξ) (q'.t, q'.ξ) ≤ ρ₂ →
      q' ∈ K₂)
    (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
        ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
          ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    {z : KolmogorovGroup B.toCLM} (hz₀ : z ∈ K₀) :
    ∃ (τ_max C_a C_b : ℝ), 0 < τ_max ∧ 0 ≤ C_a ∧ 0 ≤ C_b ∧
      ∀ (w : VecSpace d) (τ : ℝ), ‖w‖ = 1 → 0 < τ → τ ≤ τ_max → τ ≤ 1 →
        trajZ₂ B w τ z ∈ K₁ → trajZ₃ B θ w τ z ∈ K₁ → trajZ₄ B θ w τ z ∈ K₁ →
        trajZ₅ B θ w τ z ∈ K₁ → trajZ₃ B θ w τ z ∈ K₀ →
        τ ^ θ < domainExitRadius B Ω K₁ → τ * ‖w‖ < domainExitRadius B Ω K₁ →
        (∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
          (⟨(trajZ₂ B w τ z).t, ((trajZ₂ B w τ z).ξ.1, (trajZ₂ B w τ z).ξ.2 +
            s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
              (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) →
        (∀ s : ℝ, |s| ≤ τ → ∀ k ≤ d,
          (⟨(trajZ₃ B θ w τ z).t, ((trajZ₃ B θ w τ z).ξ.1, (trajZ₃ B θ w τ z).ξ.2 +
            s • ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k),
              (w.ofLp i) • coordBasis i)⟩ : KolmogorovGroup B.toCLM) ∈ K₁) →
        |u (trajZ₅ B θ w τ z) - u z -
            (τ ^ (1 + θ)) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)| ≤
          C_a * τ ^ δ + C_b * τ ^ (1 + θ + min 1 θ) := by
  have hz₁ : z ∈ K₁ := hthick₁ z hz₀ z (by simp [hρ₁.le])
  have hz₂ : z ∈ K₂ := hthick₂ z hz₁ z (by simp [hρ₂.le])
  let J_Y : Finset ℕ := (Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)
  let K_Z : Finset ℕ := (Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k)
  let S_jk : Finset (ℕ × ℕ) := (J_Y ×ˢ K_Z).filter (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ)
  have hJ_lt : ∀ j ∈ J_Y, 1 ≤ j ∧ θ * (j : ℝ) < δ := fun j hj ↦
    ⟨(Finset.mem_filter.mp hj).2,
      (lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))⟩
  have hK_lt : ∀ k ∈ K_Z, 1 ≤ k ∧ (k : ℝ) < δ := fun k hk ↦
    ⟨(Finset.mem_filter.mp hk).2,
      Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩
  obtain ⟨h11_mem, hS_pos⟩ := loopSjk_mem_pos_st hθ hδ
  let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
  let vp : VecSpace d → ℕ × ℕ → KolmogorovGroup B.toCLM → ℝ := fun w p ↦
    iterZBDeriv B w p.2 (iterYBDeriv B p.1 u) - iterYBDeriv B p.1 (iterZBDeriv B w p.2 u)
  have hIH₂ : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
        ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
          localInhomogeneousNorm B Ω K₂ θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
            C_γ * localInhomogeneousNorm B Ω K₂ θ a f) :=
    fun ha hle ↦ ⟨(hIH ha hle).1, (hIH ha hle).2 K₂ hK₂ hK₂ne hK₂Ω⟩
  obtain ⟨C_b, hCb_nn, hI8_all⟩ :=
    commutator_I8_bound_loc hB hΩ hK₂ hK₂Ω hθ hδ hIH₂ hu hz₂
  obtain ⟨Cy_δ, hCyδ_nn, hYB_δ⟩ :=
    loop_YB_tail_uniform_loc hΩ hK₁ hK₁ne hK₁Ω hθ (by linarith : 0 < δ)
  let Cy_k : ℕ → ℝ := fun k ↦
    if hk : k ∈ K_Z then
      Classical.choose
        (loop_YB_tail_uniform_loc hΩ hK₁ hK₁ne hK₁Ω hθ (sub_pos.mpr (hK_lt k hk).2))
    else 0
  have hCy_k_spec : ∀ k (hk : k ∈ K_Z), 0 ≤ Cy_k k ∧
      ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ (δ - (k : ℝ)) f →
      ∀ {p : KolmogorovGroup B.toCLM}, p ∈ K₁ → ∀ {τ : ℝ}, 0 < τ →
        τ ^ θ < domainExitRadius B Ω K₁ →
        |f (expYB B (-(τ ^ θ)) p) - f p -
            ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
              ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j f p| ≤
          Cy_k k * localIntrinsicHolderSeminorm B Ω K₁ θ (δ - (k : ℝ)) f * τ ^ (δ - (k : ℝ)) := by
    intro k hk; dsimp only [Cy_k]; rw [dite_eq_left hk]
    exact Classical.choose_spec
      (loop_YB_tail_uniform_loc hΩ hK₁ hK₁ne hK₁Ω hθ (sub_pos.mpr (hK_lt k hk).2))
  have hTay_ex : ∀ p (hp : p ∈ S_jk), ∃ δ_q > 0, ∃ c > 0,
      ∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ (αp p) f → LocalPart1Qual B Ω θ (αp p) f →
        ∀ z₀ ∈ K₀, ∀ z' ∈ K₀, quasiDistB θ B z' z₀ ≤ δ_q →
          |f z' - intrinsicTaylorPolyB B θ (αp p) f z₀ z'| ≤
            c * localInhomogeneousNorm B Ω K₂ θ (αp p) f * quasiDistB θ B z' z₀ ^ (αp p) := by
    intro p hp
    refine localTaylor_of_part1_compact hB hΩ hK₁ hK₁ne hK₂ hK₂ne hK₂Ω hρ₁ hthick₁ hρ₂ hthick₂
      hθ (hS_pos p hp).1 fun γ hγ ↦ ?_
    obtain ⟨C_γ, hCγ, hfn⟩ := (hIH₂ (hS_pos p hp).1 (hS_pos p hp).2.1).2 γ hγ
    exact ⟨C_γ, zero_le_one.trans hCγ, hfn⟩
  let δq_fun : ℕ × ℕ → ℝ := fun p ↦
    if hp : p ∈ S_jk then Classical.choose (hTay_ex p hp) else 1
  let cp_fun : ℕ × ℕ → ℝ := fun p ↦
    if hp : p ∈ S_jk then Classical.choose (Classical.choose_spec (hTay_ex p hp)).2 else 0
  have hTay_spec : ∀ p (hp : p ∈ S_jk), 0 < δq_fun p ∧ 0 < cp_fun p ∧
      ∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ (αp p) f → LocalPart1Qual B Ω θ (αp p) f →
        ∀ z₀ ∈ K₀, ∀ z' ∈ K₀, quasiDistB θ B z' z₀ ≤ δq_fun p →
          |f z' - intrinsicTaylorPolyB B θ (αp p) f z₀ z'| ≤
            cp_fun p * localInhomogeneousNorm B Ω K₂ θ (αp p) f *
              quasiDistB θ B z' z₀ ^ (αp p) := by
    intro p hp; dsimp only [δq_fun, cp_fun]; rw [dite_eq_left hp, dite_eq_left hp]
    have h1 := Classical.choose_spec (hTay_ex p hp)
    have h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  let C_qd : ℝ := 1 + (‖B.toCLM‖ * Real.exp ‖B.toCLM‖ + 1) ^ (1 / (θ + 1)) +
    (1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖)
  have hCqd_pos : 0 < C_qd := by dsimp [C_qd]; positivity
  let δ_q_min : ℝ := S_jk.inf' ⟨(1, 1), h11_mem⟩ δq_fun
  have hδq_min_pos : 0 < δ_q_min :=
    (Finset.lt_inf'_iff ⟨(1, 1), h11_mem⟩).mpr fun p hp ↦ (hTay_spec p hp).1
  let τ_max : ℝ := δ_q_min / C_qd
  have hτmax_pos : 0 < τ_max := div_pos hδq_min_pos hCqd_pos
  let M₁ := localIntrinsicHolderSeminorm B Ω K₁ θ δ u
  let M₂ := localInhomogeneousNorm B Ω K₂ θ δ u
  have hM₁ : 0 ≤ M₁ := localIntrinsicHolderSeminorm_nonneg B Ω K₁ θ δ u
  have hM₂ : 0 ≤ M₂ := localInhomogeneousNorm_nonneg B Ω K₂ θ δ u
  let C_Y5 : ℝ := ∑ j ∈ J_Y, (1 / (j.factorial : ℝ)) * ((Real.sqrt d) ^ (δ - θ * (j : ℝ)) + 1)
  let C_Z6 : ℝ := ∑ k ∈ K_Z, (1 / (k.factorial : ℝ)) * Cy_k k * (Real.sqrt d) ^ k
  let C_7 : ℝ := ∑ p ∈ S_jk, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
    (cp_fun p * 2 * (Real.sqrt d) ^ p.2 * C_qd ^ (αp p))
  have hCY5_nn : 0 ≤ C_Y5 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCZ6_nn : 0 ≤ C_Z6 := Finset.sum_nonneg fun k hk ↦
    mul_nonneg (mul_nonneg (by positivity) (hCy_k_spec k hk).1) (by positivity)
  have hC7_nn : 0 ≤ C_7 := Finset.sum_nonneg fun p hp ↦
    mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (hTay_spec p hp).2.1.le zero_le_two) (by positivity))
        (by positivity))
  let C_a : ℝ := (2 * Cy_δ + 2 * ((Real.sqrt d) ^ δ + 1) + C_Y5 + C_Z6) * M₁ + C_7 * M₂
  refine ⟨τ_max, C_a, C_b, hτmax_pos, by positivity, hCb_nn,
    fun w τ hw hτ_pos hτ_max hτ_le hz₂K₁ hz₃K₁ hz₄K₁ hz₅K₁ hz₃K₀ hτθ_δ₁ hτw_δ₁ hm1b hm2 ↦ ?_⟩
  let z₂ := trajZ₂ B w τ z; let z₃ := trajZ₃ B θ w τ z
  let z₄ := trajZ₄ B θ w τ z; let z₅ := trajZ₅ B θ w τ z
  have hz₂_eq_Y : z₂ = expYB B (-(τ ^ θ)) z₃ := by
    dsimp only [z₂, z₃]; rw [trajZ3_eq_st, ← expYB_add, add_neg_cancel, expYB_zero]
  have hz_eq_Z : z = expZB B w (-τ) z₂ := by
    dsimp only [z₂]; rw [trajZ2_eq_st, ← expZB_add, add_neg_cancel, expZB_zero]
  have hz₄_eq_Z : z₄ = expZB B w (-τ) z₃ := trajZ4_eq_st B θ w τ z
  have hz₅_eq_Y : z₅ = expYB B (-(τ ^ θ)) z₄ := trajZ5_eq_st B θ w τ z
  let I₁ := u z₅ - u z₄ - ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₄
  let I₂ := u z₄ - u z₃ - ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₃
  let I₃ := u z₃ - u z₂ + ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₃
  let I₄ := u z₂ - u z + ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₂
  let I₅₁ := ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
    (iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃ -
      ∑ k ∈ (Finset.range (Nat.ceil (δ - θ * (j : ℝ)))).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k (iterYBDeriv B j u) z₃)
  let I₆₁ := ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
    (iterZBDeriv B w k u z₃ - iterZBDeriv B w k u z₂ +
      ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j (iterZBDeriv B w k u) z₃)
  let I₇ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) *
    (vp w p z₃ - intrinsicTaylorPolyB B θ (αp p) (vp w p) z z₃)
  let I₈ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPolyB B θ (αp p) (vp w p) z z₃
  let g1 : ℕ → ℕ → ℝ := fun j k ↦
    ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * ((-τ) ^ k / (k.factorial : ℝ)) *
      iterZBDeriv B w k (iterYBDeriv B j u) z₃
  let g2 : ℕ → ℕ → ℝ := fun j k ↦
    ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * ((-τ) ^ k / (k.factorial : ℝ)) *
      iterYBDeriv B j (iterZBDeriv B w k u) z₃
  have hS_split₁ : (∑ j ∈ J_Y, ∑ k ∈ (Finset.range (Nat.ceil (δ - θ * (j : ℝ)))).filter
      (fun k ↦ 1 ≤ k), g1 j k) = ∑ p ∈ S_jk, g1 p.1 p.2 := by
    rw [show ∑ p ∈ S_jk, g1 p.1 p.2 = ∑ j ∈ J_Y, ∑ k ∈ K_Z,
      if θ * (j : ℝ) + (k : ℝ) < δ then g1 j k else 0 from by
        dsimp only [S_jk]; rw [Finset.sum_filter, Finset.sum_product]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := (hJ_lt j hj).2; have hθj : 0 ≤ θ * (j : ℝ) := mul_nonneg hθ.le (Nat.cast_nonneg j)
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, K_Z]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.lt_ceil.mpr (by linarith [Nat.lt_ceil.mp h1]), h2⟩,
      by linarith [Nat.lt_ceil.mp h1]⟩, fun ⟨⟨_, h2⟩, h⟩ ↦ ⟨Nat.lt_ceil.mpr (by linarith), h2⟩⟩
  have hS_split₂ : (∑ k ∈ K_Z, ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter
      (fun j ↦ 1 ≤ j), ((-τ) ^ k / (k.factorial : ℝ)) * ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
        iterYBDeriv B j (iterZBDeriv B w k u) z₃) = ∑ p ∈ S_jk, g2 p.1 p.2 := by
    rw [show ∑ p ∈ S_jk, g2 p.1 p.2 = ∑ k ∈ K_Z, ∑ j ∈ J_Y,
      if θ * (j : ℝ) + (k : ℝ) < δ then g2 j k else 0 from by
        dsimp only [S_jk]; rw [Finset.sum_filter, Finset.sum_product_right]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := (hK_lt k hk).2; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : ∀ j, ((-τ) ^ k / (k.factorial : ℝ)) * ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
        iterYBDeriv B j (iterZBDeriv B w k u) z₃ = g2 j k := fun j ↦ by dsimp [g2]; ring
    simp_rw [hmul]; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_range, J_Y]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.lt_ceil.mpr ((lt_div_iff₀' hθ).mpr (by
        linarith [(lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp h1)])), h2⟩,
      by linarith [(lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp h1)]⟩,
      fun ⟨⟨_, h2⟩, h⟩ ↦ ⟨Nat.lt_ceil.mpr ((lt_div_iff₀' hθ).mpr (by linarith)), h2⟩⟩
  have hdecomp : u z₅ - u z = I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇ + I₈ := by
    have h5 : (∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
          (iterYBDeriv B j u z₄ - iterYBDeriv B j u z₃)) - I₅₁ = ∑ p ∈ S_jk, g1 p.1 p.2 := by
      rw [← hS_split₁]; dsimp only [I₅₁, g1]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [mul_sub, Finset.mul_sum, ← mul_assoc]; ring
    have h6 : (∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
          (iterZBDeriv B w k u z₃ - iterZBDeriv B w k u z₂)) - I₆₁ = -∑ p ∈ S_jk, g2 p.1 p.2 := by
      rw [← hS_split₂]; dsimp only [I₆₁]; rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [mul_sub, mul_add, Finset.mul_sum, ← mul_assoc]; ring
    have h78 : I₇ + I₈ = ∑ p ∈ S_jk, g1 p.1 p.2 - ∑ p ∈ S_jk, g2 p.1 p.2 := by
      dsimp only [I₇, I₈, g1, g2]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [vp, Pi.sub_apply]; ring
    simp only [mul_sub, Finset.sum_sub_distrib] at h5 h6
    dsimp only [I₁, I₂, I₃, I₄] at *; linarith
  have hτθ_rpow : ∀ p : ℝ, (τ ^ θ) ^ p = τ ^ (θ * p) := fun p ↦ (Real.rpow_mul hτ_pos.le θ p).symm
  have hI₁ : |I₁| ≤ Cy_δ * M₁ * τ ^ δ := by
    dsimp only [I₁]; rw [hz₅_eq_Y]; exact hYB_δ hu hz₄K₁ hτ_pos hτθ_δ₁
  have hI₂ : |I₂| ≤ ((Real.sqrt d) ^ δ + 1) * M₁ * τ ^ δ := by
    dsimp only [I₂]; rw [hz₄_eq_Z]
    exact loop_ZB_tail_loc hB hΩ hK₁ hK₁ne hK₁Ω hθ (by linarith : 0 < δ) hτ_pos hw hu hm2
      hτw_δ₁
  have hI₃ : |I₃| ≤ Cy_δ * M₁ * τ ^ δ := by
    rw [show I₃ = -(u (expYB B (-(τ ^ θ)) z₃) - u z₃ - ∑ j ∈ J_Y,
      ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j u z₃) by
      dsimp only [I₃]; rw [← hz₂_eq_Y]; ring, abs_neg]
    exact hYB_δ hu hz₃K₁ hτ_pos hτθ_δ₁
  have hI₄ : |I₄| ≤ ((Real.sqrt d) ^ δ + 1) * M₁ * τ ^ δ := by
    rw [show I₄ = -(u (expZB B w (-τ) z₂) - u z₂ - ∑ k ∈ K_Z,
      ((-τ) ^ k / (k.factorial : ℝ)) * iterZBDeriv B w k u z₂) by
      dsimp only [I₄]; rw [← hz_eq_Z]; ring, abs_neg]
    exact loop_ZB_tail_loc hB hΩ hK₁ hK₁ne hK₁Ω hθ (by linarith : 0 < δ) hτ_pos hw hu hm1b
      hτw_δ₁
  have hI₅₁ : |I₅₁| ≤ C_Y5 * M₁ * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun j : ℕ ↦ (1 / (j.factorial : ℝ)) * ((Real.sqrt d) ^ (δ - θ * (j : ℝ)) + 1) *
        (M₁ * τ ^ δ)) fun j hj ↦ ?_) (le_of_eq (by dsimp only [C_Y5]; rw [← Finset.sum_mul]; ring)))
    obtain ⟨hYj_reg, hYj_sem, _⟩ := iterYB_reg_norm_loc (K := K₁) hθ hu (hJ_lt j hj).2
    have hpow_tot : (τ ^ θ) ^ j * τ ^ (δ - θ * (j : ℝ)) = τ ^ δ := by
      rw [← Real.rpow_natCast (τ ^ θ) j, hτθ_rpow, ← Real.rpow_add hτ_pos]; congr 1; ring
    have hbd := loop_ZB_tail_loc hB hΩ hK₁ hK₁ne hK₁Ω hθ (sub_pos.mpr (hJ_lt j hj).2)
      hτ_pos hw hYj_reg hm2 hτw_δ₁
    rw [← hz₄_eq_Z] at hbd
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ),
      Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hYj_sem (by positivity)) (by positivity)))
      (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hI₆₁ : |I₆₁| ≤ C_Z6 * M₁ * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun k ↦ (1 / (k.factorial : ℝ)) * Cy_k k * (Real.sqrt d) ^ k * (M₁ * τ ^ δ))
        fun k hk ↦ ?_) (le_of_eq (by dsimp only [C_Z6]; rw [← Finset.sum_mul]; ring)))
    obtain ⟨hZk_reg, hZk_sem, _⟩ := iterZBDir_reg_norm_loc hB hΩ hK₁ hK₁ne hK₁Ω hθ hu hw
      (hK_lt k hk).2
    have hpow_tot : τ ^ k * τ ^ (δ - (k : ℝ)) = τ ^ δ := by
      rw [← Real.rpow_natCast τ k, ← Real.rpow_add hτ_pos]; congr 1; ring
    have hbd := (hCy_k_spec k hk).2 hZk_reg hz₃K₁ hτ_pos hτθ_δ₁
    rw [show iterZBDeriv B w k u z₃ - iterZBDeriv B w k u z₂ +
        ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
          ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j (iterZBDeriv B w k u) z₃ =
        -(iterZBDeriv B w k u (expYB B (-(τ ^ θ)) z₃) - iterZBDeriv B w k u z₃ -
          ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
            ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYBDeriv B j (iterZBDeriv B w k u) z₃) by
      rw [← hz₂_eq_Y]; ring]
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_neg, abs_of_pos hτ_pos, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hZk_sem (hCy_k_spec k hk).1) (by positivity)))
      (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hqd_z₃ : quasiDistB θ B z₃ z ≤ C_qd * τ := quasiDistB_trajZ3_le hθ hτ_pos hτ_le hw z
  have hI₇ : |I₇| ≤ C_7 * M₂ * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun p ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        (cp_fun p * 2 * (Real.sqrt d) ^ p.2 * C_qd ^ (αp p)) * (M₂ * τ ^ δ)) fun p hp ↦ ?_)
      (le_of_eq (by dsimp only [C_7]; rw [← Finset.sum_mul]; ring)))
    obtain ⟨hvp_in, hvp_norm⟩ := commutator_diff_reg_norm_loc hB hΩ hK₂ hK₂ne hK₂Ω hθ hu hw
      (hS_pos p hp).2.2.1 (hS_pos p hp).2.2.2 (Finset.mem_filter.mp hp).2
    have hqd_p : quasiDistB θ B z₃ z ≤ δq_fun p :=
      hqd_z₃.trans (((mul_le_mul_of_nonneg_left hτ_max hCqd_pos.le).trans_eq
        (mul_div_cancel₀ _ hCqd_pos.ne')).trans (Finset.inf'_le δq_fun hp))
    have hrem := (hTay_spec p hp).2.2 hvp_in ((hIH₂ (hS_pos p hp).1 (hS_pos p hp).2.1).1 hvp_in)
      z hz₀ z₃ hz₃K₀ hqd_p
    have hqd_pow : quasiDistB θ B z₃ z ^ (αp p) ≤ C_qd ^ (αp p) * τ ^ (αp p) :=
      (Real.rpow_le_rpow (quasiDistB_nonneg _ _ _ _) hqd_z₃ (hS_pos p hp).1.le).trans_eq
        (Real.mul_rpow hCqd_pos.le hτ_pos.le)
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, abs_neg, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ), abs_of_pos hτ_pos, Nat.abs_cast, Nat.abs_cast]
    have hpow_tot : (τ ^ θ) ^ p.1 * τ ^ p.2 * τ ^ αp p = τ ^ δ := by
      rw [← Real.rpow_natCast (τ ^ θ) p.1, hτθ_rpow, ← Real.rpow_natCast τ p.2,
        ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; dsimp [αp]; ring
    have hbd_p : |vp w p z₃ - intrinsicTaylorPolyB B θ (αp p) (vp w p) z z₃| ≤
        cp_fun p * (2 * (Real.sqrt d) ^ p.2 * M₂) * (C_qd ^ (αp p) * τ ^ (αp p)) :=
      hrem.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvp_norm (hTay_spec p hp).2.1.le)
        hqd_pow (Real.rpow_nonneg (quasiDistB_nonneg _ _ _ _) _)
        (mul_nonneg (hTay_spec p hp).2.1.le (by positivity)))
    exact (mul_le_mul_of_nonneg_left hbd_p (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hI₈ := hI8_all w τ hw hτ_pos hτ_le
  have h17 : |I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇| ≤ C_a * τ ^ δ := by
    have htri : |I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇| ≤
        |I₁| + |I₂| + |I₃| + |I₄| + |I₅₁| + |I₆₁| + |I₇| := by
      linarith [abs_add_le (I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁) I₇,
        abs_add_le (I₁ + I₂ + I₃ + I₄ + I₅₁) I₆₁, abs_add_le (I₁ + I₂ + I₃ + I₄) I₅₁,
        abs_add_le (I₁ + I₂ + I₃) I₄, abs_add_le (I₁ + I₂) I₃, abs_add_le I₁ I₂]
    refine htri.trans ?_; dsimp only [C_a]; linarith [hI₁, hI₂, hI₃, hI₄, hI₅₁, hI₆₁, hI₇]
  change |u z₅ - u z - (τ ^ (1 + θ)) *
      (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)| ≤ _
  rw [hdecomp, show I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇ + I₈ -
      (τ ^ (1 + θ)) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z) =
    (I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇) +
      (I₈ - (τ ^ (1 + θ)) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h17 hI₈)

/-! ### 2. Differentiability Along $X_{B, j}$ via Non-Homogeneous Connecting Map -/

private lemma hasDerivAt_XBi_of_IH_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
        ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
          ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ δ u)
    (j : Fin d) {z : KolmogorovGroup B.toCLM} (hz : z ∈ Ω) :
    HasDerivAt (fun r : ℝ ↦ u (expXB B (coordBasis j) r z))
      (∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
          ZBDeriv B (B.B₂₂ (coordBasis i)) u z)) 0 := by
  have : NeZero d := ⟨(Fin.pos j).ne'⟩
  let L_val : VecSpace d → ℝ := fun v ↦ ∑ i : Fin d, v.ofLp i *
    (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
      ZBDeriv B (B.B₂₂ (coordBasis i)) u z)
  let d_j : ℝ := L_val (B.invB₁₂ hB (coordBasis j))
  let C_L : ℝ := ∑ i : Fin d, |ZBiDeriv B i (YBDeriv B u) z -
    YBDeriv B (ZBiDeriv B i u) z - ZBDeriv B (B.B₂₂ (coordBasis i)) u z|
  have hL_bd : ∀ v : VecSpace d, |L_val v| ≤ C_L * ‖v‖ := fun v ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d, |v.ofLp i * (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
            ZBDeriv B (B.B₂₂ (coordBasis i)) u z)|
      _ ≤ ∑ i : Fin d, ‖v‖ * |ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
            ZBDeriv B (B.B₂₂ (coordBasis i)) u z| := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (abs_nonneg _)
      _ = C_L * ‖v‖ := by rw [← Finset.mul_sum]; ring
  have hL_lin : ∀ (a b : ℝ) (v₁ v₂ : VecSpace d),
      L_val (a • v₁ + b • v₂) = a * L_val v₁ + b * L_val v₂ := fun a b v₁ v₂ ↦ by
    dsimp only [L_val]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨K₀, ρ₀, hρ₀, hK₀, hK₀ne, hK₀_sub, hK₀Ω, hth₀⟩ := exists_compact_thickening_loc hΩ
    isCompact_singleton (Set.singleton_nonempty z) (Set.singleton_subset_iff.mpr hz)
  have hz₀ : z ∈ K₀ := hK₀_sub rfl
  obtain ⟨K₁, ρ₁, hρ₁, hK₁, hK₁ne, hK₁_sub, hK₁Ω, hth₁⟩ :=
    exists_compact_thickening_loc hΩ hK₀ hK₀ne hK₀Ω
  obtain ⟨K₂, ρ₂, hρ₂, hK₂, hK₂ne, hK₂_sub, hK₂Ω, hth₂⟩ :=
    exists_compact_thickening_loc hΩ hK₁ hK₁ne hK₁Ω
  have hth_z_K₁ : ∀ p ∈ ({z} : Set (KolmogorovGroup B.toCLM)),
      ∀ q : KolmogorovGroup B.toCLM, dist (p.t, p.ξ) (q.t, q.ξ) ≤ ρ₀ → q ∈ K₁ :=
    fun p hp q hd ↦ hK₁_sub (hth₀ p hp q hd)
  obtain ⟨τ_max8, C_8a, C_8b, hτmax8, hC8a, hC8b, h8⟩ := commutator_eight_box_bound_loc hB hΩ
    hK₀ hK₀ne hK₁ hK₁ne hK₁Ω hK₂ hK₂ne hK₂Ω hρ₁ hth₁ hρ₂ hth₂ hθ hδ hIH hu hz₀
  obtain ⟨εc, hεc, hconn⟩ := exists_connectMap_eq B hB hθ
  let a_z : ℝ := min 1 (δ - 1)
  have ha_z0 : 0 < a_z := lt_min zero_lt_one (by linarith)
  have ha_z1 : a_z ≤ 1 := min_le_left _ _
  have ha_zδ1 : a_z ≤ δ - 1 := min_le_right _ _
  obtain ⟨δ_x, hδx, C_x, hCx, hx_loc⟩ :=
    local_holder_x_of_le_one_add_theta_on_thickening hB hΩ hK₀ hK₀ne hK₁ hK₁ne hK₁Ω hρ₁ hth₁
      hθ ha_z0 (ha_z1.trans (by linarith : 1 ≤ 1 + θ))
  let δ₁ := domainExitRadius B Ω K₁
  have hδ₁ : 0 < δ₁ := domainExitRadius_pos hΩ hK₁ hK₁ne hK₁Ω
  let C_B : ℝ := 2 * ‖B.invB₁₂ hB‖ ^ (1 / (θ + 1))
  have hCB0 : 0 ≤ C_B := by dsimp [C_B]; positivity
  let R_K : ℝ := ‖z.ξ‖ + 1
  have hR_pos : 0 < R_K := by dsimp [R_K]; positivity
  let M_exp : ℝ := ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (R_K + 1) + 1
  let W_max : ℝ := 2 + 2 * ‖B.B₂₂‖ + 2 * Real.exp ‖B.toCLM‖
  let M_z3 : ℝ := 1 + ‖B.toCLM‖ * Real.exp ‖B.toCLM‖ * (‖z.ξ‖ + 1)
  have hMz3_pos : 0 < M_z3 := by dsimp [M_z3]; positivity
  have hW_pos : 0 < W_max := by dsimp [W_max]; positivity
  let τ_cap : ℝ := min 1 (min τ_max8
    (min ((min (ρ₀ / (2 * M_exp)) (δ₁ / 2)) ^ (1 / θ))
      (min ((min (ρ₀ / 4) (δ₁ / 2)) / W_max) ((ρ₀ / M_z3) ^ (1 / min 1 θ)))))
  have hτ_cap_pos : 0 < τ_cap := lt_min zero_lt_one (lt_min hτmax8
    (lt_min (Real.rpow_pos_of_pos (lt_min (by positivity) (by positivity)) _)
      (lt_min (div_pos (lt_min (by positivity) (by positivity)) hW_pos)
        (Real.rpow_pos_of_pos (div_pos hρ₀ hMz3_pos) _))))
  let r_max : ℝ := min εc (min (ρ₀ / 4) (min δ_x ((τ_cap / (C_B + 1)) ^ (θ + 1))))
  have hr_max_pos : 0 < r_max := lt_min hεc (lt_min (by positivity)
    (lt_min hδx (Real.rpow_pos_of_pos (div_pos hτ_cap_pos (by positivity)) _)))
  have hu1_reg : InLocalIntrinsicHolder B Ω θ 1 u :=
    inLocalIntrinsicHolder_mono hB hΩ hθ zero_lt_one (by linarith : 1 ≤ δ) hu
  obtain ⟨huZ1, hsemZ1, _⟩ := localHolder_base_of_le_one hθ zero_lt_one le_rfl hu1_reg
  have huγ_reg : InLocalIntrinsicHolder B Ω θ (1 + a_z) u :=
    inLocalIntrinsicHolder_mono hB hΩ hθ (by positivity : 0 < 1 + a_z) (by linarith) hu
  have hZ_reg := (localStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu).2.1
  have hZ_az : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ a_z (ZBiDeriv B i u) :=
    fun i ↦ inLocalIntrinsicHolder_mono hB hΩ hθ ha_z0 ha_zδ1 (hZ_reg i)
  have hZaz_all : ∀ i : Fin d, ∀ m : Fin d, InLocalZHolder B Ω m a_z (ZBiDeriv B i u) :=
    fun i ↦ (localHolder_base_of_le_one hθ ha_z0 ha_z1 (hZ_az i)).1
  have hZaz_sem : ∀ i : Fin d, ∑ m : Fin d, localZHolderSeminorm B Ω K₁ m a_z (ZBiDeriv B i u) ≤
      localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u) := fun i ↦
    ((localHolder_base_of_le_one hθ ha_z0 ha_z1 (hZ_az i)).2.1 K₁).trans
      (localIntrinsicHolderSeminorm_le_localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u))
  let M_u1 : ℝ := localIntrinsicHolderSeminorm B Ω K₁ θ 1 u
  let M_uγ : ℝ := localIntrinsicHolderSeminorm B Ω K₁ θ (1 + a_z) u
  let M_Zaz : ℝ := ∑ i : Fin d, localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u)
  have hMu1_nn : 0 ≤ M_u1 := localIntrinsicHolderSeminorm_nonneg B Ω K₁ θ 1 u
  have hMuγ_nn : 0 ≤ M_uγ := localIntrinsicHolderSeminorm_nonneg B Ω K₁ θ (1 + a_z) u
  have hMZaz_nn : 0 ≤ M_Zaz :=
    Finset.sum_nonneg fun i _ ↦ localInhomogeneousNorm_nonneg B Ω K₁ θ a_z (ZBiDeriv B i u)
  let C_76 : ℝ := Real.sqrt d * Real.exp ‖B.toCLM‖ * M_u1
  let C_65 : ℝ := (Real.sqrt d * ‖B.B₂₂‖) ^ (1 + a_z) * M_uγ
  let C_B22_x : ℝ := ‖B.B₂₂‖ * C_x * M_Zaz * (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1))
  let C_B22_v : ℝ := ‖B.B₂₂‖ * (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z * M_Zaz
  let C_rem : ℝ := C_L * (‖B.invB₁₂ hB‖ * Real.exp ‖B.toCLM‖)
  let C_tot : ℝ := C_76 + C_65 + C_B22_x + C_B22_v + C_8a + C_8b + C_rem
  have hCtot_nn : 0 ≤ C_tot := by
    have hCL0 : 0 ≤ C_L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [C_tot, C_76, C_65, C_B22_x, C_B22_v, C_rem]; positivity
  let q_exp : ℝ := min (2 * θ + 1) (min (1 + θ + a_z) (min δ (1 + θ + min 1 θ)))
  have hq_gt : 1 + θ < q_exp := lt_min (by linarith)
    (lt_min (by linarith) (lt_min hδ (by linarith [lt_min zero_lt_one hθ])))
  have hq_nn : 0 ≤ q_exp := by linarith
  have hslope_bd : ∀ r : ℝ, r ≠ 0 → |r| ≤ r_max →
      |u (expXB B (coordBasis j) r z) - u z - r * d_j| ≤
        (C_tot * C_B ^ q_exp) * |r| ^ (q_exp / (θ + 1)) := by
    intro r hr_ne hr_le
    let h : VecSpace d := r • coordBasis j
    have hh_norm : ‖h‖ = |r| := by simp [h, norm_smul, Real.norm_eq_abs, norm_coordBasis]
    obtain ⟨w, τ, hw, hτ0, hτ_le, hmap⟩ :=
      hconn h (hh_norm.trans_le (hr_le.trans (min_le_left _ _)))
    have hτ_cap : τ ≤ τ_cap := by
      have h2 := Real.rpow_le_rpow (norm_nonneg h)
        (hh_norm.trans_le (hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _))))) (by positivity : 0 ≤ (1 : ℝ) / (θ + 1))
      rw [← Real.rpow_mul (by positivity : 0 ≤ τ_cap / (C_B + 1)),
        mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one, hh_norm] at h2
      have hτ_le' : τ ≤ C_B * |r| ^ (1 / (θ + 1)) := by
        simpa only [C_B, hh_norm, mul_assoc] using hτ_le
      exact hτ_le'.trans ((mul_le_mul_of_nonneg_left h2 hCB0).trans
        ((mul_le_mul_of_nonneg_right (by linarith : C_B ≤ C_B + 1) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity : C_B + 1 ≠ 0))))
    have hτ1 : τ ≤ 1 := hτ_cap.trans (min_le_left _ _)
    have hτ_8 : τ ≤ τ_max8 := hτ_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτθ_r : τ ^ θ ≤ min (ρ₀ / (2 * M_exp)) (δ₁ / 2) := by
      have h1 := hτ_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
      have h2 := Real.rpow_le_rpow hτ0 h1 hθ.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one] at h2
    have hτW_r : τ * W_max ≤ min (ρ₀ / 4) (δ₁ / 2) :=
      (mul_le_mul_of_nonneg_right (hτ_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))) hW_pos.le).trans_eq
        (div_mul_cancel₀ _ hW_pos.ne')
    have hτ_pos : 0 < τ := by
      by_contra hle; have hτz : τ = 0 := le_antisymm (not_lt.mp hle) hτ0
      have h0 := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) (hmap z)
      rw [connectMap_eq B hθ hτ0 w z, hτz, Real.zero_rpow (by linarith),
        Real.zero_rpow (by linarith), zero_smul, zero_smul, add_zero, sub_zero] at h0
      dsimp only at h0
      have hh0 : h = 0 := add_eq_left.mp h0.symm
      exact hr_ne (abs_eq_zero.mp (hh_norm.symm.trans (by rw [hh0, norm_zero])))
    have hh_ρ4 : ‖h‖ ≤ ρ₀ / 4 := hh_norm.trans_le (hr_le.trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    have hh_δx : ‖h‖ ≤ δ_x := hh_norm.trans_le (hr_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hz₃_K₀ : trajZ₃ B θ w τ z ∈ K₀ := by
      refine hth₀ z rfl _ ((dist_trajZ3_le hθ hτ_pos hτ1 hw z).trans ?_)
      have h1 := hτ_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
      have h2 := Real.rpow_le_rpow hτ0 h1 (lt_min zero_lt_one hθ).le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (lt_min zero_lt_one hθ).ne',
        Real.rpow_one] at h2
      exact (mul_le_mul_of_nonneg_left h2 hMz3_pos.le).trans_eq (mul_div_cancel₀ _ hMz3_pos.ne')
    obtain ⟨_, hz₂K₁, hz₃K₁, hz₄K₁, hz₅K₁, hz₆K₁, _, hτθ_δ₁, hτw_δ₁, hB22_δ₁, hw'_δ₁,
      _, hm1b, hm2, hm3, hm4⟩ := connectMap_step_bounds_loc hρ₀ hδ₁ hK₁Ω hth_z_K₁
        (fun q hq ↦ by rw [Set.mem_singleton_iff.mp hq]; dsimp [R_K]; linarith) hR_pos hθ hw hτ0
        hτ1 hτθ_r hτW_r hh_ρ4 rfl (hmap z)
    let z₅ := trajZ₅ B θ w τ z; let z₆ := trajZ₆ B θ w τ z
    let z₇ : KolmogorovGroup B.toCLM := ⟨z.t, (z.ξ.1 + h, z.ξ.2)⟩
    have hz₇_exp : expXB B (coordBasis j) r z = z₇ := by rw [expXB_def]
    have hz₇_conn : z₇ = expZB B (wPrime B θ w τ) (τ ^ (2 * θ + 1)) z₆ := by
      have h := (hmap z).symm; rw [connectMap_def] at h; exact h
    have hz₆_exp : z₆ = expZB B (B.B₂₂ w) (-(τ ^ (θ + 1))) z₅ := trajZ6_eq_st B θ w τ z
    have hp_le_τ : ∀ {p : ℝ}, 1 ≤ p → τ ^ p ≤ τ := fun hp ↦
      (Real.rpow_le_rpow_of_exponent_ge' hτ0 hτ1 zero_le_one hp).trans_eq (Real.rpow_one τ)
    have h76 : |u z₇ - u z₆| ≤ C_76 * τ ^ (2 * θ + 1) := by
      rw [hz₇_conn]
      have hbd := abs_expZB_vec_sub_sum_le hK₁ hK₁ne hK₁Ω zero_lt_one huZ1
        (hm4 (τ ^ (2 * θ + 1)) (by simp [abs_of_nonneg (Real.rpow_nonneg hτ0 _)]))
        (by rwa [abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)])
      rw [abs_of_pos (Real.rpow_pos_of_pos hτ_pos _), Real.rpow_one] at hbd
      have hSw : ∑ i : Fin d, |(wPrime B θ w τ).ofLp i| ≤ Real.sqrt d * Real.exp ‖B.toCLM‖ :=
        (sum_abs_ofLp_le_sqrt_mul_norm _).trans
          (mul_le_mul_of_nonneg_left (norm_wPrime_le hθ hτ0 hτ1 hw) (Real.sqrt_nonneg d))
      calc |u (expZB B (wPrime B θ w τ) (τ ^ (2 * θ + 1)) z₆) - u z₆|
        _ ≤ (∑ i : Fin d, localZHolderSeminorm B Ω K₁ i 1 u) *
              (τ ^ (2 * θ + 1) * ∑ i : Fin d, |(wPrime B θ w τ).ofLp i|) := hbd
        _ ≤ M_u1 * (τ ^ (2 * θ + 1) * (Real.sqrt d * Real.exp ‖B.toCLM‖)) :=
          mul_le_mul (hsemZ1 K₁) (mul_le_mul_of_nonneg_left hSw (by positivity))
            (by positivity) hMu1_nn
        _ = C_76 * τ ^ (2 * θ + 1) := by dsimp [C_76]; ring
    have h65 : |u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅| ≤
        C_65 * τ ^ ((θ + 1) * (1 + a_z)) := by
      have huγ_reg' : InLocalIntrinsicHolder B Ω θ (((1 : ℕ) : ℝ) + a_z) u := by
        simpa only [Nat.cast_one] using huγ_reg
      have hbd := abs_sub_taylorZBDir_le hB hΩ hK₁ hK₁ne hK₁Ω hθ ha_z0 ha_z1 1 huγ_reg'
        (B.B₂₂ w) (τ := -(τ ^ (θ + 1))) (fun s hs ↦ hm3 s
          (hs.trans_eq (by rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hτ0 _)])))
        (by rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)])
      have hsum_eq : ∑ k ∈ Finset.range (1 + 1), ((-(τ ^ (θ + 1))) ^ k / (k.factorial : ℝ)) *
          iterZBDeriv B (B.B₂₂ w) k u z₅ = u z₅ - τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅ := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp; ring
      rw [← hz₆_exp, hsum_eq, show u z₆ - (u z₅ - τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅) =
          u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅ by ring, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos hτ_pos _), Nat.factorial_one, Nat.cast_one, div_one,
        ← Real.rpow_mul hτ0] at hbd
      have hSw : ∑ i : Fin d, |(B.B₂₂ w).ofLp i| ≤ Real.sqrt d * ‖B.B₂₂‖ :=
        (sum_abs_ofLp_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left
          ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one])) (Real.sqrt_nonneg d))
      have hSw_pow : (∑ i : Fin d, |(B.B₂₂ w).ofLp i|) ^ (1 + a_z) ≤
          (Real.sqrt d * ‖B.B₂₂‖) ^ (1 + a_z) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hSw (by positivity)
      exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSw_pow hMuγ_nn)
        (by positivity))
    have hB22_diff : τ ^ (θ + 1) * |ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅| ≤
        (C_B22_x + C_B22_v) * τ ^ (1 + θ + a_z) := by
      have hdz : ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅ = ∑ i : Fin d,
          (B.B₂₂ w).ofLp i * (ZBiDeriv B i u z - ZBiDeriv B i u z₅) := by
        rw [ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ (by linarith : 1 < δ) hu _ hz,
          ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ (by linarith : 1 < δ) hu _ (hK₁Ω hz₅K₁),
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hc_h := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) (hmap z)
      rw [connectMap_eq B hθ hτ0 w z, add_sub_assoc] at hc_h
      dsimp only at hc_h
      have heq_h : h = (τ ^ (θ + 1)) • (B.B₁₂ w) -
          (τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).1 :=
        (add_left_cancel hc_h).symm
      have hh_τ : ‖h‖ ≤ (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) * τ ^ (θ + 1) := by
        rw [heq_h]
        have hτ21 : τ ^ (2 * θ + 1) ≤ τ ^ (θ + 1) :=
          Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1 (by linarith)
        have h1 : ‖(τ ^ (θ + 1)) • B.B₁₂ w‖ ≤ ‖B.B₁₂‖ * τ ^ (θ + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
          exact (mul_le_mul_of_nonneg_left ((B.B₁₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))
            (by positivity)).trans_eq (mul_comm _ _)
        have h2 : ‖(τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).1‖ ≤
            Real.exp ‖B.toCLM‖ * τ ^ (θ + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
          exact (mul_le_mul hτ21 (norm_remainderSeries_fst_le hθ hτ0 hτ1 hw) (norm_nonneg _)
            (by positivity)).trans_eq (mul_comm _ _)
        exact (norm_sub_le _ _).trans (by linarith)
      have hh_pow : ‖h‖ ^ (a_z / (θ + 1)) ≤
          (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) * τ ^ a_z := by
        calc ‖h‖ ^ (a_z / (θ + 1))
          _ ≤ ((‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) * τ ^ (θ + 1)) ^ (a_z / (θ + 1)) :=
            Real.rpow_le_rpow (norm_nonneg _) hh_τ (by positivity)
          _ = (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) * τ ^ a_z := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτ0,
              mul_div_cancel₀ _ (by linarith : θ + 1 ≠ 0)]
      have hz₅_coord : z₅ = ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ +
          (τ ^ (θ + 1)) • (B.B₂₂ w))⟩ := by
        have h6 := hmap z
        change expZB B (wPrime B θ w τ) (τ ^ (2 * θ + 1)) z₆ = _ at h6
        have h6t : z₆.t = z.t := by simpa [expZB_t] using congrArg KolmogorovGroup.t h6
        have h6x : z₆.ξ.1 = z.ξ.1 + h := by
          simpa [expZB_ξ] using congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) h6
        have h6v : z₆.ξ.2 = z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ := by
          have hv := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) h6
          rw [expZB_ξ] at hv
          exact eq_sub_of_add_eq hv
        have h6c : z₆ = ⟨z.t, (z.ξ.1 + h, z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ)⟩ :=
          KolmogorovGroup.ext h6t (Prod.ext h6x h6v)
        rw [hz₆_exp] at h6c
        have h5t : z₅.t = z.t := by simpa [expZB_t] using congrArg KolmogorovGroup.t h6c
        have h5x : z₅.ξ.1 = z.ξ.1 + h := by
          simpa [expZB_ξ] using congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) h6c
        have h5v : z₅.ξ.2 =
            z.ξ.2 - (τ ^ (2 * θ + 1)) • wPrime B θ w τ + (τ ^ (θ + 1)) • (B.B₂₂ w) := by
          have hv := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.2) h6c
          rw [expZB_ξ] at hv
          have hv' := eq_sub_of_add_eq hv
          rwa [neg_smul, sub_neg_eq_add] at hv'
        exact KolmogorovGroup.ext h5t (Prod.ext h5x h5v)
      let v_diff : VecSpace d := -((τ ^ (2 * θ + 1)) • wPrime B θ w τ) + (τ ^ (θ + 1)) • (B.B₂₂ w)
      have hz₅_expZ : z₅ = expZB B v_diff 1 z₇ := by
        rw [hz₅_coord, expZB_def]; ext <;> simp [z₇, v_diff, sub_eq_add_neg]; ring
      have hvdiff_bd : ‖v_diff‖ ≤ (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖) * τ ^ (θ + 1) := by
        have hτ21 : τ ^ (2 * θ + 1) ≤ τ ^ (θ + 1) :=
          Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1 (by linarith)
        have h1 : ‖(τ ^ (2 * θ + 1)) • wPrime B θ w τ‖ ≤ Real.exp ‖B.toCLM‖ * τ ^ (θ + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
          exact (mul_le_mul hτ21 (norm_wPrime_le hθ hτ0 hτ1 hw) (norm_nonneg _)
            (by positivity)).trans_eq (mul_comm _ _)
        have h2 : ‖(τ ^ (θ + 1)) • B.B₂₂ w‖ ≤ ‖B.B₂₂‖ * τ ^ (θ + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ0 _)]
          exact (mul_le_mul_of_nonneg_left ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))
            (by positivity)).trans_eq (mul_comm _ _)
        exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
      have hvdiff_W : ‖v_diff‖ ≤ τ * W_max := by
        have hτ1θ : τ ^ (θ + 1) ≤ τ := hp_le_τ (by linarith)
        have : (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖) * τ ^ (θ + 1) ≤ W_max * τ :=
          mul_le_mul (by dsimp [W_max]; linarith [Real.exp_pos ‖B.toCLM‖, norm_nonneg B.B₂₂]) hτ1θ
            (by positivity) hW_pos.le
        linarith
      have hmem_vdiff : ∀ s : ℝ, |s| ≤ 1 → ∀ k ≤ d,
          (⟨z₇.t, (z₇.ξ.1, z₇.ξ.2 + s • ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < k),
            (v_diff.ofLp m) • coordBasis m)⟩ : KolmogorovGroup B.toCLM) ∈ K₁ := fun s hs k _ ↦ by
        refine hth_z_K₁ z rfl _ ?_
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, sub_self, abs_zero, max_le_iff]
        refine ⟨hρ₀.le, ?_⟩
        let vk := ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ m.val < k),
          (v_diff.ofLp m) • coordBasis m
        have hdiff : ((z₇.ξ.1, z₇.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ =
            (h, s • vk) := by ext <;> simp [z₇]
        rw [norm_sub_rev]; change ‖((z₇.ξ.1, z₇.ξ.2 + s • vk) : VecSpace d × VecSpace d) - z.ξ‖ ≤ ρ₀
        rw [hdiff]; refine (Prod.norm_mk _ _).le.trans (max_le (hh_ρ4.trans (by linarith)) ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hs (norm_partial_coord_le v_diff k) (norm_nonneg _) zero_le_one).trans
          (by
            rw [one_mul]
            exact hvdiff_W.trans ((hτW_r.trans (min_le_left _ _)).trans (by linarith)))
      have hvdiff_δ₁ : |1| * ‖v_diff‖ < δ₁ := by
        rw [abs_one, one_mul]
        exact lt_of_le_of_lt (hvdiff_W.trans (hτW_r.trans (min_le_right _ _))) (half_lt_self hδ₁)
      have hvdiff_pow : (∑ m : Fin d, |v_diff.ofLp m|) ^ a_z ≤
          (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z * τ ^ a_z := by
        have h1 : ∑ m : Fin d, |v_diff.ofLp m| ≤
            Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖) * τ ^ (θ + 1) :=
          (sum_abs_ofLp_le_sqrt_mul_norm _).trans
            ((mul_le_mul_of_nonneg_left hvdiff_bd (Real.sqrt_nonneg d)).trans_eq (by ring))
        have h2 : (τ ^ (θ + 1)) ^ a_z ≤ τ ^ a_z := by
          rw [← Real.rpow_mul hτ0]
          exact Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1
            (le_mul_of_one_le_left ha_z0.le (by linarith [hθ]))
        calc (∑ m : Fin d, |v_diff.ofLp m|) ^ a_z
          _ ≤ ((Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) * τ ^ (θ + 1)) ^ a_z :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h1 ha_z0.le
          _ = (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z * (τ ^ (θ + 1)) ^ a_z :=
            Real.mul_rpow (by positivity) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hi_bd : ∀ i : Fin d, |ZBiDeriv B i u z - ZBiDeriv B i u z₅| ≤
          (C_x * (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) +
            (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z) *
            localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u) * τ ^ a_z := fun i ↦ by
        have hnorm_nn := localInhomogeneousNorm_nonneg B Ω K₁ θ a_z (ZBiDeriv B i u)
        have hx := (hx_loc (hZ_az i) z hz₀ h hh_δx).2
        have hx' : |ZBiDeriv B i u z₇ - ZBiDeriv B i u z| ≤
            C_x * localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u) *
              ((‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) * τ ^ a_z) := by
          have := hx.trans (mul_le_mul_of_nonneg_left hh_pow (mul_nonneg hCx hnorm_nn))
          exact this.trans_eq (by rw [show a_z / (θ + 1) = a_z / (θ + 1) from rfl])
        have hv := abs_expZB_vec_sub_sum_le hK₁ hK₁ne hK₁Ω ha_z0 (hZaz_all i)
          (hmem_vdiff 1 (by simp)) hvdiff_δ₁
        rw [← hz₅_expZ, abs_one, one_mul] at hv
        have hv' : |ZBiDeriv B i u z₅ - ZBiDeriv B i u z₇| ≤
            localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u) *
              ((Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z * τ ^ a_z) :=
          hv.trans (mul_le_mul (hZaz_sem i) hvdiff_pow (by positivity) hnorm_nn)
        have htri : |ZBiDeriv B i u z - ZBiDeriv B i u z₅| ≤
            |ZBiDeriv B i u z₇ - ZBiDeriv B i u z| + |ZBiDeriv B i u z₅ - ZBiDeriv B i u z₇| := by
          have h := abs_sub_le (ZBiDeriv B i u z) (ZBiDeriv B i u z₇) (ZBiDeriv B i u z₅)
          rwa [abs_sub_comm (ZBiDeriv B i u z) (ZBiDeriv B i u z₇),
            abs_sub_comm (ZBiDeriv B i u z₇) (ZBiDeriv B i u z₅)] at h
        linarith
      have hsum_bd : |ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅| ≤
          (‖B.B₂₂‖ * C_x * M_Zaz * (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) +
            ‖B.B₂₂‖ * (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z * M_Zaz) *
              τ ^ a_z := by
        rw [hdz]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin d, |(B.B₂₂ w).ofLp i * (ZBiDeriv B i u z - ZBiDeriv B i u z₅)|
          _ ≤ ∑ i : Fin d, ‖B.B₂₂‖ * ((C_x * (‖B.B₁₂‖ + Real.exp ‖B.toCLM‖) ^ (a_z / (θ + 1)) +
                (Real.sqrt d * (Real.exp ‖B.toCLM‖ + ‖B.B₂₂‖)) ^ a_z) *
                localInhomogeneousNorm B Ω K₁ θ a_z (ZBiDeriv B i u) * τ ^ a_z) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul ((PiLp.norm_apply_le (B.B₂₂ w) i).trans
              ((B.B₂₂.le_opNorm w).trans_eq (by rw [hw, mul_one]))) (hi_bd i) (abs_nonneg _)
              (norm_nonneg _)
          _ = _ := by
            dsimp only [M_Zaz]; simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hpow_1θaz : τ ^ (θ + 1) * τ ^ a_z = τ ^ (1 + θ + a_z) := by
        rw [← Real.rpow_add hτ_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq
        (by dsimp [C_B22_x, C_B22_v]; rw [mul_comm (τ ^ (θ + 1)), mul_assoc,
          mul_comm (τ ^ a_z), hpow_1θaz])
    have h8_use := h8 w τ hw hτ_pos hτ_8 hτ1 hz₂K₁ hz₃K₁ hz₄K₁ hz₅K₁ hz₃_K₀ hτθ_δ₁ hτw_δ₁
      hm1b hm2
    have hlin_comm : (τ ^ (θ + 1)) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z -
          ZBDeriv B (B.B₂₂ w) u z) =
        r * d_j + τ ^ (2 * θ + 1) * L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1) := by
      have hZ_Y : ZBDeriv B w (YBDeriv B u) z =
          ∑ i : Fin d, w.ofLp i * ZBiDeriv B i (YBDeriv B u) z :=
        ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ (by linarith : 1 < δ - θ)
          (localStepYB_of_theta_lt hθ (by linarith : θ < δ) hu).2.1 w hz
      have hY_Z := YBDeriv_ZBDeriv_eq_sum hB hΩ hθ hδ hu w hz
      have hZ_B := ZBDeriv_B22_eq_sum hB hΩ hθ (by linarith : 1 < δ) hu w hz
      have hL_w : τ ^ (θ + 1) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z -
            ZBDeriv B (B.B₂₂ w) u z) = L_val ((τ ^ (θ + 1)) • w) := by
        rw [hZ_Y, hY_Z, hZ_B, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      have hc_h := congrArg (fun q : KolmogorovGroup B.toCLM ↦ q.ξ.1) (hmap z)
      rw [connectMap_eq B hθ hτ0 w z, add_sub_assoc] at hc_h
      dsimp only at hc_h
      have heq_h : h = (τ ^ (θ + 1)) • (B.B₁₂ w) -
          (τ ^ (2 * θ + 1)) • (remainderSeries B θ w τ).1 :=
        (add_left_cancel hc_h).symm
      have hw_eq : (τ ^ (θ + 1)) • w = r • B.invB₁₂ hB (coordBasis j) +
          (τ ^ (2 * θ + 1)) • B.invB₁₂ hB (remainderSeries B θ w τ).1 := by
        dsimp only [h] at heq_h
        have hBinv := congrArg (B.invB₁₂ hB) heq_h
        simp only [map_sub, map_smul, BlockDrift.invB₁₂_B₁₂] at hBinv
        exact eq_add_of_sub_eq hBinv.symm
      rw [hL_w, hw_eq, hL_lin r (τ ^ (2 * θ + 1))]
    have hrem_bd : |τ ^ (2 * θ + 1) * L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1)| ≤
        C_rem * τ ^ (2 * θ + 1) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]
      have h1 : |L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1)| ≤ C_rem :=
        (hL_bd _).trans (mul_le_mul_of_nonneg_left
          (((B.invB₁₂ hB).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (norm_remainderSeries_fst_le hθ hτ0 hτ1 hw) (norm_nonneg _)))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_comm _ _)
    have hpow_le : ∀ {p : ℝ}, q_exp ≤ p → τ ^ p ≤ τ ^ q_exp := fun hp ↦
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ1 hp
    have hτq_r : τ ^ q_exp ≤ C_B ^ q_exp * |r| ^ (q_exp / (θ + 1)) := by
      have hτ_le' : τ ≤ C_B * |r| ^ (1 / (θ + 1)) := by
        simpa only [C_B, hh_norm, mul_assoc] using hτ_le
      calc τ ^ q_exp ≤ (C_B * |r| ^ (1 / (θ + 1))) ^ q_exp :=
          Real.rpow_le_rpow hτ0 hτ_le' hq_nn
        _ = C_B ^ q_exp * |r| ^ (q_exp / (θ + 1)) := by
          rw [Real.mul_rpow hCB0 (by positivity), ← Real.rpow_mul (abs_nonneg r),
            one_div_mul_eq_div]
    have hsplit_all : u z₇ - u z - r * d_j =
        (u z₇ - u z₆) + (u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅) +
          τ ^ (θ + 1) * (ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅) +
          (u z₅ - u z -
            τ ^ (1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)) +
          τ ^ (2 * θ + 1) * L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1) := by
      have hpow1 : τ ^ (1 + θ) = τ ^ (θ + 1) := by rw [add_comm]
      rw [hpow1]
      linarith [hlin_comm]
    have htri : |u z₇ - u z - r * d_j| ≤
        |u z₇ - u z₆| + |u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅| +
          τ ^ (θ + 1) * |ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅| +
          |u z₅ - u z -
            τ ^ (1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)| +
          |τ ^ (2 * θ + 1) * L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1)| := by
      rw [hsplit_all]
      have hm1 : |τ ^ (θ + 1) * (ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅)| =
          τ ^ (θ + 1) * |ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]
      linarith [abs_add_le
          (u z₇ - u z₆ + (u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅) +
            τ ^ (θ + 1) * (ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅) +
            (u z₅ - u z -
              τ ^ (1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)))
          (τ ^ (2 * θ + 1) * L_val (B.invB₁₂ hB (remainderSeries B θ w τ).1)),
        abs_add_le (u z₇ - u z₆ + (u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅) +
            τ ^ (θ + 1) * (ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅))
          (u z₅ - u z -
            τ ^ (1 + θ) * (ZBDeriv B w (YBDeriv B u) z - YBDeriv B (ZBDeriv B w u) z)),
        abs_add_le (u z₇ - u z₆ + (u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅))
          (τ ^ (θ + 1) * (ZBDeriv B (B.B₂₂ w) u z - ZBDeriv B (B.B₂₂ w) u z₅)),
        abs_add_le (u z₇ - u z₆) (u z₆ - u z₅ + τ ^ (θ + 1) * ZBDeriv B (B.B₂₂ w) u z₅)]
    have hq_exp1 : q_exp ≤ 2 * θ + 1 := min_le_left _ _
    have hq_exp3 : q_exp ≤ 1 + θ + a_z := (min_le_right _ _).trans (min_le_left _ _)
    have hq_exp2 : q_exp ≤ (θ + 1) * (1 + a_z) := by
      have h0 : 0 ≤ θ * a_z := mul_nonneg hθ.le ha_z0.le; linarith
    have hq_exp4 : q_exp ≤ δ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hq_exp5 : q_exp ≤ 1 + θ + min 1 θ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have htot_τ : |u z₇ - u z - r * d_j| ≤ C_tot * τ ^ q_exp := by
      have hb1 := h76.trans
        (mul_le_mul_of_nonneg_left (hpow_le hq_exp1) (by dsimp [C_76]; positivity))
      have hb2 := h65.trans
        (mul_le_mul_of_nonneg_left (hpow_le hq_exp2) (by dsimp [C_65]; positivity))
      have hb3 := hB22_diff.trans (mul_le_mul_of_nonneg_left (hpow_le hq_exp3)
        (by dsimp [C_B22_x, C_B22_v]; positivity))
      have hb4 := h8_use.trans (add_le_add (mul_le_mul_of_nonneg_left (hpow_le hq_exp4) hC8a)
        (mul_le_mul_of_nonneg_left (hpow_le hq_exp5) hC8b))
      have hCrem_nn : 0 ≤ C_rem := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by positivity)
      have hb5 := hrem_bd.trans (mul_le_mul_of_nonneg_left (hpow_le hq_exp1) hCrem_nn)
      dsimp only [C_tot]; linarith [htri, hb1, hb2, hb3, hb4, hb5]
    rw [hz₇_exp]
    exact htot_τ.trans ((mul_le_mul_of_nonneg_left hτq_r hCtot_nn).trans_eq (by ring))
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let p_lim : ℝ := q_exp / (θ + 1) - 1
  have hp_lim : 0 < p_lim := by
    dsimp [p_lim]; rw [sub_pos, one_lt_div (by linarith : 0 < θ + 1)]; linarith [hq_gt]
  have htend : Tendsto (fun r : ℝ ↦ (C_tot * C_B ^ q_exp) * |r| ^ p_lim) (𝓝 0) (𝓝 0) := by
    have h0_r : Tendsto (fun r : ℝ ↦ |r| ^ p_lim) (𝓝 0) (𝓝 0) := by
      have ht := ((Real.continuous_rpow_const hp_lim.le).comp continuous_abs).tendsto 0
      simpa [Function.comp_def, Real.zero_rpow hp_lim.ne'] using ht
    simpa using tendsto_const_nhds.mul h0_r
  obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2) (by positivity)
  refine ⟨min r_max η, lt_min hr_max_pos hη, fun r hr_mem hr_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hr_lt
  have hball := hη_ball (by
    rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hr_lt (min_le_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
  have hr_ne : r ≠ 0 := by simpa using hr_mem
  have hbd := hslope_bd r hr_ne (lt_of_lt_of_le hr_lt (min_le_left _ _)).le
  have hdiv : |slope (fun r : ℝ ↦ u (expXB B (coordBasis j) r z)) 0 r - d_j| ≤
      (C_tot * C_B ^ q_exp) * |r| ^ p_lim := by
    have hexp0 : expXB B (coordBasis j) 0 z = z := by ext <;> simp [expXB_def]
    rw [slope_def_field, sub_zero, hexp0,
      show (u (expXB B (coordBasis j) r z) - u z) / r - d_j =
        (u (expXB B (coordBasis j) r z) - u z - r * d_j) / r by field_simp [hr_ne],
      abs_div, div_le_iff₀ (abs_pos.mpr hr_ne)]
    have hpow_split : |r| ^ p_lim * |r| = |r| ^ (q_exp / (θ + 1)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one |r|]
      rw [← Real.rpow_add (abs_pos.mpr hr_ne)]; congr 1; dsimp [p_lim]; ring
    rwa [mul_assoc, hpow_split]
  rw [Real.dist_eq]; exact hdiv.trans_lt (by linarith)

/-! ### 3. General Non-Homogeneous Step, Galilean Step, and Compact Spatial Induction -/

private lemma local_lincomb_finset_norm {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → KolmogorovGroup B.toCLM → ℝ)
    (hf : ∀ i ∈ s, InLocalIntrinsicHolder B Ω θ a (f i)) :
    InLocalIntrinsicHolder B Ω θ a (∑ i ∈ s, c i • f i) ∧
      ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ a (∑ i ∈ s, c i • f i) ≤
          ∑ i ∈ s, |c i| * localInhomogeneousNorm B Ω K θ a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := inLocalIntrinsicHolder_zero B Ω hθ ha
    exact ⟨h0.1, fun K _ _ _ ↦ (h0.2 K).2.le⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨hs_reg, hs_norm⟩ := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    have hci := inLocalIntrinsicHolder_smul hΩ (c i) hfi
    refine ⟨inLocalIntrinsicHolder_add hΩ hci hs_reg, fun K hK hKne hKΩ ↦ ?_⟩
    have hadd := localInhomogeneousNorm_add_le hB hΩ hK hKne hKΩ hci hs_reg
    rw [localInhomogeneousNorm_smul hB hΩ hK hKne hKΩ (c i) hfi] at hadd
    exact hadd.trans (add_le_add le_rfl (hs_norm K hK hKne hKΩ))

/-- Single-step spatial derivative identity and uniform inhomogeneous-norm estimate
(`step_XBi_of_IH_loc`): for any rank-$d$ non-degenerate block drift $B$ and $\delta > 1 +
\vartheta$, assuming `LocalPart1Qual` and inhomogeneous spatial bounds below $\delta - (1 +
\vartheta)$, every $u \in C^\delta(\Omega)$ has
$X_{B, j} u \in C^{\delta - (1 + \vartheta)}(\Omega)$ satisfying
$\|X_{B, j} u\|_{\widetilde{C}^{\delta - (1 + \vartheta)}(K)} \le C_\delta
\|u\|_{\widetilde{C}^\delta(K)}$ with $C_\delta \ge 1$ independent of $u$ and $K$. -/
theorem step_XBi_of_IH_loc {B : BlockDrift d} (hB : B.NonDegenerate)
    {Ω : Set (KolmogorovGroup B.toCLM)} (hΩ : IsOpen Ω) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ a f → LocalPart1Qual B Ω θ a f) ∧
      (∀ (K : Set (KolmogorovGroup B.toCLM)), IsCompact K → K.Nonempty → K ⊆ Ω →
        ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
          ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ a f →
            localInhomogeneousNorm B Ω K θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ f) ≤
              C_γ * localInhomogeneousNorm B Ω K θ a f)) :
    ∃ C_δ ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ u →
      (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
        XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
          (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
            ZBDeriv B (B.B₂₂ (coordBasis i)) u z)) ∧
      (∀ j : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B j u)) ∧
      (∀ j : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
        localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
          C_δ * localInhomogeneousNorm B Ω K θ δ u) := by
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  obtain ⟨C_m, hCm, hmono⟩ := localInhomogeneousNorm_mono hB hΩ hθ hrem_pos
    (by linarith : δ - (1 + θ) ≤ δ - 1)
  let C_δ : ℝ := 1 + ∑ j : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
    (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|)
  have hCδ_ge : 1 ≤ C_δ := by
    dsimp only [C_δ]
    have hnn : 0 ≤ ∑ j : Fin d, ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
        (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (by have := zero_le_one.trans hCm; positivity)
    linarith
  refine ⟨C_δ, hCδ_ge, fun {u} hu ↦ ?_⟩
  have hdiff : ∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i *
        (ZBiDeriv B i (YBDeriv B u) z - YBDeriv B (ZBiDeriv B i u) z -
          ZBDeriv B (B.B₂₂ (coordBasis i)) u z) := fun j z hz ↦ by
    have hd := hasDerivAt_XBi_of_IH_loc hB hΩ hθ hδ hIH hu j hz
    exact ⟨(xBiDifferentiableAt_def B j u z).mpr hd.differentiableAt,
      by rw [XBiDeriv_apply, XBDeriv_def]; exact hd.deriv⟩
  have hY_step := localStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := localStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := localStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun i ↦ localStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 i)
  have hZY_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (ZBiDeriv B i (YBDeriv B u)) := fun i ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 i
  have hYZ_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ))
      (YBDeriv B (ZBiDeriv B i u)) := fun i ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.1
  have hZk_reg : ∀ k : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (ZBiDeriv B k u) :=
    fun k ↦ inLocalIntrinsicHolder_mono hB hΩ hθ hrem_pos (by linarith) (hZ_step.2.1 k)
  let term_i : Fin d → KolmogorovGroup B.toCLM → ℝ := fun i ↦
    ZBiDeriv B i (YBDeriv B u) - YBDeriv B (ZBiDeriv B i u) -
      ∑ k : Fin d, (B.B₂₂ (coordBasis i)).ofLp k • ZBiDeriv B k u
  have hterm_reg : ∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (term_i i) := fun i ↦
    inLocalIntrinsicHolder_sub hΩ (inLocalIntrinsicHolder_sub hΩ (hZY_reg i) (hYZ_reg i))
      (local_lincomb_finset_norm hB hΩ hθ hrem_pos Finset.univ
        (fun k ↦ (B.B₂₂ (coordBasis i)).ofLp k) (fun k ↦ ZBiDeriv B k u)
        (fun k _ ↦ hZk_reg k)).1
  have hX_eq : ∀ j : Fin d, Set.EqOn (XBiDeriv B j u)
      (∑ i : Fin d, (B.invB₁₂ hB (coordBasis j)).ofLp i • term_i i) Ω := fun j z hz ↦ by
    rw [(hdiff j z hz).2]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, term_i, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZBDeriv_eq_sum_ZBiDeriv hB hΩ hθ (by linarith : 1 < δ) hu _ hz]
  have hX_reg : ∀ j : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B j u) :=
    fun j ↦ (inLocalIntrinsicHolder_congrOn hΩ (hX_eq j)).mpr
      (local_lincomb_finset_norm hB hΩ hθ hrem_pos Finset.univ
        (fun i ↦ (B.invB₁₂ hB (coordBasis j)).ofLp i) term_i (fun i _ ↦ hterm_reg i)).1
  have hX_norm : ∀ j : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
        C_δ * localInhomogeneousNorm B Ω K θ δ u := fun j K hK hKne hKΩ ↦ by
    rw [localInhomogeneousNorm_congrOn hΩ hKΩ hθ hrem_pos (hX_eq j)]
    have houter := (local_lincomb_finset_norm hB hΩ hθ hrem_pos Finset.univ
      (fun i ↦ (B.invB₁₂ hB (coordBasis j)).ofLp i) term_i (fun i _ ↦ hterm_reg i)).2 K hK hKne hKΩ
    have hM := localInhomogeneousNorm_nonneg B Ω K θ δ u
    have hterm_bd : ∀ i : Fin d, localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (term_i i) ≤
        (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|) *
          localInhomogeneousNorm B Ω K θ δ u := fun i ↦ by
      let sum_k := ∑ k : Fin d, (B.B₂₂ (coordBasis i)).ofLp k • ZBiDeriv B k u
      have hsum_k_reg := (local_lincomb_finset_norm hB hΩ hθ hrem_pos Finset.univ
        (fun k ↦ (B.B₂₂ (coordBasis i)).ofLp k) (fun k ↦ ZBiDeriv B k u)
        (fun k _ ↦ hZk_reg k)).1
      have hdiff12 := inLocalIntrinsicHolder_sub hΩ (hZY_reg i) (hYZ_reg i)
      have hn12 : localInhomogeneousNorm B Ω K θ (δ - (1 + θ))
          (ZBiDeriv B i (YBDeriv B u) - YBDeriv B (ZBiDeriv B i u)) ≤
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (ZBiDeriv B i (YBDeriv B u)) +
            localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) := by
        have h1 := localInhomogeneousNorm_lincomb_le hB hΩ hK hKne hKΩ 1 (-1)
          (hZY_reg i) (hYZ_reg i)
        simpa [sub_eq_add_neg, neg_smul, one_smul] using h1
      have hn_tot : localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (term_i i) ≤
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (ZBiDeriv B i (YBDeriv B u)) +
            localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) +
            localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) sum_k := by
        have h1 := localInhomogeneousNorm_lincomb_le hB hΩ hK hKne hKΩ 1 (-1) hdiff12 hsum_k_reg
        change localInhomogeneousNorm B Ω K θ (δ - (1 + θ))
          ((1 : ℝ) • (ZBiDeriv B i (YBDeriv B u) - YBDeriv B (ZBiDeriv B i u)) + (-1 : ℝ) • sum_k)
          ≤ _ at h1
        rw [one_smul, neg_one_smul, ← sub_eq_add_neg, abs_one, abs_neg, abs_one, one_mul,
          one_mul] at h1
        exact h1.trans (add_le_add hn12 le_rfl)
      have hn_zy : localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (ZBiDeriv B i (YBDeriv B u)) ≤
          localInhomogeneousNorm B Ω K θ δ u := by
        have h1 := (Finset.single_le_sum (fun m _ ↦ localInhomogeneousNorm_nonneg B Ω K θ
          (δ - θ - 1) (ZBiDeriv B m (YBDeriv B u))) (Finset.mem_univ i)).trans (hZY.2.2.2 K)
        rw [show δ - θ - 1 = δ - (1 + θ) by ring] at h1
        exact h1.trans (hY_step.2.2.2 K)
      have hn_yz : localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) ≤
          localInhomogeneousNorm B Ω K θ δ u := by
        have h1 : localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B i u)) ≤
            localInhomogeneousNorm B Ω K θ (δ - 1) (ZBiDeriv B i u) := by
          simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.2.2 K
        have h2 := (Finset.single_le_sum (fun m _ ↦ localInhomogeneousNorm_nonneg B Ω K θ (δ - 1)
          (ZBiDeriv B m u)) (Finset.mem_univ i)).trans (hZ_step.2.2.2 K)
        exact h1.trans h2
      have hn_sumk : localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) sum_k ≤
          (C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|) *
            localInhomogeneousNorm B Ω K θ δ u := by
        have h1 := (local_lincomb_finset_norm hB hΩ hθ hrem_pos Finset.univ
          (fun k ↦ (B.B₂₂ (coordBasis i)).ofLp k) (fun k ↦ ZBiDeriv B k u)
          (fun k _ ↦ hZk_reg k)).2 K hK hKne hKΩ
        have h2 : ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k| *
              localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (ZBiDeriv B k u) ≤
            ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k| *
              (C_m * localInhomogeneousNorm B Ω K θ δ u) := Finset.sum_le_sum fun k _ ↦ by
          refine mul_le_mul_of_nonneg_left ((hmono (hZ_step.2.1 k) K hK hKne hKΩ).trans
            (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun m _ ↦
              localInhomogeneousNorm_nonneg B Ω K θ (δ - 1) (ZBiDeriv B m u))
              (Finset.mem_univ k)).trans (hZ_step.2.2.2 K)) (zero_le_one.trans hCm))) (abs_nonneg _)
        exact h1.trans (h2.trans_eq (by rw [← Finset.sum_mul]; ring))
      linarith
    have hsum_j : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (term_i i) ≤
        (∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|)) *
          localInhomogeneousNorm B Ω K θ δ u := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (hterm_bd i)
        (abs_nonneg _)).trans_eq (by ring)
    have hsingle : ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis j)).ofLp i| *
          (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|) ≤ C_δ := by
      dsimp only [C_δ]
      exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun m : Fin d ↦ ∑ i : Fin d, |(B.invB₁₂ hB (coordBasis m)).ofLp i| *
          (2 + C_m * ∑ k : Fin d, |(B.B₂₂ (coordBasis i)).ofLp k|))
        (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
          (by have := zero_le_one.trans hCm; positivity))
        (Finset.mem_univ j))
    exact houter.trans (hsum_j.trans (mul_le_mul_of_nonneg_right hsingle hM))
  exact ⟨hdiff, hX_reg, hX_norm⟩

/-- Galilean single-step spatial derivative identity with sharp homogeneous seminorm bound
(`step_XBi_galilean_of_IH_loc`): for $B = \mathrm{galileanBlockDrift}(d)$ and $\delta > 1 +
\vartheta$, $\sum_{j=1}^d \|X_{B, j} u\|_{C^{\delta - (1 + \vartheta)}(K)} \le
\|u\|_{C^\delta(K)}$ on every compact nonempty $K \subseteq \Omega$. -/
theorem step_XBi_galilean_of_IH_loc
    {Ω : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)} (hΩ : IsOpen Ω)
    {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) →
      (∀ {f : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
        InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ a f →
          LocalPart1Qual (galileanBlockDrift d) Ω θ a f) ∧
      (∀ (K : Set (KolmogorovGroup (galileanBlockDrift d).toCLM)),
        IsCompact K → K.Nonempty → K ⊆ Ω →
        ∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a → ∃ C_γ ≥ (1 : ℝ),
          ∀ {f : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ},
            InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ a f →
              localInhomogeneousNorm (galileanBlockDrift d) Ω K θ
                (a - (1 + θ) * (multiNorm γ : ℝ)) (partialXB (galileanBlockDrift d) γ f) ≤
              C_γ * localInhomogeneousNorm (galileanBlockDrift d) Ω K θ a f))
    {u : KolmogorovGroup (galileanBlockDrift d).toCLM → ℝ}
    (hu : InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ δ u) :
    (∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt (galileanBlockDrift d) j u z ∧
      XBiDeriv (galileanBlockDrift d) j u z =
        ZBiDeriv (galileanBlockDrift d) j (YBDeriv (galileanBlockDrift d) u) z -
          YBDeriv (galileanBlockDrift d) (ZBiDeriv (galileanBlockDrift d) j u) z) ∧
    (∀ j : Fin d, InLocalIntrinsicHolder (galileanBlockDrift d) Ω θ (δ - (1 + θ))
      (XBiDeriv (galileanBlockDrift d) j u)) ∧
    ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      ∑ j : Fin d, localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ (δ - (1 + θ))
        (XBiDeriv (galileanBlockDrift d) j u) ≤
        localIntrinsicHolderSeminorm (galileanBlockDrift d) Ω K θ δ u := by
  let B := galileanBlockDrift d
  have hB : B.NonDegenerate := galileanBlockDrift_nonDegenerate d
  obtain ⟨_, _, hstep⟩ := step_XBi_of_IH_loc hB hΩ hθ hδ hIH
  obtain ⟨hdiff_g, hX_reg, _⟩ := hstep hu
  have hB22_zero : ∀ i : Fin d, ∀ z : KolmogorovGroup B.toCLM,
      ZBDeriv B (B.B₂₂ (coordBasis i)) u z = 0 := fun i z ↦ by
    have h0 : B.B₂₂ (coordBasis i) = 0 := by simp [B]
    rw [h0, ZBDeriv_def]
    have hconst : (fun τ : ℝ ↦ u (expZB B (0 : VecSpace d) τ z)) = fun _ ↦ u z :=
      funext fun τ ↦ by congr 1; ext <;> simp
    rw [hconst]; simp
  have hinv_apply : ∀ (j i : Fin d), (B.invB₁₂ hB (coordBasis j)).ofLp i =
      if i = j then 1 else 0 := fun j i ↦ by
    dsimp only [B]; rw [galileanBlockDrift_invB₁₂, ContinuousLinearMap.id_apply, coordBasis_apply]
  have hdiff : ∀ (j : Fin d), ∀ z ∈ Ω, XBiDifferentiableAt B j u z ∧
      XBiDeriv B j u z = ZBiDeriv B j (YBDeriv B u) z - YBDeriv B (ZBiDeriv B j u) z :=
    fun j z hz ↦ by
      obtain ⟨hd, heq⟩ := hdiff_g j z hz
      refine ⟨hd, heq.trans ?_⟩
      simp_rw [hinv_apply j, hB22_zero, sub_zero, ite_mul, one_mul, zero_mul]
      exact (Finset.sum_ite_eq' Finset.univ j _).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h)
  have hY_step := localStepYB_of_theta_lt hθ (by linarith : θ < δ) hu
  have hZ_step := localStepZBi_of_one_lt hθ (by linarith : 1 < δ) hu
  have hZY := localStepZBi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_step.2.1
  have hYZ := fun j ↦ localStepYB_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_step.2.1 j)
  have hrem_pos : 0 < δ - (1 + θ) := sub_pos.mpr hδ
  refine ⟨hdiff, hX_reg, fun K hK hKne hKΩ ↦ ?_⟩
  have hj_le : ∀ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B j u) ≤
      localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (ZBiDeriv B j (YBDeriv B u)) +
        localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B j u)) :=
    fun j ↦ by
      have hZY_reg : InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (ZBiDeriv B j (YBDeriv B u)) := by
        simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 j
      have hYZ_reg : InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B j u)) := by
        simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ j).2.1
      have hcongr : Set.EqOn (XBiDeriv B j u)
          (ZBiDeriv B j (YBDeriv B u) + (-1 : ℝ) • YBDeriv B (ZBiDeriv B j u)) Ω :=
        fun z hz ↦ by
          rw [(hdiff j z hz).2]; simp [sub_eq_add_neg]
      rw [localIntrinsicHolderSeminorm_congrOn hΩ hKΩ hθ hrem_pos hcongr]
      have hadd := localIntrinsicHolderSeminorm_add_le hΩ hK hKne hKΩ hZY_reg
        (inLocalIntrinsicHolder_smul hΩ (-1) hYZ_reg)
      rwa [localIntrinsicHolderSeminorm_smul hΩ hK hKne hKΩ (-1) hYZ_reg, abs_neg, abs_one,
        one_mul] at hadd
  have hsum_zy : ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
        (ZBiDeriv B j (YBDeriv B u)) ≤
      localIntrinsicHolderSeminorm B Ω K θ (δ - θ) (YBDeriv B u) := by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.2.1 K
  have hsum_yz : ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
        (YBDeriv B (ZBiDeriv B j u)) ≤
      ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - 1) (ZBiDeriv B j u) :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ j).2.2.1 K
  have hmax : max 1 θ < δ := max_lt (by linarith) (by linarith)
  calc ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B j u)
    _ ≤ ∑ j : Fin d, (localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
          (ZBiDeriv B j (YBDeriv B u)) +
          localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (YBDeriv B (ZBiDeriv B j u))) :=
      Finset.sum_le_sum fun j _ ↦ hj_le j
    _ = (∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
          (ZBiDeriv B j (YBDeriv B u))) +
        ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ))
          (YBDeriv B (ZBiDeriv B j u)) := Finset.sum_add_distrib
    _ ≤ localIntrinsicHolderSeminorm B Ω K θ (δ - θ) (YBDeriv B u) +
        ∑ j : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - 1) (ZBiDeriv B j u) :=
      add_le_add hsum_zy hsum_yz
    _ = localIntrinsicHolderSeminorm B Ω K θ δ u :=
      (localIntrinsicHolderSeminorm_eq_gt_max B Ω K hθ hmax u).symm

private lemma foldr_XBi_inhom_le_uniform {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (h1θ : 0 < 1 + θ)
    (hstep : ∀ δ : ℝ, 1 + θ < δ → δ ≤ α → ∃ C_δ ≥ (1 : ℝ),
      ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            C_δ * localInhomogeneousNorm B Ω K θ δ f))
    (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      ∃ C_l ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
          InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localInhomogeneousNorm B Ω K θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
              (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ≤
              C_l * localInhomogeneousNorm B Ω K θ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero, List.foldr_nil]
    exact ⟨1, le_rfl, fun hu ↦ ⟨hu, fun _ _ _ _ ↦ by rw [one_mul]⟩⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ (1 + θ) * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨C_l, hCl_ge1, hl_spec⟩ := ih hnd.2 hlt'
    let δ₀ := α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i → ∃ C_r ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ},
        InLocalIntrinsicHolder B Ω θ α u →
          InLocalIntrinsicHolder B Ω θ (δ₀ - (1 + θ) * (r : ℝ))
            ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) ∧
          ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localInhomogeneousNorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ))
              ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) ≤
              C_r * localInhomogeneousNorm B Ω K θ α u := by
      intro r; induction r with
      | zero =>
        intro _
        refine ⟨C_l, hCl_ge1, fun hu ↦ ?_⟩
        obtain ⟨hreg0, hnorm0⟩ := hl_spec hu
        simpa [δ₀] using ⟨hreg0, hnorm0⟩
      | succ r ihr =>
        intro hr; obtain ⟨C_r, hCr_ge1, hr_spec⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : 1 + θ < δ₀ - (1 + θ) * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - (1 + θ) * (r : ℝ) ≤ α := by
          have : 0 ≤ (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg h1θ.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ (1 + θ) * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨C_δ, hCδ_ge1, hspec⟩ := hstep (δ₀ - (1 + θ) * (r : ℝ)) hgt hle_α
        have heq_sub : δ₀ - (1 + θ) * (r : ℝ) - (1 + θ) = δ₀ - (1 + θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        refine ⟨C_δ * C_r, one_le_mul_of_one_le_of_one_le hCδ_ge1 hCr_ge1, fun {u} hu ↦ ?_⟩
        obtain ⟨hreg_r, hnorm_r⟩ := hr_spec hu
        obtain ⟨hreg_n, hnorm_n⟩ := hspec hreg_r
        refine ⟨?_, fun K hK hKne hKΩ ↦ ?_⟩
        · rw [Function.iterate_succ_apply', ← heq_sub]; exact hreg_n i
        · rw [Function.iterate_succ_apply', ← heq_sub]
          calc localInhomogeneousNorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ) - (1 + θ))
                (XBiDeriv B i
                  ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)))
            _ ≤ C_δ * localInhomogeneousNorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ))
                  ((XBiDeriv B i)^[r] (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u)) :=
              hnorm_n i K hK hKne hKΩ
            _ ≤ C_δ * (C_r * localInhomogeneousNorm B Ω K θ α u) :=
              mul_le_mul_of_nonneg_left (hnorm_r K hK hKne hKΩ) (by linarith)
            _ = C_δ * C_r * localInhomogeneousNorm B Ω K θ α u := by ring
    obtain ⟨C_tot, hCtot, htot⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - (1 + θ) * (idx i : ℝ) = α - (1 + θ) * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    refine ⟨C_tot, hCtot, fun hu ↦ ?_⟩
    rw [List.foldr_cons, ← heq_tot]; exact htot hu

/-- Uniform spatial multi-index derivative existence, regularity, and inhomogeneous-norm bound
with constant independent of both `u` and compact `K ⊆ Ω`. -/
theorem partialXB_uniform_of_step_loc {B : BlockDrift d} {Ω : Set (KolmogorovGroup B.toCLM)}
    {θ α : ℝ} (hθ : 0 < θ)
    (hstep : ∀ δ : ℝ, 1 + θ < δ → δ ≤ α → ∃ C_δ ≥ (1 : ℝ),
      ∀ {f : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i, ∀ z ∈ Ω, XBiDifferentiableAt B i f z) ∧
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ i : Fin d, ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            C_δ * localInhomogeneousNorm B Ω K θ δ f))
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    ∃ C_γ ≥ (1 : ℝ), ∀ {u : KolmogorovGroup B.toCLM → ℝ}, InLocalIntrinsicHolder B Ω θ α u →
      localPartialXExists B Ω γ u ∧
        InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localInhomogeneousNorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
            C_γ * localInhomogeneousNorm B Ω K θ α u := by
  obtain ⟨C_γ, hCγ, hfold⟩ := foldr_XBi_inhom_le_uniform (by linarith : 0 < 1 + θ)
    (fun δ h1 h2 ↦
      let ⟨C_δ, hCδ, hs⟩ := hstep δ h1 h2
      ⟨C_δ, hCδ, fun hf ↦ ⟨(hs hf).2.1, (hs hf).2.2⟩⟩)
    γ (List.finRange d) (List.nodup_finRange d)
    (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : ∀ u : KolmogorovGroup B.toCLM → ℝ, partialXB B γ u =
      (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u :=
    fun u ↦ funext fun z ↦ partialXB_apply B γ u z
  have hnorm_sum : (multiNorm γ : ℝ) = ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) := by
    simp [multiNorm_apply, List.toFinset_finRange]
  refine ⟨C_γ, hCγ, fun {u} hu ↦ ?_⟩
  obtain ⟨_, _, hex, hreg_ex, _⟩ := localPartialXExists_of_step hθ hstep hu hγ
  obtain ⟨_, hnorm⟩ := hfold hu
  rw [hpx u, hnorm_sum]
  exact ⟨hex, by rw [← hpx u, ← hnorm_sum]; exact hreg_ex, hnorm⟩

private lemma foldr_XBi_seminorm_le_on {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (h1θ : 0 < 1 + θ)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            localIntrinsicHolderSeminorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u) (idx : Fin d → ℕ) :
    ∀ l : List (Fin d), l.Nodup → (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α →
      InLocalIntrinsicHolder B Ω θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
          (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)))
            (l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u) ≤
            localIntrinsicHolderSeminorm B Ω K θ α u := by
  intro l; induction l with
  | nil =>
    intro _ _
    simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, sub_zero, List.foldr_nil]
    exact ⟨hu, fun _ _ _ _ ↦ le_rfl⟩
  | cons i l ih =>
    intro hnd hlt; rw [List.nodup_cons] at hnd
    have hsum_eq : ∑ j ∈ (i :: l).toFinset, (idx j : ℝ) =
        (idx i : ℝ) + ∑ j ∈ l.toFinset, (idx j : ℝ) := by
      rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hnd.1)]
    have hlt' : (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) < α := by
      have : 0 ≤ (1 + θ) * (idx i : ℝ) := by positivity
      rw [hsum_eq, mul_add] at hlt; linarith
    obtain ⟨hreg0, hsem0⟩ := ih hnd.2 hlt'
    let f₀ := l.foldr (fun j f ↦ (XBiDeriv B j)^[idx j] f) u
    let δ₀ := α - (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ))
    have hstep_i : ∀ r : ℕ, r ≤ idx i →
        InLocalIntrinsicHolder B Ω θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) ∧
        ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          localIntrinsicHolderSeminorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) ≤
            localIntrinsicHolderSeminorm B Ω K θ α u := by
      intro r; induction r with
      | zero => intro _; simpa [δ₀, f₀] using ⟨hreg0, hsem0⟩
      | succ r ihr =>
        intro hr; obtain ⟨hreg_r, hsem_r⟩ := ihr (Nat.le_of_succ_le hr)
        have hgt : 1 + θ < δ₀ - (1 + θ) * (r : ℝ) := by
          have hr1 : ((r : ℝ) + 1) ≤ (idx i : ℝ) := by exact_mod_cast hr
          rw [hsum_eq, mul_add] at hlt; dsimp [δ₀]; nlinarith
        have hle_α : δ₀ - (1 + θ) * (r : ℝ) ≤ α := by
          have : 0 ≤ (1 + θ) * (∑ j ∈ l.toFinset, (idx j : ℝ)) :=
            mul_nonneg h1θ.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          have : 0 ≤ (1 + θ) * (r : ℝ) := by positivity
          dsimp [δ₀]; linarith
        obtain ⟨hreg_n, hsum_n⟩ := hstep hgt hle_α hreg_r
        have hsingle : ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
            localIntrinsicHolderSeminorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ) - (1 + θ))
              (XBiDeriv B i ((XBiDeriv B i)^[r] f₀)) ≤
            localIntrinsicHolderSeminorm B Ω K θ (δ₀ - (1 + θ) * (r : ℝ)) ((XBiDeriv B i)^[r] f₀) :=
          fun K hK hKne hKΩ ↦ (Finset.single_le_sum
            (f := fun m ↦ localIntrinsicHolderSeminorm B Ω K θ
              (δ₀ - (1 + θ) * (r : ℝ) - (1 + θ)) (XBiDeriv B m ((XBiDeriv B i)^[r] f₀)))
            (fun m _ ↦ localIntrinsicHolderSeminorm_nonneg _ _ _ _ _ _)
            (Finset.mem_univ i)).trans (hsum_n K hK hKne hKΩ)
        have heq_sub : δ₀ - (1 + θ) * (r : ℝ) - (1 + θ) = δ₀ - (1 + θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [Function.iterate_succ_apply', ← heq_sub]
        exact ⟨hreg_n i, fun K hK hKne hKΩ ↦ (hsingle K hK hKne hKΩ).trans (hsem_r K hK hKne hKΩ)⟩
    obtain ⟨hreg_f, hsem_f⟩ := hstep_i (idx i) le_rfl
    have heq_tot :
        δ₀ - (1 + θ) * (idx i : ℝ) = α - (1 + θ) * (∑ j ∈ (i :: l).toFinset, (idx j : ℝ)) := by
      rw [hsum_eq]; dsimp [δ₀]; ring
    rw [List.foldr_cons, ← heq_tot]; exact ⟨hreg_f, hsem_f⟩

/-- Homogeneous spatial seminorm bound `‖∂_x^γ u‖_{C^{α - (1 + ϑ)|γ|}(K)} ≤ ‖u‖_{C^α(K)}`
on compact nonempty `K ⊆ Ω` from a single-step spatial homogeneous estimate. -/
theorem partialXB_seminorm_le_of_step_on {B : BlockDrift d}
    {Ω : Set (KolmogorovGroup B.toCLM)} {θ α : ℝ} (hθ : 0 < θ)
    (hstep : ∀ {f : KolmogorovGroup B.toCLM → ℝ} {δ : ℝ}, 1 + θ < δ → δ ≤ α →
      InLocalIntrinsicHolder B Ω θ δ f →
        (∀ i : Fin d, InLocalIntrinsicHolder B Ω θ (δ - (1 + θ)) (XBiDeriv B i f)) ∧
        (∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
          ∑ i : Fin d, localIntrinsicHolderSeminorm B Ω K θ (δ - (1 + θ)) (XBiDeriv B i f) ≤
            localIntrinsicHolderSeminorm B Ω K θ δ f))
    {u : KolmogorovGroup B.toCLM → ℝ} (hu : InLocalIntrinsicHolder B Ω θ α u)
    {γ : Fin d → ℕ} (hγ : (1 + θ) * (multiNorm γ : ℝ) < α) :
    ∀ K, IsCompact K → K.Nonempty → K ⊆ Ω →
      localIntrinsicHolderSeminorm B Ω K θ (α - (1 + θ) * (multiNorm γ : ℝ)) (partialXB B γ u) ≤
        localIntrinsicHolderSeminorm B Ω K θ α u := by
  have hmain := foldr_XBi_seminorm_le_on (by linarith : 0 < 1 + θ) hstep hu γ (List.finRange d)
    (List.nodup_finRange d) (by simpa [multiNorm_apply, List.toFinset_finRange] using hγ)
  have hpx : partialXB B γ u =
      (List.finRange d).foldr (fun i f ↦ (XBiDeriv B i)^[γ i] f) u :=
    funext fun z ↦ partialXB_apply B γ u z
  have hnorm_sum : (multiNorm γ : ℝ) = ∑ j ∈ (List.finRange d).toFinset, (γ j : ℝ) := by
    simp [multiNorm_apply, List.toFinset_finRange]
  rw [hpx, hnorm_sum]; exact hmain.2

end Papers.arxiv_2309_16350
