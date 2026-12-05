module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MusielakSobolev.BoundedEmbedding
public import Papers.arxiv_2302_09073.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuous Fractional Musielak--Sobolev Embeddings on Bounded Domains and $\mathbb{R}^d$

Bounded Lipschitz domain embeddings (`Theorem \ref{thm2}`, `main.tex:575-582`), quantitative
lattice-cube modular estimates (`Claim` in Section 3, `main.tex:749-772`), and whole-space
critical and subcritical continuous embeddings (`Theorem \ref{thm1}(1),(2)`, `main.tex:316-331`,
proved at `main.tex:738-805`) of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`).

## Main declarations

* `isGenNFunction_fracConjugate_univ`: generalized $N$-function structure of `\widehat{G}_x^*`
* `thm2_bounded_continuous_embedding`: `Theorem \ref{thm2}(1)` on bounded Lipschitz domains
* `thm2_bounded_compact_embedding`: `Theorem \ref{thm2}(2)` on bounded Lipschitz domains
* `cube_conjugate_modular_le_jointModular_rpow`: quantitative lattice-cube modular power bound
* `thm1_claim_unit_sphere_sup_lt_top`: `Claim` (`main.tex:749`) bounding `\sup_{\|u\|=1} J_{G^*}(u)`
* `criticalWholeSpaceEmbeddingCLM`, `thm1_1_continuous_embedding`: `Theorem \ref{thm1}(1)`
* `subcriticalWholeSpaceEmbeddingCLM`, `thm1_2_continuous_embedding`: `Theorem \ref{thm1}(2)`

## Source correspondence

Formalizes `Theorem \ref{thm2}` (`main.tex:575-582`) and Section 3 / `Theorem \ref{thm1}`
(`main.tex:316-331`, `640-805`).

## Formalization Notes

* `Theorem \ref{thm2}` and `Theorem \ref{thm1}` omit the Harjulehto--Hästö two-point local
  continuity hypothesis `TwoPointA1` and the subcritical upper bound `s * g^+ < d` assumed in
  `Lemma \ref{lem2}` and `\cite{M8,M9,M32}` (counterexamples in `Counterexamples.lean`).
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real Pointwise

noncomputable section
public section

/-! ### 1. Conjugate `IsGenNFunction` helper and `Theorem \ref{thm2}` on bounded domains -/

/-- Under `(g_1)-(g_4)` and `s * g^+ < d` on `ℝ^d`, the critical conjugate `\widehat{G}_x^*` is a
generalized $N$-function on `ℝ^d`. -/
theorem isGenNFunction_fracConjugate_univ {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus)
    (hs_hi : s * gPlus < (d : ℝ)) :
    IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) :=
  h.isGenNFunction_univ.diagTrace.fracSobolevConjugate h.hd_pos h.hs0 fun x ↦
    assumesG5_of_lt_dim isOpen_univ h hs_hi x (mem_univ x)

private lemma uniformUnitBoundsOn_univ_of_assumesBf {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {C₁ C₂ : ℝ}
    (hbf : AssumesBf Set.univ Φ C₁ C₂) :
    UniformUnitBoundsOn Set.univ (uncurryTwoPoint Φ) C₁ C₂ := by
  obtain ⟨h1, h2, h3⟩ := assumesBf_iff.1 hbf
  exact uniformUnitBoundsOn_iff.2 ⟨h1, h2, fun p _ ↦ h3 p.1 (mem_univ _) p.2 (mem_univ _)⟩

/-- `Theorem \ref{thm2}(1)` (`\cite{M8,M9}`, `main.tex:575-579`): continuous linear embedding
`W^{s, G_{x,y}}(Ω) ↪ L^{\widehat{G}_x^*}(Ω)` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`. -/
theorem thm2_bounded_continuous_embedding {d : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Ω (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))] :
    ∃ T : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ]
        MusielakOrliczSpace ℝ
          (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
          (volume.restrict Ω),
      Function.Injective T ∧
      ∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] ⇑u := by
  rcases d with _ | n
  · exact absurd h.hd_pos (lt_irrefl 0)
  have hb := uniformUnitBoundsOn_univ_of_assumesBf hbf
  let T := criticalEmbeddingCLM hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
    hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1
  exact ⟨T,
    criticalEmbeddingCLM_injective hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
      hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1,
    coeFn_criticalEmbeddingCLM hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
      hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1⟩

/-- `Theorem \ref{thm2}(2)` (`\cite{M8,M9}`, `main.tex:580-582`): compact linear embedding
`W^{s, G_{x,y}}(Ω) ↪ L^{\widehat{A}_x}(Ω)` whenever `\widehat{A}_x ≺≺_Ω \widehat{G}_x^*` on a
bounded Lipschitz domain `Ω ⊆ ℝ^d`. -/
theorem thm2_bounded_compact_embedding {d : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Ω (twoPointNFunctionOfDensity a) β)
    {A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} [Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    ∃ T : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω →L[ℝ]
        MusielakOrliczSpace ℝ A (volume.restrict Ω),
      IsCompactOperator T ∧
      (∀ u, (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] ⇑u) ∧
      ∀ u : ℕ → FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Ω,
        (∃ R : ℝ, ∀ k, ‖u k‖ ≤ R) →
        ∃ u₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T u₀)) := by
  rcases d with _ | n
  · exact absurd h.hd_pos (lt_irrefl 0)
  have hb := uniformUnitBoundsOn_univ_of_assumesBf hbf
  let T := subcriticalEmbeddingCLM hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
    hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1 hsg
  exact ⟨T,
    isCompactOperator_subcriticalEmbeddingCLM hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
      hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1 hsg,
    coeFn_subcriticalEmbeddingCLM hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi
      hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1 hsg,
    fun u hbdd ↦ compactEmbedding_of_essentialSlowGrowthOn hΩ_bdd hΩ_lip h.hs0 h.hs1 h.hg_lo
      h.hg_le hs_hi hb.1 hb.2.1 ha1.1 ha1.2.1 h.hasUniformScalingBounds_univ hb ha1 hsg hbdd⟩

/-! ### 2. Quantitative lattice-cube modular estimate and `Theorem \ref{thm1}(1)` -/

private lemma simonenkoUpper_mul_le_of_le_one {p q C σ : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hC : 0 < C) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    simonenkoUpper p q (C * σ) ≤ max (C ^ p) (C ^ q) * σ ^ p := by
  rcases le_or_gt (C * σ) 1 with h1 | h1
  · rw [simonenkoUpper_of_le_one hp hpq (mul_nonneg hC.le hσ0) h1,
      Real.mul_rpow hC.le hσ0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hσ0 _)
  · rw [simonenkoUpper_of_one_le hpq h1.le, Real.mul_rpow hC.le hσ0]
    have hσ_rpow : σ ^ q ≤ σ ^ p := Real.rpow_le_rpow_of_exponent_ge' hσ0 hσ1 hp.le hpq
    exact mul_le_mul (le_max_right _ _) hσ_rpow (Real.rpow_nonneg hσ0 _)
      (le_trans (Real.rpow_nonneg hC.le p) (le_max_left _ _))

private lemma measurePreserving_vadd_restrict_local {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ v + x)
      (volume.restrict Ω) (volume.restrict (v +ᵥ Ω)) := by
  refine ⟨measurable_const_add v, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_add v) hSm, Measure.restrict_apply hSm,
    Measure.restrict_apply ((measurable_const_add v) hSm)]
  have himg : ((fun x : EuclideanSpace ℝ (Fin d) ↦ v + x) ⁻¹' S) ∩ Ω =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ v + x) ⁻¹' (S ∩ (v +ᵥ Ω)) := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [himg]
  exact (measurePreserving_add_left volume v).measure_preimage_equiv
    (f := MeasurableEquiv.addLeft v) (S ∩ (v +ᵥ Ω))

/-- Quantitative lattice-cube estimate (`main.tex:750-765`): for any cube scale `r > 0`, there is
a uniform constant `K_r > 0` such that whenever `u ∈ W^{s, G}(ℝ^d)` has `‖u‖_{(ℝ^d)} ≤ 1`,
every lattice cube `Q_{d,r}(z)` satisfies
`genMusielakModular \widehat{G}_x^* u (volume.restrict Q_{d,r}(z)) ≤`
`ENNReal.ofReal (K_r * ((u.restrict _).jointModular) ^ (g^-_* / g^+))`. -/
theorem cube_conjugate_modular_le_jointModular_rpow {d : ℕ} {s : ℝ} (r : ℝ)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    ∃ K_r : ℝ, 0 < K_r ∧
      ∀ (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ),
        u.jointLuxemburgNorm ≤ 1 →
        ∀ z : Fin d → ℤ,
          genMusielakModular
            (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
            u (volume.restrict (openLatticeCube d r z)) ≤
          ENNReal.ofReal (K_r *
            ((u.restrict (subset_univ (openLatticeCube d r z))).jointModular) ^
              (fracSobolevConjugateExp d s gMinus / gPlus)) := by
  rcases d with _ | n
  · exact absurd h.hd_pos (lt_irrefl 0)
  let G := twoPointNFunctionOfDensity a
  have hb := uniformUnitBoundsOn_univ_of_assumesBf hbf
  let Q₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := openLatticeCube (n + 1) r 0
  have hQ₀_bdd : Bornology.IsBounded Q₀ := isBounded_openLatticeCube (n + 1) r 0
  have hQ₀_lip : Q₀.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
    isLipschitzDomain_openLatticeCube n r 0
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := fractionalMusielakSobolev_continuous_embedding_bounded
    hQ₀_bdd hQ₀_lip h.hs0 h.hs1 h.hg_lo h.hg_le hs_hi hb.1 hb.2.1 ha1.1 ha1.2.1
  let ℓstar := fracSobolevConjugateExp (n + 1) s gMinus
  let mstar := fracSobolevConjugateExp (n + 1) s gPlus
  have hℓstar_pos : 0 < ℓstar := fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hℓm_star : ℓstar ≤ mstar := fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let K_r : ℝ := max ((2 * C₀) ^ ℓstar) ((2 * C₀) ^ mstar)
  have hKr_pos : 0 < K_r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) (le_max_left _ _)
  have hΦstar_gen : IsGenNFunction (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) :=
    isGenNFunction_fracConjugate_univ h hs_hi
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    (Nat.succ_pos n) h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  refine ⟨K_r, hKr_pos, fun u hu_le1 z ↦ ?_⟩
  let v := openLatticeCubeShift (n + 1) r z
  let Qz := openLatticeCube (n + 1) r z
  have hQz_eq : Qz = v +ᵥ Q₀ := openLatticeCube_eq_vadd (n + 1) r z
  let Gz := translateTwoPoint v G
  let _hGz_fact : Fact (IsGenNFunction (uncurryTwoPoint Gz)) :=
    ⟨h.isGenNFunction_univ.translateTwoPoint v⟩
  let Φstar := fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)
  let Φstar_z := fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace Gz x)
  let _hΦstar_fact : Fact (IsGenNFunction Φstar) := ⟨hΦstar_gen⟩
  let _hΦstar_z_fact : Fact (IsGenNFunction Φstar_z) := ⟨hΦstar_gen.translate v⟩
  have hsc_z : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint Gz) gMinus gPlus :=
    h.hasUniformScalingBounds_univ.translateTwoPoint_univ v
  have hb_z : UniformUnitBoundsOn Set.univ (uncurryTwoPoint Gz) C₁ C₂ :=
    hb.translateTwoPoint_univ v
  have ha1_z : TwoPointA1 (n + 1) Q₀ Gz β :=
    (ha1.mono (subset_univ (v +ᵥ Q₀))).translateTwoPoint v
  have hsc_star_z : HasUniformScalingBoundsOn Set.univ Φstar_z ℓstar mstar :=
    fun x _ ↦ hsc_star (v + x) (mem_univ _)
  let uv : FractionalMusielakSobolev (n + 1) s G (v +ᵥ Q₀) :=
    u.restrict (subset_univ (v +ᵥ Q₀))
  let wv : FractionalMusielakSobolev (n + 1) s Gz Q₀ :=
    FractionalMusielakSobolev.translateEquiv s v G Q₀ uv
  obtain ⟨hmem_wv, hnorm_wv⟩ := hC₀ Gz hsc_z hb_z ha1_z wv
  let wv_star : MusielakOrliczSpace ℝ Φstar_z (volume.restrict Q₀) :=
    hmem_wv.toMusielakOrliczSpace wv
  have hwv_star_norm : ‖wv_star‖ ≤ 2 * C₀ * uv.jointLuxemburgNorm := by
    rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
    have h1 : ‖wv‖ = ‖uv‖ := (FractionalMusielakSobolev.translateEquiv s v G Q₀).norm_map uv
    have h2 : ‖uv‖ ≤ 2 * uv.jointLuxemburgNorm := by
      linarith [uv.half_norm_le_jointLuxemburgNorm]
    exact hnorm_wv.trans (by rw [h1]; nlinarith [hC₀_pos])
  have huv_norm_le1 : uv.jointLuxemburgNorm ≤ 1 :=
    (FractionalMusielakSobolev.jointLuxemburgNorm_restrict_le (subset_univ (v +ᵥ Q₀)) u).trans
      hu_le1
  have huv_norm_nn : 0 ≤ uv.jointLuxemburgNorm := uv.jointLuxemburgNorm_nonneg
  have hmod_wv_le : musielakIntegral Φstar_z wv_star (volume.restrict Q₀) ≤
      K_r * (uv.jointLuxemburgNorm) ^ ℓstar := by
    have h1 := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar_pos hℓm_star
      hsc_star_z wv_star
    have h2 : simonenkoUpper ℓstar mstar ‖wv_star‖ ≤
        simonenkoUpper ℓstar mstar (2 * C₀ * uv.jointLuxemburgNorm) := by
      rcases le_or_gt (2 * C₀ * uv.jointLuxemburgNorm) 1 with hle | hgt
      · rw [simonenkoUpper_of_le_one hℓstar_pos hℓm_star (norm_nonneg _) (hwv_star_norm.trans hle),
          simonenkoUpper_of_le_one hℓstar_pos hℓm_star (by positivity) hle]
        exact Real.rpow_le_rpow (norm_nonneg _) hwv_star_norm hℓstar_pos.le
      · rw [simonenkoUpper_of_one_le hℓm_star hgt.le]
        rcases le_or_gt ‖wv_star‖ 1 with hle' | hgt'
        · rw [simonenkoUpper_of_le_one hℓstar_pos hℓm_star (norm_nonneg _) hle']
          exact (Real.rpow_le_one (norm_nonneg _) hle' hℓstar_pos.le).trans
            (Real.one_le_rpow hgt.le (hℓstar_pos.trans_le hℓm_star).le)
        · rw [simonenkoUpper_of_one_le hℓm_star hgt'.le]
          exact Real.rpow_le_rpow (norm_nonneg _) hwv_star_norm (hℓstar_pos.trans_le hℓm_star).le
    have h3 := simonenkoUpper_mul_le_of_le_one hℓstar_pos hℓm_star (by positivity : 0 < 2 * C₀)
      huv_norm_nn huv_norm_le1
    exact h1.trans (h2.trans h3)
  have hσ_rpow : (uv.jointLuxemburgNorm) ^ ℓstar ≤ (uv.jointModular) ^ (ℓstar / gPlus) := by
    have hlow := uv.simonenkoLower_jointLuxemburgNorm_le_jointModular h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ
    rw [simonenkoLower_of_le_one h.hg_pos h.hg_le huv_norm_nn huv_norm_le1] at hlow
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg huv_norm_nn gPlus) hlow
      (div_nonneg hℓstar_pos.le h.hgPlus_pos.le)
    rwa [← Real.rpow_mul huv_norm_nn, mul_div_cancel₀ _ h.hgPlus_pos.ne'] at hpow
  have hmp := measurePreserving_vadd_restrict_local v Q₀
  have hwv_coe : (wv_star : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Q₀]
      fun x ↦ u (v + x) := by
    have h1 := (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hmem_wv).trans
      (FractionalMusielakSobolev.coeFn_translateEquiv v G Q₀ uv)
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
      (FractionalMusielakSobolev.coeFn_restrict (subset_univ (v +ᵥ Q₀)) u)
    exact h1.trans h2
  have hmod_eq : genMusielakModular Φstar u (volume.restrict Qz) =
      ENNReal.ofReal (musielakIntegral Φstar_z wv_star (volume.restrict Q₀)) := by
    have hΦz : IsGenNFunction Φstar_z := hΦstar_gen.translate v
    have hi_wv : Integrable (fun x ↦ Φstar_z x ‖wv_star x‖) (volume.restrict Q₀) :=
      integrable_of_memGenMusielakOrlicz hΦz hsc_star_z
        (MusielakOrliczSpace.memGenMusielakOrlicz wv_star)
    have hof := ofReal_musielakIntegral_eq_genMusielakModular hΦz hi_wv
    rw [hof]
    change genMusielakModular Φstar u (volume.restrict Qz) =
      genMusielakModular Φstar_z wv_star (volume.restrict Q₀)
    rw [genMusielakModular_congr_ae hwv_coe, hQz_eq, genMusielakModular_def,
      genMusielakModular_def]
    exact (hmp.lintegral_comp_emb (Homeomorph.addLeft v).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (Φstar y ‖u y‖))).symm
  have hjmod_eq : (u.restrict (subset_univ Qz)).jointModular = uv.jointModular := by
    have haux : ∀ S : Set (EuclideanSpace ℝ (Fin (n + 1))), S = v +ᵥ Q₀ →
        (u.restrict (subset_univ S)).jointModular = uv.jointModular := by
      rintro _ rfl; rfl
    exact haux Qz hQz_eq
  rw [hmod_eq, hjmod_eq]
  exact ENNReal.ofReal_le_ofReal (hmod_wv_le.trans
    (mul_le_mul_of_nonneg_left hσ_rpow hKr_pos.le))

/-- `Claim` in the proof of `Theorem \ref{thm1}(1)` (`main.tex:749-772`): there exists a finite
constant `C > 0` bounding `∫_{ℝ^d} \widehat{G}_x^*(|u(x)|) dx ≤ C` uniformly over all
`u ∈ W^{s, G}(ℝ^d)` with `‖u‖_{(ℝ^d)} ≤ 1` (in particular all `u` with `‖u‖_{(ℝ^d)} = 1`). -/
theorem thm1_claim_unit_sphere_sup_lt_top {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
        u.jointLuxemburgNorm ≤ 1 →
        Integrable
          (fun x ↦ fracSobolevConjugate d s
            (diagTrace (twoPointNFunctionOfDensity a) x) ‖u x‖) volume ∧
        musielakIntegral
          (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
          u volume ≤ C := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := cube_conjugate_modular_le_jointModular_rpow 1 h hs_hi hbf ha1
  let G := twoPointNFunctionOfDensity a
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  have hΦstar_gen : IsGenNFunction Φstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hγ_gt1 : 1 < fracSobolevConjugateExp d s gMinus / gPlus :=
    (one_lt_div h.hgPlus_pos).2 h.hg_crit
  refine ⟨K₁, hK₁_pos, fun u hu_le1 ↦ ?_⟩
  have hρ_le1 : u.jointModular ≤ 1 := by
    have hup := u.jointModular_le_simonenkoUpper_jointLuxemburgNorm h.hg_pos h.hg_le
      h.hasUniformScalingBounds_univ
    rw [simonenkoUpper_of_le_one h.hg_pos h.hg_le u.jointLuxemburgNorm_nonneg hu_le1] at hup
    exact hup.trans (Real.rpow_le_one u.jointLuxemburgNorm_nonneg hu_le1 h.hg_pos.le)
  obtain ⟨hsum_ρ, htsum_ρ⟩ :=
    FractionalMusielakSobolev.summable_and_tsum_jointModular_restrict_openLatticeCube_le
      h.hasUniformScalingBounds_univ zero_lt_one u
  have hterm_le : ∀ z : Fin d → ℤ,
      genMusielakModular Φstar u (volume.restrict (openLatticeCube d 1 z)) ≤
        ENNReal.ofReal (K₁ *
          (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular) := fun z ↦ by
    refine (hK₁ u hu_le1 z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hrz_nn := (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular_nonneg
    have hrz_le1 : (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular ≤ 1 :=
      (FractionalMusielakSobolev.jointModular_restrict_le h.hasUniformScalingBounds_univ
        (subset_univ _) u).trans hρ_le1
    have hrpow_le : ((u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular) ^
        (fracSobolevConjugateExp d s gMinus / gPlus) ≤
        (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hrz_nn hrz_le1 zero_le_one hγ_gt1.le
    exact mul_le_mul_of_nonneg_left hrpow_le hK₁_pos.le
  have hmod_le : genMusielakModular Φstar u volume ≤ ENNReal.ofReal K₁ := by
    have hvol_eq : genMusielakModular Φstar (⇑u) volume =
        genMusielakModular Φstar (⇑u) (volume.restrict Set.univ) := by
      rw [genMusielakModular_def, genMusielakModular_def]
      exact (setLIntegral_univ _).symm
    rw [hvol_eq, ← tsum_genMusielakModular_openLatticeCube_eq zero_lt_one Φstar u]
    calc (∑' z : Fin d → ℤ, genMusielakModular Φstar u (volume.restrict (openLatticeCube d 1 z)))
        ≤ ∑' z : Fin d → ℤ, ENNReal.ofReal
            (K₁ * (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular) := by
          gcongr with z
          exact hterm_le z
      _ = ENNReal.ofReal
            (∑' z : Fin d → ℤ,
              K₁ * (u.restrict (subset_univ (openLatticeCube d 1 z))).jointModular) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun z ↦ mul_nonneg hK₁_pos.le (FractionalMusielakSobolev.jointModular_nonneg _))
            (hsum_ρ.mul_left K₁)]
      _ ≤ ENNReal.ofReal K₁ := by
          rw [tsum_mul_left]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (htsum_ρ.trans hρ_le1) hK₁_pos.le).trans_eq (mul_one K₁))
  have hu_vol_meas : AEStronglyMeasurable (⇑u) volume := by
    simpa [Measure.restrict_univ] using u.aestronglyMeasurable
  have hint : Integrable (fun x ↦ Φstar x ‖u x‖) volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      (hΦstar_gen.aestronglyMeasurable_comp hu_vol_meas.norm)
      (Eventually.of_forall fun x ↦ (hΦstar_gen.isNFunction x).nonneg _)).1
      (hmod_le.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, ?_⟩
  have hof := ofReal_musielakIntegral_eq_genMusielakModular hΦstar_gen hint
  exact (ENNReal.ofReal_le_ofReal_iff hK₁_pos.le).1 (hof ▸ hmod_le)

private lemma thm1_1_mem_and_norm {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    ∃ C_emb : ℝ, 0 < C_emb ∧
      ∀ u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
        MemGenMusielakOrlicz
          (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
          u volume ∧
        musielakLuxemburgNorm
          (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
          u volume ≤ C_emb * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := thm1_claim_unit_sphere_sup_lt_top h hs_hi hbf ha1
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)
  have hΦstar_gen : IsGenNFunction Φstar := isGenNFunction_fracConjugate_univ h hs_hi
  let _hΦstar_fact : Fact (IsGenNFunction Φstar) := ⟨hΦstar_gen⟩
  refine ⟨2 * (C + 1), by positivity, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    have hae0 : (⇑(0 : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
      simpa [Measure.restrict_univ] using
        (FractionalMusielakSobolev.coeFn_zero (d := d) (s := s)
          (G := twoPointNFunctionOfDensity a) (Ω := Set.univ))
    refine ⟨⟨AEStronglyMeasurable.congr aestronglyMeasurable_zero hae0.symm, ?_⟩, ?_⟩
    · rw [eMusielakLuxemburgNorm_congr_ae hae0, eMusielakLuxemburgNorm_zero hΦstar_gen]
      exact ENNReal.zero_lt_top
    · rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae0,
        eMusielakLuxemburgNorm_zero hΦstar_gen, ENNReal.toReal_zero, norm_zero, mul_zero]
  · have hj_pos : 0 < u.jointLuxemburgNorm :=
      lt_of_le_of_ne u.jointLuxemburgNorm_nonneg
        (Ne.symm (u.jointLuxemburgNorm_eq_zero_iff.not.2 hu))
    let w := (u.jointLuxemburgNorm)⁻¹ • u
    have hw_jnorm : w.jointLuxemburgNorm ≤ 1 := by
      dsimp only [w]
      rw [FractionalMusielakSobolev.jointLuxemburgNorm_smul, abs_inv, abs_of_pos hj_pos,
        inv_mul_cancel₀ hj_pos.ne']
    obtain ⟨hw_int, hw_le_C⟩ := hC w hw_jnorm
    have hw_vol_meas : AEStronglyMeasurable (⇑w) volume := by
      simpa [Measure.restrict_univ] using w.aestronglyMeasurable
    have hw_mem : MemGenMusielakOrlicz Φstar w volume :=
      MemGenMusielakOrlicz.of_integrable hΦstar_gen hw_vol_meas hw_int
    let w_orlicz : MusielakOrliczSpace ℝ Φstar volume := hw_mem.toMusielakOrliczSpace w
    have hw_coe : (w_orlicz : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑w :=
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hw_mem
    have hw_int_orlicz : Integrable (fun x ↦ Φstar x ‖w_orlicz x‖) volume :=
      hw_int.congr (hw_coe.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have hw_norm_le : musielakLuxemburgNorm Φstar w volume ≤ C + 1 := by
      rw [← MusielakOrliczSpace.norm_toMusielakOrliczSpace hw_mem]
      exact (lem3 w_orlicz hw_int_orlicz).trans
        (add_le_add ((musielakIntegral_congr_ae hw_coe).trans_le hw_le_C) le_rfl)
    have hae_uw : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        u.jointLuxemburgNorm • ⇑w := by
      have hsm : (⇑w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (u.jointLuxemburgNorm)⁻¹ • ⇑u :=
        (FractionalMusielakSobolev.coeFn_smul (u.jointLuxemburgNorm)⁻¹ u).filter_mono
          (by rw [Measure.restrict_univ])
      filter_upwards [hsm] with x hx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [hx, mul_inv_cancel_left₀ hj_pos.ne']
    have hu_vol_meas : AEStronglyMeasurable (⇑u) volume := by
      simpa [Measure.restrict_univ] using u.aestronglyMeasurable
    have hu_mem : MemGenMusielakOrlicz Φstar u volume := by
      refine ⟨hu_vol_meas, ?_⟩
      rw [eMusielakLuxemburgNorm_congr_ae hae_uw]
      exact (hw_mem.const_smul hΦstar_gen u.jointLuxemburgNorm).2
    refine ⟨hu_mem, ?_⟩
    rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae_uw,
      ← musielakLuxemburgNorm_def, musielakLuxemburgNorm_const_smul hΦstar_gen,
      Real.norm_of_nonneg hj_pos.le]
    have hj_le : u.jointLuxemburgNorm ≤ 2 * ‖u‖ := u.jointLuxemburgNorm_bounds.2
    calc u.jointLuxemburgNorm * musielakLuxemburgNorm Φstar (⇑w) volume
        ≤ (2 * ‖u‖) * (C + 1) :=
          mul_le_mul hj_le hw_norm_le (musielakLuxemburgNorm_nonneg _ _ _) (by positivity)
      _ = 2 * (C + 1) * ‖u‖ := by ring

/-- Continuous linear whole-space critical embedding operator
`W^{s, G_{x,y}}(ℝ^d) →L[ℝ] L^{\widehat{G}_x^*}(ℝ^d)` (`Theorem \ref{thm1}(1)`). -/
def criticalWholeSpaceEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))] :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →L[ℝ]
      MusielakOrliczSpace ℝ
        (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
        volume :=
  let hm := thm1_1_mem_and_norm h hs_hi hbf ha1
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hm.choose_spec.2 u).1.toMusielakOrliczSpace u
      map_add' := fun u v ↦ by
        apply MusielakOrliczSpace.ext
        have h_add : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
          simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_add u v
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
            (hm.choose_spec.2 (u + v)).1,
          h_add,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).1,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 v).1,
          MusielakOrliczSpace.coeFn_add
            ((hm.choose_spec.2 u).1.toMusielakOrliczSpace u)
            ((hm.choose_spec.2 v).1.toMusielakOrliczSpace v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
      map_smul' := fun c u ↦ by
        apply MusielakOrliczSpace.ext
        have h_sm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
          simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_smul c u
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
            (hm.choose_spec.2 (c • u)).1,
          h_sm,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).1,
          MusielakOrliczSpace.coeFn_smul c
            ((hm.choose_spec.2 u).1.toMusielakOrliczSpace u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, h3] }
    hm.choose fun u ↦ by
      change ‖(hm.choose_spec.2 u).1.toMusielakOrliczSpace u‖ ≤ hm.choose * ‖u‖
      rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
      exact (hm.choose_spec.2 u).2

theorem coeFn_criticalWholeSpaceEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :
    (criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
    ((thm1_1_mem_and_norm h hs_hi hbf ha1).choose_spec.2 u).1

/-- `Theorem \ref{thm1}(1)` (`main.tex:316-318`, proved at `main.tex:738-776`): the whole-space
critical embedding `W^{s, G_{x,y}}(ℝ^d) ↪ L^{\widehat{G}_x^*}(ℝ^d)` is continuous and injective. -/
theorem thm1_1_continuous_embedding {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))] :
    ∃ C : ℝ, 0 < C ∧
      Function.Injective (criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1) ∧
      ∀ u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
        ‖criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 u‖ ≤ C * ‖u‖ ∧
        (criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 u :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u := by
  let hm := thm1_1_mem_and_norm h hs_hi hbf ha1
  let T := criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1
  refine ⟨hm.choose, hm.choose_spec.1, ?_, fun u ↦ ⟨?_,
    coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 u⟩⟩
  · intro u v huv
    apply FractionalMusielakSobolev.ext
    have hae_vol : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑v := by
      have h1 := coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 u
      have h2 := coeFn_criticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 v
      have h3 : (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] T v := by rw [huv]
      exact h1.symm.trans (h3.trans h2)
    simpa [Measure.restrict_univ] using hae_vol
  · change ‖(hm.choose_spec.2 u).1.toMusielakOrliczSpace u‖ ≤ hm.choose * ‖u‖
    rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
    exact (hm.choose_spec.2 u).2

/-! ### 3. `Theorem \ref{thm1}(2)`: subcritical whole-space continuous embedding -/

/-- General whole-space domination helper: when `A x t ≤ K * (\widehat{G}_x t + \widehat{G}_x^* t)`
pointwise on `ℝ^d`, `W^{s, G}(ℝ^d)` embeds continuously into `L^A(ℝ^d)` (reused in both
`Theorem \ref{thm1}(2)` and `Theorem \ref{compact}`). -/
theorem wholeSpace_mem_and_norm_of_pointwise_dom {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β K : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hA : IsGenNFunction A) (hK : 0 < K)
    (hdom : ∀ x t, A x t ≤ K * (diagTrace (twoPointNFunctionOfDensity a) x t +
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))] :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
        Integrable (fun x ↦ A x ‖u x‖) volume ∧
        MemGenMusielakOrlicz A u volume ∧
        musielakLuxemburgNorm A u volume ≤ C_A * ‖u‖ := by
  obtain ⟨C_star, hC_star_pos, hC_star⟩ := thm1_claim_unit_sphere_sup_lt_top h hs_hi hbf ha1
  let G := twoPointNFunctionOfDensity a
  let Φstar := fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  let _hA_fact : Fact (IsGenNFunction A) := ⟨hA⟩
  have hint_A_of : ∀ w : FractionalMusielakSobolev d s G Set.univ,
      w.jointLuxemburgNorm ≤ 1 →
      Integrable (fun x ↦ A x ‖w x‖) volume ∧
      musielakIntegral A w volume ≤ K * (1 + C_star) := fun w hw_le1 ↦ by
    obtain ⟨hw_star_int, hw_star_le⟩ := hC_star w hw_le1
    have hw_diag_int_r := integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
      h.hasUniformScalingBounds_univ.diagTrace_univ
      (MusielakOrliczSpace.memGenMusielakOrlicz w.toMusielakOrlicz)
    have hw_diag_int : Integrable (fun x ↦ diagTrace G x ‖w x‖) volume := by
      simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using hw_diag_int_r
    have hw_diag_le1 : musielakIntegral (diagTrace G) w volume ≤ 1 := by
      have hρ_le1 : w.jointModular ≤ 1 := by
        have hup := w.jointModular_le_simonenkoUpper_jointLuxemburgNorm h.hg_pos h.hg_le
          h.hasUniformScalingBounds_univ
        rw [simonenkoUpper_of_le_one h.hg_pos h.hg_le w.jointLuxemburgNorm_nonneg hw_le1] at hup
        exact hup.trans (Real.rpow_le_one w.jointLuxemburgNorm_nonneg hw_le1 h.hg_pos.le)
      have h1 : musielakIntegral (diagTrace G) w (volume.restrict Set.univ) ≤ w.jointModular := by
        rw [FractionalMusielakSobolev.jointModular_def]
        exact le_add_of_nonneg_right
          (fracGagliardoIntegral_nonneg s h.isGenNFunction_univ _ _)
      simpa [musielakIntegral_def, Measure.restrict_univ] using h1.trans hρ_le1
    have hw_vol_meas : AEStronglyMeasurable (⇑w) volume := by
      simpa [Measure.restrict_univ] using w.aestronglyMeasurable
    have hmaj_int : Integrable (fun x ↦ K * (diagTrace G x ‖w x‖ + Φstar x ‖w x‖)) volume :=
      (hw_diag_int.add hw_star_int).const_mul K
    have hint_A : Integrable (fun x ↦ A x ‖w x‖) volume := by
      refine hmaj_int.mono (hA.aestronglyMeasurable_comp hw_vol_meas.norm)
        (Eventually.of_forall fun x ↦ ?_)
      have h0 : 0 ≤ A x ‖w x‖ := (hA.isNFunction x).nonneg _
      have h1 := hdom x ‖w x‖
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h1)]
      exact h1
    refine ⟨hint_A, ?_⟩
    rw [musielakIntegral_def]
    calc ∫ x, A x ‖w x‖ ∂volume
        ≤ ∫ x, K * (diagTrace G x ‖w x‖ + Φstar x ‖w x‖) ∂volume :=
          integral_mono hint_A hmaj_int fun x ↦ hdom x ‖w x‖
      _ = K * (musielakIntegral (diagTrace G) w volume + musielakIntegral Φstar w volume) := by
          rw [integral_const_mul, integral_add hw_diag_int hw_star_int,
            musielakIntegral_def, musielakIntegral_def]
      _ ≤ K * (1 + C_star) :=
          mul_le_mul_of_nonneg_left (add_le_add hw_diag_le1 hw_star_le) hK.le
  refine ⟨2 * (K * (1 + C_star) + 1), by positivity, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    have hae0 : (⇑(0 : FractionalMusielakSobolev d s G Set.univ) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
      simpa [Measure.restrict_univ] using
        (FractionalMusielakSobolev.coeFn_zero (d := d) (s := s) (G := G) (Ω := Set.univ))
    have hint0 : Integrable (fun x ↦ A x ‖(0 : FractionalMusielakSobolev d s G Set.univ) x‖)
        volume := by
      refine (integrable_zero _ _ volume).congr ?_
      filter_upwards [hae0] with x hx
      rw [hx]
      simp [(hA.isNFunction x).map_zero]
    have hu0_meas : AEStronglyMeasurable
        (⇑(0 : FractionalMusielakSobolev d s G Set.univ)) volume := by
      simpa [Measure.restrict_univ] using
        (0 : FractionalMusielakSobolev d s G Set.univ).aestronglyMeasurable
    refine ⟨hint0, MemGenMusielakOrlicz.of_integrable hA hu0_meas hint0, ?_⟩
    rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae0,
      eMusielakLuxemburgNorm_zero hA, ENNReal.toReal_zero, norm_zero, mul_zero]
  · have hj_pos : 0 < u.jointLuxemburgNorm :=
      lt_of_le_of_ne u.jointLuxemburgNorm_nonneg
        (Ne.symm (u.jointLuxemburgNorm_eq_zero_iff.not.2 hu))
    let w := (u.jointLuxemburgNorm)⁻¹ • u
    have hw_jnorm : w.jointLuxemburgNorm ≤ 1 := by
      dsimp only [w]
      rw [FractionalMusielakSobolev.jointLuxemburgNorm_smul, abs_inv, abs_of_pos hj_pos,
        inv_mul_cancel₀ hj_pos.ne']
    obtain ⟨hw_int, hw_le⟩ := hint_A_of w hw_jnorm
    have hw_vol_meas : AEStronglyMeasurable (⇑w) volume := by
      simpa [Measure.restrict_univ] using w.aestronglyMeasurable
    have hw_mem : MemGenMusielakOrlicz A w volume :=
      MemGenMusielakOrlicz.of_integrable hA hw_vol_meas hw_int
    let w_orlicz : MusielakOrliczSpace ℝ A volume := hw_mem.toMusielakOrliczSpace w
    have hw_coe : (w_orlicz : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑w :=
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hw_mem
    have hw_int_orlicz : Integrable (fun x ↦ A x ‖w_orlicz x‖) volume :=
      hw_int.congr (hw_coe.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    have hw_norm_le : musielakLuxemburgNorm A w volume ≤ K * (1 + C_star) + 1 := by
      rw [← MusielakOrliczSpace.norm_toMusielakOrliczSpace hw_mem]
      exact (lem3 w_orlicz hw_int_orlicz).trans
        (add_le_add ((musielakIntegral_congr_ae hw_coe).trans_le hw_le) le_rfl)
    have hae_uw : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        u.jointLuxemburgNorm • ⇑w := by
      have hsm : (⇑w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          (u.jointLuxemburgNorm)⁻¹ • ⇑u :=
        (FractionalMusielakSobolev.coeFn_smul (u.jointLuxemburgNorm)⁻¹ u).filter_mono
          (by rw [Measure.restrict_univ])
      filter_upwards [hsm] with x hx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [hx, mul_inv_cancel_left₀ hj_pos.ne']
    have hu_vol_meas : AEStronglyMeasurable (⇑u) volume := by
      simpa [Measure.restrict_univ] using u.aestronglyMeasurable
    have hu_mem : MemGenMusielakOrlicz A u volume := by
      refine ⟨hu_vol_meas, ?_⟩
      rw [eMusielakLuxemburgNorm_congr_ae hae_uw]
      exact (hw_mem.const_smul hA u.jointLuxemburgNorm).2
    have hu_star_mem := ((thm1_1_mem_and_norm h hs_hi hbf ha1).choose_spec.2 u).1
    have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
      h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
    have hu_star_int := integrable_of_memGenMusielakOrlicz (isGenNFunction_fracConjugate_univ h
      hs_hi) hsc_star hu_star_mem
    have hu_diag_int : Integrable (fun x ↦ diagTrace G x ‖u x‖) volume := by
      simpa [Measure.restrict_univ, FractionalMusielakSobolev.coeFn_def] using
        integrable_of_memGenMusielakOrlicz h.isGenNFunction_univ.diagTrace
          h.hasUniformScalingBounds_univ.diagTrace_univ
          (MusielakOrliczSpace.memGenMusielakOrlicz u.toMusielakOrlicz)
    have hu_int : Integrable (fun x ↦ A x ‖u x‖) volume := by
      have hmaj : Integrable (fun x ↦ K * (diagTrace G x ‖u x‖ + Φstar x ‖u x‖)) volume :=
        (hu_diag_int.add hu_star_int).const_mul K
      refine hmaj.mono (hA.aestronglyMeasurable_comp hu_vol_meas.norm)
        (Eventually.of_forall fun x ↦ ?_)
      have h0 : 0 ≤ A x ‖u x‖ := (hA.isNFunction x).nonneg _
      have h1 : A x ‖u x‖ ≤ K * (diagTrace G x ‖u x‖ + Φstar x ‖u x‖) := hdom x ‖u x‖
      change |A x ‖u x‖| ≤ |K * (diagTrace G x ‖u x‖ + Φstar x ‖u x‖)|
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
      exact h1
    refine ⟨hu_int, hu_mem, ?_⟩
    rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae_uw,
      ← musielakLuxemburgNorm_def, musielakLuxemburgNorm_const_smul hA,
      Real.norm_of_nonneg hj_pos.le]
    calc u.jointLuxemburgNorm * musielakLuxemburgNorm A (⇑w) volume
        ≤ (2 * ‖u‖) * (K * (1 + C_star) + 1) :=
          mul_le_mul u.jointLuxemburgNorm_bounds.2 hw_norm_le
            (musielakLuxemburgNorm_nonneg _ _ _) (by positivity)
      _ = 2 * (K * (1 + C_star) + 1) * ‖u‖ := by ring

private lemma isGenNFunction_of_assumesCA {d : ℕ}
    {a_dens : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A : ℝ}
    (hca : AssumesCA Set.univ a_dens ℓ_A m_A) :
    IsGenNFunction (genNFunctionOfDensity a_dens) :=
  (isGenNFunctionDensity_iff.2 ⟨hca.2.2.1, fun x ↦
    ⟨(hca.2.2.2 x (mem_univ x)).1, (hca.2.2.2 x (mem_univ x)).2.1⟩⟩).isGenNFunction

/-- Continuous linear whole-space subcritical embedding operator
`W^{s, G_{x,y}}(ℝ^d) →L[ℝ] L^{\widehat{A}_x}(ℝ^d)` (`Theorem \ref{thm1}(2)`). -/
def subcriticalWholeSpaceEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity a_A) volume := by
  have hA := isGenNFunction_of_assumesCA hca
  have hscA := hasScalingBounds_of_assumesCA hca
  have hΦstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hbG := (uniformUnitBoundsOn_univ_of_assumesBf hbf).diagTrace_univ
  have hdom := exists_le_mul_add_of_essentialSlowGrowthOn hA (zero_lt_one.trans hca.1) hca.2.1
    hscA hbf_A h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le
    h.hasUniformScalingBounds_univ.diagTrace_univ hbG
    (fun x _ t ↦ (hΦstar.isNFunction x).nonneg t) hsg hzero.uniformBoundedAtZeroOn
  let hm := wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hA hdom.choose_spec.1
    (fun x t ↦ hdom.choose_spec.2 x (mem_univ x) t)
  exact LinearMap.mkContinuous
    { toFun := fun u ↦ (hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u
      map_add' := fun u v ↦ by
        apply MusielakOrliczSpace.ext
        have h_add : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
          simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_add u v
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
            (hm.choose_spec.2 (u + v)).2.1,
          h_add,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 v).2.1,
          MusielakOrliczSpace.coeFn_add
            ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)
            ((hm.choose_spec.2 v).2.1.toMusielakOrliczSpace v)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
      map_smul' := fun c u ↦ by
        apply MusielakOrliczSpace.ext
        have h_sm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
          simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_smul c u
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
            (hm.choose_spec.2 (c • u)).2.1,
          h_sm,
          MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
          MusielakOrliczSpace.coeFn_smul c
            ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, h3] }
    hm.choose fun u ↦ by
      change ‖(hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u‖ ≤ hm.choose * ‖u‖
      rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
      exact (hm.choose_spec.2 u).2.2

theorem coeFn_subcriticalWholeSpaceEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))]
    (u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ) :
    (subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u := by
  have hA := isGenNFunction_of_assumesCA hca
  have hscA := hasScalingBounds_of_assumesCA hca
  have hΦstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hbG := (uniformUnitBoundsOn_univ_of_assumesBf hbf).diagTrace_univ
  have hdom := exists_le_mul_add_of_essentialSlowGrowthOn hA (zero_lt_one.trans hca.1) hca.2.1
    hscA hbf_A h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le
    h.hasUniformScalingBounds_univ.diagTrace_univ hbG
    (fun x _ t ↦ (hΦstar.isNFunction x).nonneg t) hsg hzero.uniformBoundedAtZeroOn
  exact MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
    ((wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hA hdom.choose_spec.1
      (fun x t ↦ hdom.choose_spec.2 x (mem_univ x) t)).choose_spec.2 u).2.1

/-- `Theorem \ref{thm1}(2)` (`main.tex:319-330`, proved at `main.tex:777-805`): under
`(\mathcal{B}_f)`, `\eqref{cA}`, `\eqref{2eq60}` (`\widehat{A}_x ≺≺ \widehat{G}_x^*`), and
`\eqref{mla1b}` (`\lim_{|t|→0} \widehat{A}_x(t) / \widehat{G}_x(t) = 0` uniformly), the embedding
`W^{s, G_{x,y}}(ℝ^d) ↪ L^{\widehat{A}_x}(ℝ^d)` is continuous and injective. -/
theorem thm1_2_continuous_embedding {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    {a_A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A CA₁ CA₂ : ℝ}
    (hca : AssumesCA Set.univ a_A ℓ_A m_A)
    (hbf_A : UniformUnitBoundsOn Set.univ (genNFunctionOfDensity a_A) CA₁ CA₂)
    (hsg : EssentialSlowGrowthOn Set.univ (genNFunctionOfDensity a_A) fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
    (hzero : UniformVanishAtZeroOn Set.univ (genNFunctionOfDensity a_A)
      (diagTrace (twoPointNFunctionOfDensity a)))
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity a_A))] :
    Function.Injective (subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero) ∧
      ∀ u : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ,
        (subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u := by
  let T := subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero
  refine ⟨?_, fun u ↦ coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u⟩
  intro u v huv
  apply FractionalMusielakSobolev.ext
  have hae_vol : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑v := by
    have h1 := coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero u
    have h2 := coeFn_subcriticalWholeSpaceEmbeddingCLM h hs_hi hbf ha1 hca hbf_A hsg hzero v
    have h3 : (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] T v := by rw [huv]
    exact h1.symm.trans (h3.trans h2)
  simpa [Measure.restrict_univ] using hae_vol

end
end
end Papers.arxiv_2302_09073
