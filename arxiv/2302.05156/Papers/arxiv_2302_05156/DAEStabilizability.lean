module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.DAEControllability
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence

/-!
# Algebraic Characterizations of Stabilizability for Descriptor Systems

This module proves Proposition 2.2 (`Prop:Stab`) of `arXiv:2302.05156v1` (Ilchmann, Kirchhoff,
and Schaller, *Port-Hamiltonian descriptor systems are relative generically controllable and
stabilizable*), establishing closed-right-half-plane Hautus rank equivalences over `[RCLike 𝕜]` for
complete, strong, and behavioural stabilizability of linear differential-algebraic systems.

## Main declarations

* `Papers.arxiv_2302_05156.isCompletelyStabilizable_iff_rank`: rank criterion for complete
  stabilizability (`rk [E, B] = rk [E, A, B]` and `∀ λ ∈ cl(ℂ_+), rk [λ E - A, B] = rk [E, A, B]`).
* `Papers.arxiv_2302_05156.isStronglyStabilizable_iff_rank`,
  `Papers.arxiv_2302_05156.isStronglyStabilizable_iff_exists_rank`: rank criteria for strong
  stabilizability (`rk [E, A Z, B] = rk [E, A, B]` on `ker E` and closed-right-half-plane Hautus).
* `Papers.arxiv_2302_05156.isBehaviourallyStabilizable_iff_rank`: rank criterion for behavioural
  stabilizability (`∀ λ ∈ cl(ℂ_+), rk_ℂ [λ E - A, B] = rk_{𝕜(x)} [x E - A, B]`).

## Source correspondence

* Subsection 2.2 (`Prop:Stab`)

## Formalization Notes

* Line 460 of the source TeX writes `x^0 ∈ ℝ^n` for complete stabilizability despite stating
  `𝕜 ∈ {ℝ, ℂ}`; `Defs.lean` and this module treat `[RCLike 𝕜]` uniformly (`x^0 ∈ 𝕜^n`).
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix MeasureTheory Filter Topology
open scoped ENNReal

/-! ### 1. Asymptotic Tail Essential Supremum and Pointwise Limits -/

section TailLimits

private lemma tendsto_comp_atTop_zero_of_tendsto_eLpNorm {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : ℝ → F} (hf_cont : Continuous (fun t ↦ L (f t)))
    (hf_lim : Tendsto (fun t : ℝ ↦ eLpNorm f ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ L (f t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (‖L‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hev := hf_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [dist_zero_right]
  have hlt : eLpNorm f ⊤ (volume.restrict (Set.Ici t)) < ENNReal.ofReal δ := hT t ht
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici t)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (hlt.trans ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ici t)), ‖f s‖ₑ < ENNReal.ofReal δ := by
    rw [eLpNorm_exponent_top hf_meas] at hlt
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Ici t))] with s hs
    exact hs.trans_lt hlt
  suffices hle : ‖L (f t)‖ ≤ ε / 2 by linarith
  by_contra! hgt
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp
    (hf_cont.norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt))
  have hsub : Set.Ioo t (t + η) ⊆ { s | ¬ (‖f s‖ₑ < ENNReal.ofReal δ) } := by
    intro s hs hsn
    have hs_dist : dist s t < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2]
    have hLgt : ε / 2 < ‖L (f s)‖ := hη hs_dist
    have hfs : ‖f s‖ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (by simpa using hsn)
    have hLle : ‖L (f s)‖ ≤ (‖L‖ + 1) * δ := by
      calc ‖L (f s)‖ ≤ ‖L‖ * ‖f s‖ := L.le_opNorm (f s)
        _ ≤ (‖L‖ + 1) * ‖f s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (‖L‖ + 1) * δ := mul_le_mul_of_nonneg_left hfs.le (by positivity)
    have hmul : (‖L‖ + 1) * δ = ε / 2 := by
      dsimp only [δ]; field_simp [show ‖L‖ + 1 ≠ 0 by positivity]
    linarith
  have hvol0 : volume.restrict (Set.Ici t) (Set.Ioo t (t + η)) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  have hvol_eq : volume.restrict (Set.Ici t) (Set.Ioo t (t + η)) = ENNReal.ofReal η := by
    have hsub_oo : Set.Ioo t (t + η) ∩ Set.Ici t = Set.Ioo t (t + η) :=
      Set.inter_eq_left.mpr (fun _ hs ↦ hs.1.le)
    rw [Measure.restrict_apply measurableSet_Ioo, hsub_oo, Real.volume_Ioo, add_sub_cancel_left]
  rw [hvol_eq] at hvol0
  exact (ENNReal.ofReal_pos.mpr hη_pos).ne' hvol0

private lemma tendsto_eLpNorm_comp_clm_atTop_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : ℝ → F}
    (hf_lim : Tendsto (fun t : ℝ ↦ eLpNorm f ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun s ↦ L (f s)) ⊤ (volume.restrict (Set.Ici t)))
      atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ h ↦ absurd h (not_lt.mpr bot_le), fun ε hε ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
      calc ENNReal.ofReal (ε.toReal / 2)
          < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr
              (half_lt_self (ENNReal.toReal_pos hε.ne' htop))
        _ = ε := ENNReal.ofReal_toReal htop
  let δ : ℝ := R / (‖L‖ + 1)
  have hδ : 0 < δ := div_pos hR_pos (by positivity)
  filter_upwards [hf_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with t ht
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici t)) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ht.trans ENNReal.ofReal_lt_top).ne
  have hLf_meas : AEStronglyMeasurable (fun s ↦ L (f s)) (volume.restrict (Set.Ici t)) :=
    L.continuous.comp_aestronglyMeasurable hf_meas
  rw [eLpNorm_exponent_top hLf_meas]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound ?_).trans_lt hR_lt
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Ici t))] with s hs
  have hs_lt : ‖f s‖ₑ < ENNReal.ofReal δ :=
    hs.trans_lt (by rwa [← eLpNorm_exponent_top hf_meas])
  have hfs : ‖f s‖ ≤ δ := ((ENNReal.ofReal_lt_ofReal_iff hδ).mp (by simpa using hs_lt)).le
  have hLle : ‖L (f s)‖ ≤ R := by
    calc ‖L (f s)‖ ≤ ‖L‖ * ‖f s‖ := L.le_opNorm (f s)
      _ ≤ (‖L‖ + 1) * ‖f s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (‖L‖ + 1) * δ := mul_le_mul_of_nonneg_left hfs (by positivity)
      _ = R := by dsimp only [δ]; field_simp [show ‖L‖ + 1 ≠ 0 by positivity]
  simpa using ENNReal.ofReal_le_ofReal hLle

private lemma tendsto_eLpNorm_atTop_zero_of_tendsto_zero {F : Type*}
    [NormedAddCommGroup F] {f : ℝ → F} (hf_cont : Continuous f)
    (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ eLpNorm f ⊤ (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ h ↦ absurd h (not_lt.mpr bot_le), fun ε hε ↦ ?_⟩
  obtain ⟨R, hR_pos, hR_lt⟩ : ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal R < ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop), ?_⟩
      calc ENNReal.ofReal (ε.toReal / 2)
          < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).mpr
              (half_lt_self (ENNReal.toReal_pos hε.ne' htop))
        _ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf_lim R hR_pos
  filter_upwards [eventually_ge_atTop T] with t ht
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ici t)) :=
    hf_cont.aestronglyMeasurable
  rw [eLpNorm_exponent_top hf_meas]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound ?_).trans_lt hR_lt
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hs' : T ≤ s := le_trans ht (Set.mem_Ici.mp hs)
  have hfs : ‖f s‖ ≤ R := by simpa [dist_zero_right] using (hT s hs').le
  simpa using ENNReal.ofReal_le_ofReal hfs

private lemma dotProduct_mulVec_init_eq_zero_of_tendsto_zero {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜} {z : ℂ}
    (hz : z ∈ closedRightHalfPlane) {w : Fin ℓ → ℂ}
    (hw : (daePencilComplex E A B z)ᵀ *ᵥ w = 0)
    {xu : (ℝ → Fin n → 𝕜) × (ℝ → Fin m → 𝕜)} (hxu : xu ∈ daeBehavior E A B)
    (hlim : Tendsto (fun t : ℝ ↦ E *ᵥ xu.1 t) atTop (𝓝 0)) :
    w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 ((E *ᵥ xu.1 0) i)) = 0 := by
  let _ : Module ℝ ℂ := NormedSpace.complexToReal.toModule
  let Lc : (Fin ℓ → 𝕜) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 (y i))
      map_add' := fun _ _ ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        change w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 (r • y i)) = (r : ℂ) * _
        simp [dotProduct, Algebra.smul_def, Finset.mul_sum, mul_left_comm] }
  have hLc_lim : Tendsto (fun t : ℝ ↦ Lc (E *ᵥ xu.1 t)) atTop (𝓝 0) := by
    have h0 : Lc 0 = 0 := Lc.map_zero
    have ht : Tendsto (fun t : ℝ ↦ Lc (E *ᵥ xu.1 t)) atTop (𝓝 (Lc 0)) :=
      Lc.continuous.continuousAt.tendsto.comp hlim
    rwa [h0] at ht
  by_contra hc
  have hc_pos : 0 < ‖Lc (E *ᵥ xu.1 0)‖ := norm_pos_iff.mpr hc
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hLc_lim ‖Lc (E *ᵥ xu.1 0)‖ hc_pos
  let t : ℝ := max T 0
  have htT : T ≤ t := le_max_left T 0
  have ht0 : 0 ≤ t := le_max_right T 0
  have hexp : Lc (E *ᵥ xu.1 t) = Complex.exp (z * t) * Lc (E *ᵥ xu.1 0) :=
    daePencilComplex_dotProduct_mulVec_eq_exp_mul hw hxu t
  have hre : 0 ≤ (z * (t : ℂ)).re := by
    simpa [Complex.mul_re] using mul_nonneg (mem_closedRightHalfPlane_iff.mp hz) ht0
  have hnorm_exp : 1 ≤ ‖Complex.exp (z * (t : ℂ))‖ := by
    rw [Complex.norm_exp]; exact Real.one_le_exp hre
  have hlt := hT t htT
  rw [dist_zero_right, hexp, norm_mul] at hlt
  nlinarith [mul_le_mul_of_nonneg_right hnorm_exp hc_pos.le]

end TailLimits

/-! ### 2. Realification, PBH Stabilizability, Kalman Decomposition, and Smooth Tail Control -/

section ODEStabilizability

private lemma isRealPBHStabilizable_of_complex {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (K : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix (Fin r) (Fin p) 𝕜)
    (hpbh : ∀ z ∈ closedRightHalfPlane, (daePencilComplex 1 K G z).rank = r) :
    let d := Module.finrank ℝ (Fin r → 𝕜)
    let q := Module.finrank ℝ (Fin p → 𝕜)
    let K_ℝ : Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toMatrix (Module.finBasis ℝ (Fin r → 𝕜)) (Module.finBasis ℝ (Fin r → 𝕜))
        (K.mulVecLin.restrictScalars ℝ)
    let G_ℝ : Matrix (Fin d) (Fin q) ℝ :=
      LinearMap.toMatrix (Module.finBasis ℝ (Fin p → 𝕜)) (Module.finBasis ℝ (Fin r → 𝕜))
        (G.mulVecLin.restrictScalars ℝ)
    ∀ (μ : ℂ) (w : Fin d → ℂ), w ≠ 0 →
      (K_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w →
      (G_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = 0 → μ.re < 0 := by
  intro d q K_ℝ G_ℝ μ w hw0 hwK hwG
  let eX := (Module.finBasis ℝ (Fin r → 𝕜)).equivFun.toContinuousLinearEquiv
  let eU := (Module.finBasis ℝ (Fin p → 𝕜)).equivFun.toContinuousLinearEquiv
  by_contra! hre
  have hK_inter (y : Fin r → 𝕜) : K_ℝ *ᵥ eX y = eX (K *ᵥ y) := by
    simpa [eX, K_ℝ] using LinearMap.toMatrix_mulVec_repr (Module.finBasis ℝ (Fin r → 𝕜))
      (Module.finBasis ℝ (Fin r → 𝕜)) (K.mulVecLin.restrictScalars ℝ) y
  have hG_inter (v : Fin p → 𝕜) : G_ℝ *ᵥ eU v = eX (G *ᵥ v) := by
    simpa [eX, eU, G_ℝ] using LinearMap.toMatrix_mulVec_repr (Module.finBasis ℝ (Fin p → 𝕜))
      (Module.finBasis ℝ (Fin r → 𝕜)) (G.mulVecLin.restrictScalars ℝ) v
  let _ : Module ℝ ℂ := NormedSpace.complexToReal.toModule
  let φ : (Fin r → 𝕜) →ₗ[ℝ] ℂ :=
    { toFun := fun y ↦ w ⬝ᵥ (fun i ↦ (eX y i : ℂ))
      map_add' := fun y₁ y₂ ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ by
        simp [dotProduct, mul_left_comm, Finset.mul_sum] }
  have hφ_ne : ∃ y₀ : Fin r → 𝕜, φ y₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
    refine ⟨eX.symm (Pi.single i₀ 1), ?_⟩
    change w ⬝ᵥ (fun i ↦ ((eX (eX.symm (Pi.single i₀ 1))) i : ℂ)) ≠ 0
    rw [eX.apply_symm_apply, dotProduct, Finset.sum_eq_single i₀]
    · simpa using hi₀
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  have hφK (y : Fin r → 𝕜) : φ (K *ᵥ y) = μ * φ y := by
    change w ⬝ᵥ (fun i ↦ ((eX (K *ᵥ y)) i : ℂ)) = μ * _
    simp_rw [← hK_inter y]
    have hmap : (fun i ↦ ((K_ℝ *ᵥ eX y) i : ℂ)) =
        (K_ℝ.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (eX y j : ℂ)) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hmap, dotProduct_mulVec, ← mulVec_transpose, ← Matrix.transpose_map, hwK, smul_dotProduct,
      smul_eq_mul]
    rfl
  have hφG (v : Fin p → 𝕜) : φ (G *ᵥ v) = 0 := by
    change w ⬝ᵥ (fun i ↦ ((eX (G *ᵥ v)) i : ℂ)) = 0
    simp_rw [← hG_inter v]
    have hmap : (fun i ↦ ((G_ℝ *ᵥ eU v) i : ℂ)) =
        (G_ℝ.map (algebraMap ℝ ℂ)) *ᵥ (fun j ↦ (eU v j : ℂ)) := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hmap, dotProduct_mulVec, ← mulVec_transpose, ← Matrix.transpose_map, hwG, zero_dotProduct]
  have hcheck (z : ℂ) (hz : z ∈ closedRightHalfPlane) (ψ : (Fin r → 𝕜) → ℂ)
      (hadd : ∀ a b, ψ (a + b) = ψ a + ψ b)
      (hsmul : ∀ c : 𝕜, ∀ a, ψ (c • a) = rclikeToComplex 𝕜 c * ψ a)
      (hψK : ∀ y, ψ (K *ᵥ y) = z * ψ y) (hψG : ∀ v, ψ (G *ᵥ v) = 0)
      (hψ_ne : ∃ y₀, ψ y₀ ≠ 0) : False := by
    let u : Fin r → ℂ := fun i ↦ ψ (Pi.single i 1)
    have hsum_ψ (y : Fin r → 𝕜) : ψ y = ∑ i : Fin r, rclikeToComplex 𝕜 (y i) * u i := by
      have hy : y = ∑ i : Fin r, y i • Pi.single i 1 := by ext k; simp [Pi.single_apply]
      have h_lin (s : Finset (Fin r)) (f : Fin r → Fin r → 𝕜) :
          ψ (∑ i ∈ s, f i) = ∑ i ∈ s, ψ (f i) := by
        induction s using Finset.induction_on with
        | empty =>
          have h0 := hsmul 0 0; rw [zero_smul, map_zero, zero_mul] at h0; exact h0
        | @insert i s his ih =>
          rw [Finset.sum_insert his, Finset.sum_insert his, hadd, ih]
      calc ψ y = ψ (∑ i : Fin r, y i • Pi.single i 1) := congrArg ψ hy
        _ = ∑ i : Fin r, ψ (y i • Pi.single i 1) :=
            h_lin Finset.univ (fun i ↦ y i • Pi.single i 1)
        _ = ∑ i : Fin r, rclikeToComplex 𝕜 (y i) * u i :=
            Finset.sum_congr rfl fun i _ ↦ hsmul (y i) (Pi.single i 1)
    have hu0 : u ≠ 0 := by
      obtain ⟨y₀, hy₀⟩ := hψ_ne
      intro hu; apply hy₀; rw [hsum_ψ y₀]; simp [hu]
    have huK : (K.map (rclikeToComplex 𝕜))ᵀ *ᵥ u = z • u := by
      ext j
      have heq := hψK (Pi.single j 1)
      rw [hsum_ψ (K *ᵥ Pi.single j 1)] at heq
      have hK_col : ∀ i, (K *ᵥ Pi.single j 1) i = K i j := fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [hK_col] at heq
      simpa [Matrix.mulVec, dotProduct, mul_comm z] using heq
    have huG : (G.map (rclikeToComplex 𝕜))ᵀ *ᵥ u = 0 := by
      ext j
      have heq := hψG (Pi.single j 1)
      rw [hsum_ψ (G *ᵥ Pi.single j 1)] at heq
      have hG_col : ∀ i, (G *ᵥ Pi.single j 1) i = G i j := fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [hG_col] at heq
      simpa [Matrix.mulVec, dotProduct] using heq
    exact (daePencilComplex_one_rank_eq_iff K G z).mp (hpbh z hz) u hu0 huK huG
  by_cases hI0 : (RCLike.I : 𝕜) = 0
  · have h_real (c : 𝕜) : c = (RCLike.re c : ℝ) • (1 : 𝕜) ∧ RCLike.im c = 0 := by
      have hc : (RCLike.re c : 𝕜) = c := by
        have h := RCLike.re_add_im c
        rwa [hI0, mul_zero, add_zero] at h
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← hc]
        simp [Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
      · conv_lhs => rw [← hc]
        exact RCLike.ofReal_im _
    refine hcheck μ (mem_closedRightHalfPlane_iff.mpr hre) φ (fun a b ↦ φ.map_add a b)
      (fun c a ↦ ?_) hφK hφG hφ_ne
    obtain ⟨hc1, hc2⟩ := h_real c
    conv_lhs => rw [hc1, smul_assoc, one_smul, φ.map_smul]
    simp [rclikeToComplex_def, hc2, Complex.real_smul, Complex.ext_iff]
  · have hI : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI0
    let ψp : (Fin r → 𝕜) → ℂ := fun y ↦ φ y - Complex.I * φ ((RCLike.I : 𝕜) • y)
    let ψm : (Fin r → 𝕜) → ℂ :=
      fun y ↦ starRingEnd ℂ (φ y + Complex.I * φ ((RCLike.I : 𝕜) • y))
    have hsmul_decompose (c : 𝕜) :
        c = (RCLike.re c : ℝ) • (1 : 𝕜) + (RCLike.im c : ℝ) • (RCLike.I : 𝕜) := by
      simp [Algebra.smul_def, RCLike.algebraMap_eq_ofReal]
    have hcy_fn (c : 𝕜) (y : Fin r → 𝕜) :
        c • y = (RCLike.re c : ℝ) • y + (RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • y) := by
      conv_lhs => rw [hsmul_decompose c]
      rw [add_smul, smul_assoc, one_smul, smul_assoc]
    have hIcy_fn (c : 𝕜) (y : Fin r → 𝕜) : (RCLike.I : 𝕜) • (c • y) =
        (RCLike.re c : ℝ) • ((RCLike.I : 𝕜) • y) + (-RCLike.im c : ℝ) • y := by
      have hIsmul : (RCLike.I : 𝕜) • ((RCLike.im c : ℝ) • ((RCLike.I : 𝕜) • y)) =
          (-RCLike.im c : ℝ) • y := by
        rw [smul_comm (RCLike.I : 𝕜), smul_smul, hI, neg_one_smul, smul_neg, neg_smul]
      rw [hcy_fn c y, smul_add, smul_comm (RCLike.I : 𝕜) (RCLike.re c : ℝ) y, hIsmul]
    have hψp_smul (c : 𝕜) (y : Fin r → 𝕜) : ψp (c • y) = rclikeToComplex 𝕜 c * ψp y := by
      dsimp only [ψp]
      rw [hIcy_fn c y, hcy_fn c y, φ.map_add, φ.map_smul, φ.map_smul, φ.map_add, φ.map_smul,
        φ.map_smul]
      simp only [rclikeToComplex_def, Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    have hψm_smul (c : 𝕜) (y : Fin r → 𝕜) : ψm (c • y) = rclikeToComplex 𝕜 c * ψm y := by
      have hconj : φ (c • y) + Complex.I * φ ((RCLike.I : 𝕜) • (c • y)) =
          starRingEnd ℂ (rclikeToComplex 𝕜 c) *
            (φ y + Complex.I * φ ((RCLike.I : 𝕜) • y)) := by
        rw [hIcy_fn c y, hcy_fn c y, φ.map_add, φ.map_smul, φ.map_smul, φ.map_add, φ.map_smul,
          φ.map_smul]
        simp only [rclikeToComplex_def, Complex.real_smul]
        apply Complex.ext <;> simp <;> ring
      dsimp only [ψm]
      rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    obtain ⟨y₀, hy₀⟩ := hφ_ne
    by_cases hp : ψp y₀ ≠ 0
    · exact hcheck μ (mem_closedRightHalfPlane_iff.mpr hre) ψp
        (fun a b ↦ by dsimp only [ψp]; rw [φ.map_add, smul_add, φ.map_add]; ring)
        hψp_smul
        (fun y ↦ by dsimp only [ψp]; rw [hφK, ← mulVec_smul, hφK]; ring)
        (fun v ↦ by
          dsimp only [ψp]
          have h2 : φ ((RCLike.I : 𝕜) • (G *ᵥ v)) = 0 := by
            rw [← mulVec_smul]; exact hφG ((RCLike.I : 𝕜) • v)
          rw [hφG v, h2, mul_zero, sub_zero])
        ⟨y₀, hp⟩
    · have hm : ψm y₀ ≠ 0 := by
        intro hm0
        apply hy₀
        have hm' : φ y₀ + Complex.I * φ ((RCLike.I : 𝕜) • y₀) = 0 := by
          simpa [ψm] using congrArg (starRingEnd ℂ) hm0
        have hp' : φ y₀ - Complex.I * φ ((RCLike.I : 𝕜) • y₀) = 0 := not_not.mp hp
        linear_combination (hp' + hm') / 2
      exact hcheck (starRingEnd ℂ μ) (mem_closedRightHalfPlane_iff.mpr (by simpa using hre)) ψm
        (fun a b ↦ by
          dsimp only [ψm]
          simp only [φ.map_add, smul_add, mul_add, map_add]
          ring)
        hψm_smul
        (fun y ↦ by
          dsimp only [ψm]
          have h1 : φ (K *ᵥ y) + Complex.I * φ ((RCLike.I : 𝕜) • (K *ᵥ y)) =
              μ * (φ y + Complex.I * φ ((RCLike.I : 𝕜) • y)) := by
            rw [hφK, ← mulVec_smul, hφK]; ring
          rw [h1, map_mul])
        (fun v ↦ by
          dsimp only [ψm]
          have h2 : φ ((RCLike.I : 𝕜) • (G *ᵥ v)) = 0 := by
            rw [← mulVec_smul]; exact hφG ((RCLike.I : 𝕜) • v)
          rw [hφG v, h2, mul_zero, add_zero, map_zero])
        ⟨y₀, hm⟩

private lemma isHurwitzStable_fromBlocks_zero₂₁ {d₁ d₂ : ℕ}
    {M₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {M₂ : Matrix (Fin d₁) (Fin d₂) ℝ}
    {M₃ : Matrix (Fin d₂) (Fin d₂) ℝ} (h₁ : M₁.IsHurwitzStable) (h₃ : M₃.IsHurwitzStable) :
    (Matrix.fromBlocks M₁ M₂ 0 M₃).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z u hu0 hu
  rw [fromBlocks_map, fromBlocks_mulVec] at hu
  have hbot : (M₃.map (algebraMap ℝ ℂ)) *ᵥ (u ∘ Sum.inr) = z • (u ∘ Sum.inr) := by
    ext j; simpa [zero_mulVec] using congrFun hu (Sum.inr j)
  by_cases hu2 : u ∘ Sum.inr = 0
  · have hu1 : u ∘ Sum.inl ≠ 0 := by
      intro h1; apply hu0; ext (i | j)
      exacts [congrFun h1 i, congrFun hu2 j]
    have htop : (M₁.map (algebraMap ℝ ℂ)) *ᵥ (u ∘ Sum.inl) = z • (u ∘ Sum.inl) := by
      ext i
      have hi := congrFun hu (Sum.inl i)
      simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hu2, mulVec_zero, Pi.zero_apply, add_zero] at hi
      exact hi
    exact (Matrix.isHurwitzStable_iff_forall_eigenvector M₁).mp h₁ z _ hu1 htop
  · exact (Matrix.isHurwitzStable_iff_forall_eigenvector M₃).mp h₃ z _ hu2 hbot

private lemma submatrix_mul_submatrix_equiv {R : Type*} [Semiring R]
    {α β γ : Type*} [Fintype β] {σ : Type*} [Fintype σ]
    (A : Matrix α β R) (B : Matrix β γ R) (e : σ ≃ β)
    {ι κ : Type*} (r : ι → α) (c : κ → γ) :
    A.submatrix r e * B.submatrix e c = (A * B).submatrix r c := by
  ext i j
  exact e.sum_comp fun b ↦ A (r i) b * B b (c j)

private lemma submatrix_mulVec_comp_equiv {R : Type*} [Semiring R]
    {α β σ : Type*} [Fintype α] [Fintype σ]
    (A : Matrix β σ R) (v : σ → R) (e : α ≃ σ) {ι : Type*} (r : ι → β) :
    A.submatrix r e *ᵥ (v ∘ e) = (A *ᵥ v) ∘ r := by
  ext i
  exact e.sum_comp fun b ↦ A (r i) b * v b

private lemma isContinuousStabilizable_of_pbh {d q : ℕ}
    {K_ℝ : Matrix (Fin d) (Fin d) ℝ} {G_ℝ : Matrix (Fin d) (Fin q) ℝ}
    (hpbh : ∀ (μ : ℂ) (w : Fin d → ℂ), w ≠ 0 →
      (K_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = μ • w →
      (G_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = 0 → μ.re < 0) :
    Matrix.IsContinuousStabilizable K_ℝ G_ℝ := by
  let r := observabilityRank K_ℝᵀ G_ℝᵀ
  let e := kalmanBlockEquiv (by simpa using observabilityRank_le K_ℝᵀ G_ℝᵀ)
  obtain ⟨P, M₁, M₂, M₃, G₁, hPdet, hPMP, hGP⟩ :=
    exists_kalman_observable_decomposition K_ℝᵀ G_ℝᵀ
  have hPunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hPdet
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hP'P : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hM₁_hurw : M₁.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv0 hMv
    let vc : Fin (d - r) ⊕ Fin r → ℂ := Sum.elim v 0
    let w : Fin d → ℂ := (P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ (vc ∘ e.symm)
    have hPw : (P.map (algebraMap ℝ ℂ)) *ᵥ w = vc ∘ e.symm := by
      dsimp only [w]
      rw [mulVec_mulVec, ← Matrix.map_mul, hPP', Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hw0 : w ≠ 0 := by
      intro hw; apply hv0; ext i
      have hi := congrFun hPw (e (Sum.inl i))
      rw [hw, mulVec_zero, Pi.zero_apply, Function.comp_apply, e.symm_apply_apply] at hi
      exact hi.symm
    have hwK : (K_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
      have hvc_inl : vc ∘ Sum.inl = v := rfl
      have hvc_inr : vc ∘ Sum.inr = 0 := rfl
      have he1 : ((P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)).submatrix e e *ᵥ vc = z • vc := by
        rw [submatrix_map, hPMP, fromBlocks_map, fromBlocks_mulVec, hvc_inl, hvc_inr,
          Matrix.map_zero _ (map_zero _), zero_mulVec, mulVec_zero, mulVec_zero, add_zero,
          zero_add, hMv]
        ext (i | j) <;> simp [vc]
      have hsub : (P.map (algebraMap ℝ ℂ) *ᵥ (K_ℝᵀ.map (algebraMap ℝ ℂ) *ᵥ w)) ∘ e =
          z • vc := by
        ext x
        have hx := congrFun he1 x
        have hmap_prod : (P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ) =
            P.map (algebraMap ℝ ℂ) * K_ℝᵀ.map (algebraMap ℝ ℂ) * P⁻¹.map (algebraMap ℝ ℂ) := by
          simp only [Matrix.map_mul]
        calc (P.map (algebraMap ℝ ℂ) *ᵥ (K_ℝᵀ.map (algebraMap ℝ ℂ) *ᵥ w)) (e x)
            = ((P.map (algebraMap ℝ ℂ) * K_ℝᵀ.map (algebraMap ℝ ℂ) *
                P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ (vc ∘ e.symm)) (e x) := by
              simp only [w, mulVec_mulVec, Matrix.mul_assoc]
          _ = ∑ y, ((P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) (e x) y * vc (e.symm y) := by
              rw [hmap_prod]; rfl
          _ = ∑ k, ((P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) (e x) (e k) * vc k := by
              simpa using (e.sum_comp fun y ↦
                ((P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) (e x) y * vc (e.symm y)).symm
          _ = (((P * K_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)).submatrix e e *ᵥ vc) x := rfl
          _ = (z • vc) x := hx
      have hPKw : P.map (algebraMap ℝ ℂ) *ᵥ ((K_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w) =
          P.map (algebraMap ℝ ℂ) *ᵥ (z • w) := by
        rw [mulVec_smul, hPw]
        ext i
        simpa using congrFun hsub (e.symm i)
      have h1 := congrArg ((P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ ·) hPKw
      rw [mulVec_mulVec (K_ℝᵀ.map _ *ᵥ w), mulVec_mulVec (z • w), ← Matrix.map_mul, hP'P,
        Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, one_mulVec] at h1
      exact h1
    have hwG : (G_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
      have he1 : ((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)).submatrix id e *ᵥ vc = 0 := by
        rw [submatrix_map, hGP, fromCols_map, fromCols_mulVec]
        ext i; simp [vc, zero_mulVec]
      ext j
      have hj := congrFun he1 j
      have hmap_prod : (G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ) =
          G_ℝᵀ.map (algebraMap ℝ ℂ) * P⁻¹.map (algebraMap ℝ ℂ) := by
        simp only [Matrix.map_mul]
      calc ((G_ℝᵀ.map (algebraMap ℝ ℂ)) *ᵥ w) j
          = ((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ) *ᵥ (vc ∘ e.symm)) j := by
            rw [hmap_prod]; simp only [w, mulVec_mulVec]
        _ = ∑ y, ((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) j y * vc (e.symm y) := rfl
        _ = ∑ k, ((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) j (e k) * vc k := by
            simpa using (e.sum_comp fun y ↦
              ((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)) j y * vc (e.symm y)).symm
        _ = (((G_ℝᵀ * P⁻¹).map (algebraMap ℝ ℂ)).submatrix id e *ᵥ vc) j := rfl
        _ = 0 := hj
    exact hpbh z w hw0 hwK hwG
  have hobs : Matrix.IsObservable M₃ G₁ := by
    let B_M := Matrix.fromBlocks M₁ M₂ 0 M₃
    let B_G := Matrix.fromCols (0 : Matrix (Fin q) (Fin (d - r)) ℝ) G₁
    have hpow_mul (k : ℕ) : ∃ X : Matrix (Fin (d - r)) (Fin r) ℝ,
        B_G * B_M ^ k = Matrix.fromCols (0 : Matrix (Fin q) (Fin (d - r)) ℝ) (G₁ * M₃ ^ k) := by
      suffices hpow : ∀ m : ℕ, ∃ X : Matrix (Fin (d - r)) (Fin r) ℝ,
          B_M ^ m = Matrix.fromBlocks (M₁ ^ m) X 0 (M₃ ^ m) by
        obtain ⟨X, hX⟩ := hpow k
        refine ⟨X, ?_⟩
        rw [hX]; dsimp only [B_G]
        ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
      intro m; induction m with
      | zero =>
        refine ⟨0, ?_⟩; rw [pow_zero]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
      | succ m ih =>
        obtain ⟨X, hX⟩ := ih
        refine ⟨M₁ ^ m * M₂ + X * M₃, ?_⟩
        rw [pow_succ, hX]; dsimp only [B_M]
        rw [fromBlocks_multiply]; simp [pow_succ]
    have hU_dim : Module.finrank ℝ (unobservableSubmodule B_M B_G) = d - r := by
      have hdim_sub : Module.finrank ℝ (unobservableSubmodule K_ℝᵀ G_ℝᵀ) = d - r := by
        simpa [r] using finrank_unobservableSubmodule_eq_sub K_ℝᵀ G_ℝᵀ
      let eB : (Fin d → ℝ) ≃ₗ[ℝ] (Fin (d - r) ⊕ Fin r → ℝ) :=
        { toFun := fun f ↦ (P *ᵥ f) ∘ e
          map_add' := fun f g ↦ by ext i; simp [mulVec_add]
          map_smul' := fun c f ↦ by ext i; simp [mulVec_smul]
          invFun := fun f ↦ P⁻¹ *ᵥ (f ∘ e.symm)
          left_inv := fun f ↦ by
            change P⁻¹ *ᵥ (((P *ᵥ f) ∘ e) ∘ e.symm) = f
            have he : ((P *ᵥ f) ∘ e) ∘ e.symm = P *ᵥ f := by ext i; simp
            rw [he, mulVec_mulVec, hP'P, one_mulVec]
          right_inv := fun f ↦ by
            change ((P *ᵥ (P⁻¹ *ᵥ (f ∘ e.symm))) ∘ e) = f
            rw [mulVec_mulVec, hPP', one_mulVec]
            ext x; simp }
      have hmap : Submodule.map eB.toLinearMap (unobservableSubmodule K_ℝᵀ G_ℝᵀ) =
          unobservableSubmodule B_M B_G := by
        ext u
        simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_unobservableSubmodule_iff]
        have heq_pow (k : ℕ) (w : Fin d → ℝ) :
            (B_G * B_M ^ k) *ᵥ eB w = (G_ℝᵀ * K_ℝᵀ ^ k) *ᵥ w := by
          have hPpow : (P * K_ℝᵀ * P⁻¹) ^ k = P * K_ℝᵀ ^ k * P⁻¹ := by
            induction k with
            | zero => simp [hPP']
            | succ k ih =>
              rw [pow_succ, pow_succ, ih, Matrix.mul_assoc P (K_ℝᵀ ^ k) P⁻¹]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P⁻¹ P (K_ℝᵀ * P⁻¹), hP'P, Matrix.one_mul]
          have hBMk : B_M ^ k = ((P * K_ℝᵀ ^ k * P⁻¹).submatrix e e) := by
            have hsub_pow (m : ℕ) :
                ((P * K_ℝᵀ * P⁻¹).submatrix e e) ^ m = ((P * K_ℝᵀ * P⁻¹) ^ m).submatrix e e := by
              induction m with
              | zero => ext (i | i) (j | j) <;> simp [Matrix.one_apply]
              | succ m ih =>
                rw [pow_succ, pow_succ, ih, submatrix_mul_submatrix_equiv]
            rw [← hPpow]; dsimp only [B_M]; rw [← hPMP, hsub_pow k]
          have hBGk : B_G * B_M ^ k = ((G_ℝᵀ * K_ℝᵀ ^ k * P⁻¹).submatrix id e) := by
            rw [hBMk]; dsimp only [B_G]; rw [← hGP, submatrix_mul_submatrix_equiv]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P⁻¹ P, hP'P, Matrix.one_mul]
          have heBw : eB w = (P *ᵥ w) ∘ e := rfl
          rw [hBGk, heBw, submatrix_mulVec_comp_equiv, Function.comp_id, mulVec_mulVec,
            Matrix.mul_assoc _ P⁻¹ P, hP'P, Matrix.mul_one]
        constructor
        · rintro ⟨w, hw, rfl⟩ k; rw [heq_pow k w]; exact hw k
        · intro hu; refine ⟨eB.symm u, fun k ↦ ?_, eB.apply_symm_apply u⟩
          rw [← heq_pow k (eB.symm u), eB.apply_symm_apply]; exact hu k
      rw [← hmap, eB.finrank_map_eq, hdim_sub]
    let inlL : (Fin (d - r) → ℝ) →ₗ[ℝ] (Fin (d - r) ⊕ Fin r → ℝ) :=
      { toFun := fun v ↦ Sum.elim v 0
        map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
        map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp }
    let U_left := LinearMap.range inlL
    have hU_le : U_left ≤ unobservableSubmodule B_M B_G := by
      rintro _ ⟨v, rfl⟩
      rw [mem_unobservableSubmodule_iff]
      intro k
      obtain ⟨_, hBG⟩ := hpow_mul k
      rw [hBG]; ext i; simp [inlL]
    have hU_left_dim : Module.finrank ℝ U_left = d - r := by
      have hinj_inl : Function.Injective inlL := fun a b hab ↦ by
        ext i; simpa [inlL] using congrFun hab (Sum.inl i)
      rw [LinearMap.finrank_range_of_inj hinj_inl, Module.finrank_fin_fun]
    have hU_eq : U_left = unobservableSubmodule B_M B_G :=
      Submodule.eq_of_le_of_finrank_eq hU_le (by rw [hU_left_dim, hU_dim])
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hv_mem : Sum.elim (0 : Fin (d - r) → ℝ) v ∈ unobservableSubmodule B_M B_G := by
      rw [mem_unobservableSubmodule_iff]; intro k
      obtain ⟨_, hBG⟩ := hpow_mul k
      rw [hBG]; ext i; simp [hv k]
    rw [← hU_eq] at hv_mem
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hv_mem
    ext j; exact (congrFun hu (Sum.inr j)).symm
  have hctrl3 : Matrix.IsControllable M₃ᵀ G₁ᵀ :=
    Matrix.isObservable_iff_isControllable_transpose_field.mp hobs
  obtain ⟨K₃, hK₃_hurw⟩ := hctrl3.isContinuousStabilizable
  have hM₃_hurw : (M₃ + K₃ᵀ * G₁).IsHurwitzStable := by
    have h1 : (M₃ᵀ + G₁ᵀ * K₃)ᵀ = M₃ + K₃ᵀ * G₁ := by simp [Matrix.transpose_mul]
    rw [← h1]
    exact hK₃_hurw.transpose
  have hblock_hurw : (Matrix.fromBlocks M₁ M₂ 0 (M₃ + K₃ᵀ * G₁)).IsHurwitzStable :=
    isHurwitzStable_fromBlocks_zero₂₁ hM₁_hurw hM₃_hurw
  let L_fb : Matrix (Fin d) (Fin q) ℝ :=
    P⁻¹ * (Matrix.fromRows (0 : Matrix (Fin (d - r)) (Fin q) ℝ) K₃ᵀ).submatrix e.symm id
  refine ⟨L_fbᵀ, ?_⟩
  rw [← isHurwitzStable_transpose_iff, transpose_add, transpose_mul, transpose_transpose]
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z w hw0 hw
  have hconj : (P * (K_ℝᵀ + L_fb * G_ℝᵀ) * P⁻¹).submatrix e e =
      Matrix.fromBlocks M₁ M₂ 0 (M₃ + K₃ᵀ * G₁) := by
    have hsub_add : (P * K_ℝᵀ * P⁻¹ + P * (L_fb * G_ℝᵀ) * P⁻¹).submatrix e e =
        (P * K_ℝᵀ * P⁻¹).submatrix e e + (P * (L_fb * G_ℝᵀ) * P⁻¹).submatrix e e := by
      ext; rfl
    rw [Matrix.mul_add, Matrix.add_mul, hsub_add, hPMP]
    have hLG : (P * (L_fb * G_ℝᵀ) * P⁻¹).submatrix e e =
        Matrix.fromBlocks (0 : Matrix (Fin (d - r)) (Fin (d - r)) ℝ) 0 0 (K₃ᵀ * G₁) := by
      have hPL : (P * L_fb).submatrix e id = Matrix.fromRows 0 K₃ᵀ := by
        dsimp only [L_fb]
        rw [← Matrix.mul_assoc, hPP', Matrix.one_mul]
        ext (_ | _) _ <;> simp
      have hfact : P * (L_fb * G_ℝᵀ) * P⁻¹ = (P * L_fb) * (G_ℝᵀ * P⁻¹) := by
        simp only [Matrix.mul_assoc]
      have hsub : ((P * L_fb) * (G_ℝᵀ * P⁻¹)).submatrix e e =
          (P * L_fb).submatrix e id * (G_ℝᵀ * P⁻¹).submatrix id e := by
        ext x y; rfl
      rw [hfact, hsub, hPL, hGP]
      ext (i | i) (j | j) <;> simp [Matrix.mul_apply]
    rw [hLG]
    ext (i | i) (j | j) <;> simp
  let u : Fin (d - r) ⊕ Fin r → ℂ := ((P.map (algebraMap ℝ ℂ)) *ᵥ w) ∘ e
  have hu0 : u ≠ 0 := by
    intro hu; apply hw0
    have hPw : P.map (algebraMap ℝ ℂ) *ᵥ w = 0 := by
      ext i; simpa [u] using congrFun hu (e.symm i)
    have h1 := congrArg ((P⁻¹.map (algebraMap ℝ ℂ)) *ᵥ ·) hPw
    rw [mulVec_mulVec, ← Matrix.map_mul, hP'P, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec, mulVec_zero] at h1
    exact h1
  have hu_eig : (Matrix.fromBlocks M₁ M₂ 0 (M₃ + K₃ᵀ * G₁)).map (algebraMap ℝ ℂ) *ᵥ u =
      z • u := by
    have hconj_map : (Matrix.fromBlocks M₁ M₂ 0 (M₃ + K₃ᵀ * G₁)).map (algebraMap ℝ ℂ) =
        ((P * (K_ℝᵀ + L_fb * G_ℝᵀ) * P⁻¹).map (algebraMap ℝ ℂ)).submatrix e e := by
      rw [← hconj, ← submatrix_map]
    rw [hconj_map]
    ext x
    have hw' := congrArg ((P.map (algebraMap ℝ ℂ)) *ᵥ ·) hw
    have hPmul : ((P * (K_ℝᵀ + L_fb * G_ℝᵀ) * P⁻¹).map (algebraMap ℝ ℂ)).submatrix e e *ᵥ u =
        (P.map (algebraMap ℝ ℂ) *ᵥ ((K_ℝᵀ + L_fb * G_ℝᵀ).map (algebraMap ℝ ℂ) *ᵥ w)) ∘ e := by
      let Pc := P.map (algebraMap ℝ ℂ)
      let Pinv_c := P⁻¹.map (algebraMap ℝ ℂ)
      let Mc := (K_ℝᵀ + L_fb * G_ℝᵀ).map (algebraMap ℝ ℂ)
      have hPinvc_P : Pinv_c * Pc = 1 := by
        dsimp only [Pinv_c, Pc]
        rw [← Matrix.map_mul, hP'P, Matrix.map_one _ (map_zero _) (map_one _)]
      have hmap_prod : (P * (K_ℝᵀ + L_fb * G_ℝᵀ) * P⁻¹).map (algebraMap ℝ ℂ) =
          Pc * Mc * Pinv_c := by
        simp only [Pc, Mc, Pinv_c, Matrix.map_mul]
      ext y
      calc (((P * (K_ℝᵀ + L_fb * G_ℝᵀ) * P⁻¹).map (algebraMap ℝ ℂ)).submatrix e e *ᵥ u) y
          = ∑ k, (Pc * Mc * Pinv_c) (e y) (e k) * (Pc *ᵥ w) (e k) := by
            rw [hmap_prod]
            rfl
        _ = ∑ z, (Pc * Mc * Pinv_c) (e y) z * (Pc *ᵥ w) z :=
            e.sum_comp fun z ↦ (Pc * Mc * Pinv_c) (e y) z * (Pc *ᵥ w) z
        _ = ((Pc * Mc * Pinv_c) *ᵥ (Pc *ᵥ w)) (e y) := rfl
        _ = (Pc *ᵥ (Mc *ᵥ w)) (e y) := by
            rw [mulVec_mulVec, Matrix.mul_assoc _ Pinv_c Pc, hPinvc_P, Matrix.mul_one,
              ← mulVec_mulVec]
    rw [hPmul, Function.comp_apply, hw', mulVec_smul]
    rfl
  exact (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hblock_hurw z u hu0 hu_eig

private lemma exists_ode_stabilizing_trajectory {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    {K : Matrix (Fin r) (Fin r) 𝕜} {G : Matrix (Fin r) (Fin p) 𝕜}
    (hpbh : ∀ z ∈ closedRightHalfPlane, (daePencilComplex 1 K G z).rank = r)
    (x₀ : Fin r → 𝕜) (g₀ : Fin p → 𝕜) :
    ∃ (x : ℝ → Fin r → 𝕜) (g : ℝ → Fin p → 𝕜),
      Continuous x ∧ Continuous g ∧ x 0 = x₀ ∧ g 0 = g₀ ∧
      (∀ t : ℝ, HasDerivAt x (K *ᵥ x t + G *ᵥ g t) t) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) := by
  let bX := Module.finBasis ℝ (Fin r → 𝕜); let bU := Module.finBasis ℝ (Fin p → 𝕜)
  let eX := bX.equivFun.toContinuousLinearEquiv; let eU := bU.equivFun.toContinuousLinearEquiv
  let K_ℝ := LinearMap.toMatrix bX bX (K.mulVecLin.restrictScalars ℝ)
  let G_ℝ := LinearMap.toMatrix bU bX (G.mulVecLin.restrictScalars ℝ)
  have hK_inter (y : Fin r → 𝕜) : K_ℝ *ᵥ eX y = eX (K *ᵥ y) := by
    simpa [eX, K_ℝ] using LinearMap.toMatrix_mulVec_repr bX bX (K.mulVecLin.restrictScalars ℝ) y
  have hG_inter (v : Fin p → 𝕜) : G_ℝ *ᵥ eU v = eX (G *ᵥ v) := by
    simpa [eX, eU, G_ℝ] using LinearMap.toMatrix_mulVec_repr bU bX (G.mulVecLin.restrictScalars ℝ) v
  obtain ⟨K_fb, hM_hurw⟩ := isContinuousStabilizable_of_pbh
    (isRealPBHStabilizable_of_complex K G hpbh)
  let M_fb := K_ℝ + G_ℝ * K_fb
  let g₀' : Fin p → 𝕜 := g₀ - eU.symm (K_fb *ᵥ eX x₀)
  let φ : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
  have hφ_cont : Continuous φ := continuous_const.max (continuous_const.sub continuous_abs)
  let gh : ℝ → Fin p → 𝕜 := fun t ↦ φ t • g₀'
  have hgh_cont : Continuous gh := hφ_cont.smul continuous_const
  have hf_cont : Continuous (fun t ↦ G_ℝ *ᵥ eU (gh t)) :=
    (G_ℝ.mulVecLin.toContinuousLinearMap.continuous).comp (eU.continuous.comp hgh_cont)
  obtain ⟨x_ℝ, hx_cont, hx0, hderiv⟩ := exists_ode_solution M_fb hf_cont 0 (eX x₀)
  let x : ℝ → Fin r → 𝕜 := fun t ↦ eX.symm (x_ℝ t)
  let g : ℝ → Fin p → 𝕜 := fun t ↦ eU.symm (K_fb *ᵥ x_ℝ t) + gh t
  have hx_cont' : Continuous x := eX.symm.continuous.comp hx_cont
  have hg_cont' : Continuous g :=
    (eU.symm.continuous.comp (K_fb.mulVecLin.toContinuousLinearMap.continuous.comp hx_cont)).add
      hgh_cont
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (K *ᵥ x t + G *ᵥ g t) t := fun t ↦ by
    refine (eX.symm.hasFDerivAt.comp_hasDerivAt t (hderiv t)).congr_deriv ?_
    have heq : M_fb *ᵥ x_ℝ t + G_ℝ *ᵥ eU (gh t) = eX (K *ᵥ x t + G *ᵥ g t) := by
      symm
      calc eX (K *ᵥ x t + G *ᵥ g t)
          = K_ℝ *ᵥ eX (x t) + G_ℝ *ᵥ eU (g t) := by
            rw [map_add, ← hK_inter, ← hG_inter]
        _ = K_ℝ *ᵥ x_ℝ t + G_ℝ *ᵥ (eU (eU.symm (K_fb *ᵥ x_ℝ t)) + eU (gh t)) := by
            simp only [x, g, eX.apply_symm_apply, map_add]
        _ = M_fb *ᵥ x_ℝ t + G_ℝ *ᵥ eU (gh t) := by
            rw [eU.apply_symm_apply, mulVec_add, mulVec_mulVec]
            simp only [M_fb, add_mulVec, add_assoc]
    change eX.symm.toContinuousLinearMap (M_fb *ᵥ x_ℝ t + G_ℝ *ᵥ eU (gh t)) = _
    simp [heq]
  have hgh_zero : ∀ t : ℝ, 1 ≤ t → gh t = 0 := fun t ht ↦ by
    have hle : 1 - |t| ≤ 0 := by rw [abs_of_nonneg (by linarith)]; linarith
    simp [gh, φ, max_eq_left hle]
  have hx_exp : ∀ t : ℝ, 1 ≤ t → x_ℝ t = NormedSpace.exp ((t - 1) • M_fb) *ᵥ x_ℝ 1 :=
    fun t ht ↦ eq_exp_smul_mulVec_of_hasDerivAt_zero ht hx_cont.continuousOn
      (fun s hs ↦ by
        have hs' : 1 ≤ s := hs.1.le
        simpa [hgh_zero s hs'] using hderiv s) t (Set.right_mem_Icc.mpr ht)
  have hexp_lim : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t - 1) • M_fb)) atTop (𝓝 0) :=
    hM_hurw.tendsto_exp_smul_atTop_zero.comp
      (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have hx_ℝ_lim : Tendsto x_ℝ atTop (𝓝 0) := by
    have hmul_lim :
        Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t - 1) • M_fb) *ᵥ x_ℝ 1) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i
      change Tendsto (fun t : ℝ ↦ ∑ j, NormedSpace.exp ((t - 1) • M_fb) i j * x_ℝ 1 j)
        atTop (𝓝 (0 : ℝ))
      have hterm (j : Fin _) :
          Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t - 1) • M_fb) i j * x_ℝ 1 j) atTop (𝓝 0) := by
        have hij : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t - 1) • M_fb) i j) atTop (𝓝 0) :=
          (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hexp_lim) i)) j
        simpa using hij.mul_const (x_ℝ 1 j)
      refine Finset.univ.induction_on (by simp) fun a s has ih ↦ ?_
      simpa only [Finset.sum_insert has, zero_add] using (hterm a).add ih
    exact hmul_lim.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦ (hx_exp t ht).symm)
  have hx_lim : Tendsto x atTop (𝓝 0) := by
    simpa only [x, Function.comp_def, map_zero] using
      eX.symm.continuous.continuousAt.tendsto.comp hx_ℝ_lim
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    let L_fb := eU.symm.toContinuousLinearMap.comp K_fb.mulVecLin.toContinuousLinearMap
    have hL_eq : ∀ t : ℝ, L_fb (x_ℝ t) = eU.symm (K_fb *ᵥ x_ℝ t) := fun _ ↦ rfl
    have h1 : Tendsto (fun t ↦ eU.symm (K_fb *ᵥ x_ℝ t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hL_eq, map_zero] using
        L_fb.continuous.continuousAt.tendsto.comp hx_ℝ_lim
    exact h1.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      simp [g, hgh_zero t ht])
  exact ⟨x, g, hx_cont', hg_cont', by simp [x, hx0], by simp [g, gh, φ, hx0, g₀'], hx_deriv,
    hx_lim, hg_lim⟩

end ODEStabilizability

/-! ### 3. Proposition 2.2 (`Prop:Stab`): Rank Characterizations of Stabilizability -/

section Prop22

variable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}

private noncomputable def localMulVecCLM {a b : ℕ} (M : Matrix (Fin b) (Fin a) 𝕜) :
    (Fin a → 𝕜) →L[ℝ] (Fin b → 𝕜) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

private lemma localMulVecCLM_apply {a b : ℕ} (M : Matrix (Fin b) (Fin a) 𝕜) (v : Fin a → 𝕜) :
    localMulVecCLM M v = M *ᵥ v := rfl

private lemma tendsto_mulVec_atTop_zero {a b : ℕ} (M : Matrix (Fin b) (Fin a) 𝕜)
    {f : ℝ → Fin a → 𝕜} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ M *ᵥ f t) atTop (𝓝 0) := by
  simpa only [Function.comp_def, localMulVecCLM_apply, map_zero] using
    (localMulVecCLM M).continuous.continuousAt.tendsto.comp hf

private lemma tendsto_eLpNorm_prod_mulVec_atTop_zero {a b c : ℕ}
    (M : Matrix (Fin b) (Fin a) 𝕜) {f₁ : ℝ → Fin a → 𝕜} {f₂ : ℝ → Fin c → 𝕜}
    (hf : Tendsto (fun t : ℝ ↦ eLpNorm (fun τ ↦ (f₁ τ, f₂ τ)) ⊤
      (volume.restrict (Set.Ici t))) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ eLpNorm (fun τ ↦ (M *ᵥ f₁ τ, f₂ τ)) ⊤
      (volume.restrict (Set.Ici t))) atTop (𝓝 0) := by
  let L : ((Fin a → 𝕜) × (Fin c → 𝕜)) →L[ℝ] ((Fin b → 𝕜) × (Fin c → 𝕜)) :=
    ((localMulVecCLM M).comp (ContinuousLinearMap.fst ℝ (Fin a → 𝕜) (Fin c → 𝕜))).prod
      (ContinuousLinearMap.snd ℝ (Fin a → 𝕜) (Fin c → 𝕜))
  have hL : ∀ p : (Fin a → 𝕜) × (Fin c → 𝕜), L p = (M *ᵥ p.1, p.2) := fun ⟨v, w⟩ ↦ by
    ext <;> simp [L, localMulVecCLM]
  simpa only [hL] using tendsto_eLpNorm_comp_clm_atTop_zero L hf

private lemma tendsto_mulVec_fst_atTop_zero_of_eLpNorm {a b c : ℕ}
    (M : Matrix (Fin b) (Fin a) 𝕜) {f₁ : ℝ → Fin a → 𝕜} {f₂ : ℝ → Fin c → 𝕜}
    (hf_cont : Continuous (fun t : ℝ ↦ M *ᵥ f₁ t))
    (hf_lim : Tendsto (fun t : ℝ ↦ eLpNorm (fun τ ↦ (f₁ τ, f₂ τ)) ⊤
      (volume.restrict (Set.Ici t))) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ M *ᵥ f₁ t) atTop (𝓝 0) := by
  let L : ((Fin a → 𝕜) × (Fin c → 𝕜)) →L[ℝ] (Fin b → 𝕜) :=
    (localMulVecCLM M).comp (ContinuousLinearMap.fst ℝ (Fin a → 𝕜) (Fin c → 𝕜))
  have hL : ∀ p : (Fin a → 𝕜) × (Fin c → 𝕜), L p = M *ᵥ p.1 := fun ⟨v, w⟩ ↦ by
    simp [L, localMulVecCLM]
  simpa only [hL] using tendsto_comp_atTop_zero_of_tendsto_eLpNorm L
    (by simpa only [hL] using hf_cont) hf_lim

private lemma isCompletelyStabilizable_of_equiv {ℓ' n' : ℕ} {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} {P : Matrix (Fin ℓ') (Fin ℓ) 𝕜}
    {P' : Matrix (Fin ℓ) (Fin ℓ') 𝕜} (hP'P : P' * P = 1) {Q : Matrix (Fin n) (Fin n') 𝕜}
    {Q' : Matrix (Fin n') (Fin n) 𝕜} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (F : Matrix (Fin m) (Fin n') 𝕜)
    (h : IsCompletelyStabilizable (P * E * Q) (P * A * Q + P * B * F) (P * B)) :
    IsCompletelyStabilizable E A B := by
  rw [isCompletelyStabilizable_iff] at h ⊢
  intro x₀
  obtain ⟨yu, hyu, hc0, hy0, hlim⟩ := h (Q' *ᵥ x₀)
  refine ⟨(fun t ↦ Q *ᵥ yu.1 t, fun t ↦ yu.2 t + F *ᵥ yu.1 t),
    (daeBehavior_equiv_iff hP'P hQQ' hQ'Q F yu.1 yu.2).mp hyu,
    ((localMulVecCLM Q).continuous.continuousAt.comp hc0 :
      ContinuousAt (fun t ↦ localMulVecCLM Q (yu.1 t)) 0),
    by simp [hy0, mulVec_mulVec, hQQ'], ?_⟩
  simpa only [localMulVecCLM_apply] using
    tendsto_eLpNorm_comp_clm_atTop_zero (localMulVecCLM Q) hlim

private lemma isStronglyStabilizable_of_equiv {ℓ' n' : ℕ} {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} {P : Matrix (Fin ℓ') (Fin ℓ) 𝕜}
    {P' : Matrix (Fin ℓ) (Fin ℓ') 𝕜} (hP'P : P' * P = 1) {Q : Matrix (Fin n) (Fin n') 𝕜}
    {Q' : Matrix (Fin n') (Fin n) 𝕜} (hQQ' : Q * Q' = 1) (hQ'Q : Q' * Q = 1)
    (F : Matrix (Fin m) (Fin n') 𝕜)
    (h : IsStronglyStabilizable (P * E * Q) (P * A * Q + P * B * F) (P * B)) :
    IsStronglyStabilizable E A B := by
  rw [isStronglyStabilizable_iff] at h ⊢
  intro x₀
  obtain ⟨yu, hyu, hy0, hlim⟩ := h (Q' *ᵥ x₀)
  refine ⟨(fun t ↦ Q *ᵥ yu.1 t, fun t ↦ yu.2 t + F *ᵥ yu.1 t),
    (daeBehavior_equiv_iff hP'P hQQ' hQ'Q F yu.1 yu.2).mp hyu, ?_, ?_⟩
  · have hP : P *ᵥ ((E * Q) *ᵥ yu.1 0) = P *ᵥ ((E * Q) *ᵥ (Q' *ᵥ x₀)) := by
      simpa only [mulVec_mulVec _ P (E * Q), Matrix.mul_assoc] using hy0
    have h1 := congrArg (P' *ᵥ ·) hP
    rw [mulVec_mulVec, hP'P, one_mulVec, mulVec_mulVec, hP'P, one_mulVec,
      mulVec_mulVec x₀ (E * Q) Q', Matrix.mul_assoc E Q Q', hQQ', Matrix.mul_one,
      ← mulVec_mulVec (yu.1 0) E Q] at h1
    exact h1
  · have heq : (fun t : ℝ ↦ E *ᵥ (Q *ᵥ yu.1 t)) =
        fun t : ℝ ↦ (P' *ᵥ ((P * E * Q) *ᵥ yu.1 t)) := funext fun t ↦ by
      simp [mulVec_mulVec, ← Matrix.mul_assoc, hP'P]
    rw [heq]
    exact tendsto_mulVec_atTop_zero P' hlim

private lemma isControllable_of_normal_form_pbh_rhp {r d q k : ℕ} (K₁₁ : Matrix (Fin r) (Fin r) 𝕜)
    (A₁₂ : Matrix (Fin r) (Fin q) 𝕜) (A₂₂ : Matrix (Fin d) (Fin q) 𝕜)
    (B₁ : Matrix (Fin r) (Fin m) 𝕜) (B₂ : Matrix (Fin d) (Fin m) 𝕜)
    {N₀ : Matrix (Fin (q + m)) (Fin k) 𝕜}
    (hN₀_ker : LinearMap.range N₀.mulVecLin = LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin)
    (hinj₀ : Function.Injective N₀.mulVecLin)
    (hz : ∀ z ∈ closedRightHalfPlane, (daePencilComplex
      (blockMat2x2 (1 : Matrix (Fin r) (Fin r) 𝕜) 0 0 (0 : Matrix (Fin d) (Fin q) 𝕜))
      (blockMat2x2 K₁₁ A₁₂ 0 A₂₂) (blockRows2 B₁ B₂) z).rank = r + (blockCols2 A₂₂ B₂).rank) :
    ∀ z ∈ closedRightHalfPlane, (daePencilComplex 1 K₁₁ (blockCols2 A₁₂ B₁ * N₀) z).rank = r := by
  intro z hz_mem
  have h1 := hz z hz_mem
  have h2 := normal_form_pencil_map_rank (rclikeToComplex 𝕜) z K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hinj₀
  have hone : (1 : Matrix (Fin r) (Fin r) 𝕜).map (rclikeToComplex 𝕜) = 1 := by
    ext; simp [Matrix.one_apply]
  simp only [daePencilComplex_def, hone] at h1 h2 ⊢
  omega

private lemma hautus_rhp_of_isStronglyStabilizable {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (hstr : IsStronglyStabilizable E A B)
    {z : ℂ} (hz : z ∈ closedRightHalfPlane) :
    (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  have hle := daePencilComplex_rank_le_blockCols3 E A B z
  by_contra hne
  obtain ⟨w, j, hw, hj⟩ :=
    exists_left_nullvector_of_daePencilComplex_rank_lt (lt_of_le_of_ne hle hne)
  obtain ⟨xu, hxu, hx0, hlim⟩ := isStronglyStabilizable_iff.mp hstr (Pi.single j 1)
  have hdot0 := dotProduct_mulVec_init_eq_zero_of_tendsto_zero hz hw hxu hlim
  rw [hx0] at hdot0
  exact hj hdot0

private theorem isCompletelyStabilizable_full_trajectories {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    (hrkEB : (blockCols2 E B).rank = (blockCols3 E A B).rank)
    (hpbh : ∀ z ∈ closedRightHalfPlane, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank)
    (x₀ : Fin n → 𝕜) :
    ∃ (x : ℝ → Fin n → 𝕜) (u : ℝ → Fin m → 𝕜),
      (x, u) ∈ daeBehavior E A B ∧ Continuous x ∧ Continuous u ∧
      x 0 = x₀ ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 0) := by
  let r := E.rank; let d := ℓ - r; let q := n - r
  obtain ⟨K₀, F₀, hA_fb⟩ := exists_add_eq_of_blockCols2_rank_eq hrkEB
  obtain ⟨P, P', Q, Q', _, hP'P, hQQ', hQ'Q, hPEQ⟩ := exists_rank_normal_form E
  let E₀ : Matrix (Fin (r + d)) (Fin (r + q)) 𝕜 := blockMat2x2 1 0 0 0
  let B₁ : Matrix (Fin r) (Fin m) 𝕜 := blockCols2 1 0 * (P * B)
  let B₂ : Matrix (Fin d) (Fin m) 𝕜 := blockCols2 0 1 * (P * B)
  have hPB : P * B = blockRows2 B₁ B₂ := (blockRows2_proj_id (P * B)).symm
  let K₁₁ : Matrix (Fin r) (Fin r) 𝕜 := blockCols2 1 0 * (E₀ * (Q' * K₀ * Q)) * blockRows2 1 0
  let K₁₂ : Matrix (Fin r) (Fin q) 𝕜 := blockCols2 1 0 * (E₀ * (Q' * K₀ * Q)) * blockRows2 0 1
  have hPAQ : P * A * Q + P * B * (-(F₀ * Q)) = blockMat2x2 K₁₁ K₁₂ 0 0 := by
    have heq1 : P * A * Q + P * B * (-(F₀ * Q)) = E₀ * (Q' * K₀ * Q) := by
      rw [hA_fb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
        show P * (B * F₀) * Q = P * B * (F₀ * Q) by simp [Matrix.mul_assoc],
        add_neg_cancel_right]
      dsimp only [E₀]; rw [← hPEQ]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Q', hQQ', Matrix.one_mul]
    rw [heq1]
    have hbot : blockCols2 (0 : Matrix (Fin d) (Fin r) 𝕜) (1 : Matrix (Fin d) (Fin d) 𝕜) *
        (E₀ * (Q' * K₀ * Q)) = 0 := by rw [← Matrix.mul_assoc]; simp [E₀]
    simpa [K₁₁, K₁₂, hbot] using split_blockMat2x2 (E₀ * (Q' * K₀ * Q))
  let ZB := blockCols2 (0 : Matrix (Fin d) (Fin q) 𝕜) B₂
  obtain ⟨N₀, hN₀, hinj₀⟩ := exists_isKernelBasisMatrix ZB
  have hN₀_ker := (isKernelBasisMatrix_iff _ _).mp hN₀
  have hpbh₁ := isControllable_of_normal_form_pbh_rhp K₁₁ K₁₂ 0 B₁ B₂ hN₀_ker hinj₀
    fun z hz_mem ↦ by
      have hinv := rank_invariants_equiv E A B hP'P hQQ' (-(F₀ * Q))
      have h1 := hinv.2.2.1 z
      rw [hPEQ, hPAQ, hPB, hpbh z hz_mem, ← hrkEB, ← hinv.1, hPEQ, hPB] at h1
      rw [h1]
      change Module.finrank 𝕜 (LinearMap.range (blockCols2 E₀ _).mulVecLin) = _
      rw [range_blockCols2, finrank_range_diag_one_sup]; congr 1
      refine congrArg (fun W : Submodule 𝕜 (Fin d → 𝕜) ↦ Module.finrank 𝕜 W) ?_
      rw [range_blockCols2, show LinearMap.range (0 : Matrix (Fin d) (Fin q) 𝕜).mulVecLin = ⊥ by
        ext v; simp, bot_sup_eq]
  let y₀ := Q' *ᵥ x₀
  have hmem_ker : ∃ c, N₀ *ᵥ c = appendVec (sndVec y₀) (0 : Fin m → 𝕜) :=
    LinearMap.mem_range.mp (by rw [hN₀_ker]; change ZB *ᵥ appendVec (sndVec y₀) 0 = 0; simp [ZB])
  obtain ⟨g₀, hg₀⟩ := hmem_ker
  obtain ⟨x₁, g, hx₁_cont, hg_cont, hx₁0, hg0, hderiv, hx₁_lim, hg_lim⟩ :=
    exists_ode_stabilizing_trajectory hpbh₁ (fstVec y₀) g₀
  obtain ⟨hy_cont, hbeh⟩ :=
    normal_form_trajectory K₁₁ K₁₂ 0 B₁ B₂ hN₀_ker hx₁_cont hg_cont hderiv
  let y : ℝ → Fin (r + q) → 𝕜 := fun t ↦ appendVec (x₁ t) (fstVec (N₀ *ᵥ g t))
  let v : ℝ → Fin m → 𝕜 := fun t ↦ sndVec (N₀ *ᵥ g t)
  rw [← hPEQ, ← hPAQ, ← hPB] at hbeh
  have hbeh_orig := (daeBehavior_equiv_iff hP'P hQQ' hQ'Q (-(F₀ * Q)) y v).mp hbeh
  have hNg_cont : Continuous (fun t ↦ N₀ *ᵥ g t) := (localMulVecCLM N₀).continuous.comp hg_cont
  have hv_cont : Continuous v := continuous_sndVec hNg_cont
  have hNg_lim : Tendsto (fun t ↦ N₀ *ᵥ g t) atTop (𝓝 0) :=
    tendsto_mulVec_atTop_zero N₀ hg_lim
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    have hfst : Tendsto (fun t ↦ fstVec (N₀ *ᵥ g t)) atTop (𝓝 0) := by
      have hfst_cont : Continuous (fun w : Fin (q + m) → 𝕜 ↦ fstVec w) :=
        continuous_fstVec continuous_id
      simpa only [Function.comp_def, fstVec_zero] using hfst_cont.continuousAt.tendsto.comp hNg_lim
    have hpair : Tendsto (fun t ↦ (x₁ t, fstVec (N₀ *ᵥ g t))) atTop (𝓝 (0, 0)) :=
      hx₁_lim.prodMk_nhds hfst
    have hcont_app : Continuous (fun p : (Fin r → 𝕜) × (Fin q → 𝕜) ↦ appendVec p.1 p.2) :=
      continuous_appendVec continuous_fst continuous_snd
    simpa only [Function.comp_def, appendVec_zero_zero] using
      hcont_app.continuousAt.tendsto.comp hpair
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hsnd_cont : Continuous (fun w : Fin (q + m) → 𝕜 ↦ sndVec w) :=
      continuous_sndVec continuous_id
    simpa only [Function.comp_def, sndVec_zero] using hsnd_cont.continuousAt.tendsto.comp hNg_lim
  refine ⟨fun t ↦ Q *ᵥ y t, fun t ↦ v t + (-(F₀ * Q)) *ᵥ y t, hbeh_orig,
    (localMulVecCLM Q).continuous.comp hy_cont,
    hv_cont.add ((localMulVecCLM (-(F₀ * Q))).continuous.comp hy_cont), ?_, ?_, ?_⟩
  · dsimp only [y]
    rw [hx₁0, hg0, hg₀, fstVec_appendVec, appendVec_fstVec_sndVec]
    dsimp only [y₀]; rw [mulVec_mulVec, hQQ', one_mulVec]
  · exact tendsto_mulVec_atTop_zero Q hy_lim
  · simpa using hv_lim.add (tendsto_mulVec_atTop_zero (-(F₀ * Q)) hy_lim)

/-- **Proposition 2.2(i)** (`Prop:Stab`, `arXiv:2302.05156v1`): `(E, A, B)` is completely
stabilizable if and only if `rk [E, B] = rk [E, A, B]` and `rk [λ E - A, B] = rk [E, A, B]` for
all `λ ∈ cl(ℂ_+)`. -/
theorem isCompletelyStabilizable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsCompletelyStabilizable E A B ↔
      (blockCols2 E B).rank = (blockCols3 E A B).rank ∧
      ∀ z ∈ closedRightHalfPlane, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  refine ⟨fun h ↦ ⟨(isFreelyInitializable_iff_rank E A B).mp (isFreelyInitializable_iff.mpr
    fun x₀ ↦ by
      obtain ⟨xu, hxu, hc0, hx0, _⟩ := isCompletelyStabilizable_iff.mp h x₀
      exact ⟨xu, hxu, hc0, hx0⟩), fun z hz ↦
    hautus_rhp_of_isStronglyStabilizable (isStronglyStabilizable_iff.mpr fun x₀ ↦ by
      obtain ⟨xu, hxu, _, hx0, hlim⟩ := isCompletelyStabilizable_iff.mp h x₀
      refine ⟨xu, hxu, by rw [hx0], ?_⟩
      simpa only [localMulVecCLM_apply] using tendsto_comp_atTop_zero_of_tendsto_eLpNorm
        (localMulVecCLM E)
        (by simpa only [localMulVecCLM_apply] using continuous_mulVec_of_mem_daeBehavior hxu)
        hlim) hz⟩,
    fun ⟨hrkEB, hpbh⟩ ↦ isCompletelyStabilizable_iff.mpr fun x₀ ↦ by
      obtain ⟨x, u, hbeh, hx_cont, _, hx0, hx_lim, _⟩ :=
        isCompletelyStabilizable_full_trajectories hrkEB hpbh x₀
      exact ⟨(x, u), hbeh, hx_cont.continuousAt, hx0,
        tendsto_eLpNorm_atTop_zero_of_tendsto_zero hx_cont hx_lim⟩⟩

/-- **Proposition 2.2(ii)** (`Prop:Stab`, `arXiv:2302.05156v1`): `(E, A, B)` is strongly
stabilizable if and only if `rk [E, A Z, B] = rk [E, A, B]` for every kernel basis matrix `Z` and
`rk [λ E - A, B] = rk [E, A, B]` for all `λ ∈ cl(ℂ_+)`. -/
theorem isStronglyStabilizable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsStronglyStabilizable E A B ↔
      (∀ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z → (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank) ∧
      ∀ z ∈ closedRightHalfPlane, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  refine ⟨fun h ↦ ⟨(isImpulseControllable_iff_rank E A B).mp (isImpulseControllable_iff.mpr
    fun x₀ ↦ by
      obtain ⟨xu, hxu, hx0, _⟩ := isStronglyStabilizable_iff.mp h x₀
      exact ⟨xu, hxu, hx0.symm⟩),
    fun _ hz ↦ hautus_rhp_of_isStronglyStabilizable h hz⟩, fun ⟨hZ_all, hpbh⟩ ↦ ?_⟩
  obtain ⟨P, P', Q, Q', F, K₁₁, A₁₂, A₂₂, B₁, B₂, _, hP'P, hQQ', hQ'Q, hPEQ, hPAQ, hPB, hr3⟩ :=
    exists_impulse_reduced_form hZ_all
  refine isStronglyStabilizable_of_equiv hP'P hQQ' hQ'Q F ?_
  rw [hPEQ, hPAQ, hPB, isStronglyStabilizable_iff]
  obtain ⟨N₀, hN₀, hinj₀⟩ := exists_isKernelBasisMatrix (blockCols2 A₂₂ B₂)
  have hN₀_ker := (isKernelBasisMatrix_iff _ _).mp hN₀
  have hpbh₁ := isControllable_of_normal_form_pbh_rhp K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hinj₀
    fun z hz_mem ↦ by
      have hinv := (rank_invariants_equiv E A B hP'P hQQ' F).2.2.1 z
      rwa [hPEQ, hPAQ, hPB, hpbh z hz_mem, hr3] at hinv
  intro y₀
  obtain ⟨x₁, g, hx₁_cont, hg_cont, hx₁0, _, hderiv, hx₁_lim, _⟩ :=
    exists_ode_stabilizing_trajectory hpbh₁ (fstVec y₀) 0
  obtain ⟨_, hbeh⟩ := normal_form_trajectory K₁₁ A₁₂ A₂₂ B₁ B₂ hN₀_ker hx₁_cont hg_cont hderiv
  refine ⟨(_, _), hbeh, ?_, ?_⟩
  · dsimp only; rw [blockMat2x2_mulVec, blockMat2x2_mulVec, fstVec_appendVec, hx₁0]; simp
  · have heq : (fun t : ℝ ↦ blockMat2x2 (1 : Matrix (Fin E.rank) (Fin E.rank) 𝕜) 0 0
        (0 : Matrix (Fin (ℓ - E.rank)) (Fin (n - E.rank)) 𝕜) *ᵥ
        appendVec (x₁ t) (fstVec (N₀ *ᵥ g t))) =
        fun t : ℝ ↦ appendVec (x₁ t) (0 : Fin (ℓ - E.rank) → 𝕜) := funext fun t ↦ by
      rw [blockMat2x2_mulVec_appendVec]; simp
    rw [heq]
    have hcont : Continuous (fun v : Fin E.rank → 𝕜 ↦ appendVec v (0 : Fin (ℓ - E.rank) → 𝕜)) :=
      continuous_appendVec continuous_id continuous_const
    simpa only [Function.comp_def, appendVec_zero_zero] using
      hcont.continuousAt.tendsto.comp hx₁_lim

/-- Existential kernel-basis formulation of **Proposition 2.2(ii)** (`Prop:Stab`). -/
theorem isStronglyStabilizable_iff_exists_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsStronglyStabilizable E A B ↔
      (∃ Z : Matrix (Fin n) (Fin (n - E.rank)) 𝕜,
        IsKernelBasisMatrix E Z ∧ (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank) ∧
      ∀ z ∈ closedRightHalfPlane, (daePencilComplex E A B z).rank = (blockCols3 E A B).rank := by
  rw [isStronglyStabilizable_iff_rank, ← isImpulseControllable_iff_rank,
    isImpulseControllable_iff_exists_rank]

private lemma eLpNorm_prod_piecewise_Ici_atTop_eq {α β : Type*}
    [NormedAddCommGroup α] [NormedAddCommGroup β]
    (f₁ g₁ : ℝ → α) (f₂ g₂ : ℝ → β) :
    ∀ᶠ t : ℝ in atTop,
      eLpNorm (fun τ ↦ (if τ < 0 then f₁ τ else g₁ τ, if τ < 0 then f₂ τ else g₂ τ))
        ⊤ (volume.restrict (Set.Ici t)) =
      eLpNorm (fun τ ↦ (g₁ τ, g₂ τ)) ⊤ (volume.restrict (Set.Ici t)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  have hnot : ¬ τ < 0 := not_lt.mpr (ht.trans hτ)
  simp only [hnot, ↓reduceIte]

private lemma isBehaviourallyStabilizable_iff_of_reduction {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (hlt : (blockCols2 E B).rank < (blockCols3 E A B).rank) :
    ∃ (ℓ' n' r₂ : ℕ) (E' A' : Matrix (Fin ℓ') (Fin n') 𝕜) (B' : Matrix (Fin ℓ') (Fin m) 𝕜),
      n' < n ∧
      (∀ z : ℂ, (daePencilComplex E A B z).rank = (daePencilComplex E' A' B' z).rank + r₂) ∧
      (daePencilRatFunc E A B).rank = (daePencilRatFunc E' A' B').rank + r₂ ∧
      (IsBehaviourallyStabilizable E A B ↔ IsBehaviourallyStabilizable E' A' B') := by
  obtain ⟨ℓ', n', r₂, E', A', B', Q₁, P_proj, hn'_lt, hPQ₁, hpC, hpR, hlift, hproj⟩ :=
    exists_algebraic_state_reduction hlt
  refine ⟨ℓ', n', r₂, E', A', B', hn'_lt, hpC, hpR, ?_⟩
  rw [isBehaviourallyStabilizable_iff, isBehaviourallyStabilizable_iff]
  refine ⟨fun hbeh yu hyu ↦ ?_, fun hbeh' xu hxu ↦ ?_⟩
  · obtain ⟨xu₁, hxu₁, h0, hlim⟩ := hbeh _ (hlift yu.1 yu.2 hyu)
    refine ⟨(fun t ↦ P_proj *ᵥ xu₁.1 t, xu₁.2), (hproj xu₁.1 xu₁.2 hxu₁).1,
      fun t ht ↦ ⟨?_, (h0 t ht).2⟩, tendsto_eLpNorm_prod_mulVec_atTop_zero P_proj hlim⟩
    have h01 := congrArg (P_proj *ᵥ ·) (h0 t ht).1
    dsimp only at h01 ⊢
    rwa [mulVec_mulVec, hPQ₁, one_mulVec] at h01
  · obtain ⟨yu₁, hyu₁, h0, hlim⟩ := hbeh' _ (hproj xu.1 xu.2 hxu).1
    let xu_mid := (fun t ↦ Q₁ *ᵥ yu₁.1 t, yu₁.2)
    have hmid : xu_mid ∈ daeBehavior E A B := hlift yu₁.1 yu₁.2 hyu₁
    have hm0 : E *ᵥ xu.1 0 = E *ᵥ xu_mid.1 0 :=
      eq_of_continuousAt_of_lt (continuous_mulVec_of_mem_daeBehavior hxu).continuousAt
        (continuous_mulVec_of_mem_daeBehavior hmid).continuousAt fun t ht ↦ by
        dsimp only [xu_mid]; rw [← (h0 t ht).1, (hproj xu.1 xu.2 hxu).2.1 t]
    let xu₁ : (ℝ → Fin n → 𝕜) × (ℝ → Fin m → 𝕜) :=
      (fun t ↦ if t < 0 then xu.1 t else xu_mid.1 t,
       fun t ↦ if t < 0 then xu.2 t else xu_mid.2 t)
    refine ⟨xu₁, daeBehavior_piecewise_Iio 0 hxu hmid hm0,
      fun t ht ↦ ⟨by simp only [xu₁, ht, ↓reduceIte], by simp only [xu₁, ht, ↓reduceIte]⟩, ?_⟩
    exact (tendsto_eLpNorm_prod_mulVec_atTop_zero Q₁ hlim).congr'
      ((eLpNorm_prod_piecewise_Ici_atTop_eq xu.1 xu_mid.1 xu.2 xu_mid.2).mono fun t ht ↦ ht.symm)

private lemma isBehaviourallyStabilizable_iff_of_freelyInitializable
    {E A : Matrix (Fin ℓ) (Fin n) 𝕜} {B : Matrix (Fin ℓ) (Fin m) 𝕜}
    (heq : (blockCols2 E B).rank = (blockCols3 E A B).rank) :
    IsBehaviourallyStabilizable E A B ↔
      ∀ z ∈ closedRightHalfPlane,
        (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank := by
  have hfi : IsFreelyInitializable E A B := (isFreelyInitializable_iff_rank E A B).mpr heq
  simp_rw [daePencilRatFunc_rank_eq_of_freelyInitializable hfi]
  rw [isBehaviourallyStabilizable_iff]
  refine ⟨fun hbeh z hz ↦ ?_, fun hpbh xu hxu ↦ ?_⟩
  · have hle_z := daePencilComplex_rank_le_blockCols3 E A B z
    by_contra hne
    obtain ⟨w, j, hw, hj⟩ :=
      exists_left_nullvector_of_daePencilComplex_rank_lt (lt_of_le_of_ne hle_z hne)
    obtain ⟨xu₂, hxu₂, _, hx₂0⟩ := isFreelyInitializable_iff.mp hfi (Pi.single j 1)
    obtain ⟨xu₁, hxu₁, h0, hlim⟩ := hbeh xu₂ hxu₂
    have hm0 : E *ᵥ xu₁.1 0 = E *ᵥ xu₂.1 0 :=
      eq_of_continuousAt_of_lt (continuous_mulVec_of_mem_daeBehavior hxu₁).continuousAt
        (continuous_mulVec_of_mem_daeBehavior hxu₂).continuousAt
        fun t ht ↦ by rw [(h0 t ht).1]
    have hE_lim : Tendsto (fun t : ℝ ↦ E *ᵥ xu₁.1 t) atTop (𝓝 0) :=
      tendsto_mulVec_fst_atTop_zero_of_eLpNorm E (continuous_mulVec_of_mem_daeBehavior hxu₁) hlim
    have hdot0 := dotProduct_mulVec_init_eq_zero_of_tendsto_zero hz hw hxu₁ hE_lim
    rw [hm0, hx₂0] at hdot0
    exact hj hdot0
  · obtain ⟨x_mid, u_mid, hmid, hx_cont, hu_cont, hx0, hx_lim, hu_lim⟩ :=
      isCompletelyStabilizable_full_trajectories heq hpbh (xu.1 0)
    let xu₁ : (ℝ → Fin n → 𝕜) × (ℝ → Fin m → 𝕜) :=
      (fun t ↦ if t < 0 then xu.1 t else x_mid t,
       fun t ↦ if t < 0 then xu.2 t else u_mid t)
    refine ⟨xu₁, daeBehavior_piecewise_Iio 0 hxu hmid (by dsimp only; rw [hx0]),
      fun t ht ↦ ⟨by simp only [xu₁, ht, ↓reduceIte], by simp only [xu₁, ht, ↓reduceIte]⟩, ?_⟩
    have hmid_cont : Continuous (fun τ : ℝ ↦ (x_mid τ, u_mid τ)) := hx_cont.prodMk hu_cont
    have hmid_lim : Tendsto (fun t : ℝ ↦ eLpNorm (fun τ ↦ (x_mid τ, u_mid τ)) ⊤
        (volume.restrict (Set.Ici t))) atTop (𝓝 0) :=
      tendsto_eLpNorm_atTop_zero_of_tendsto_zero hmid_cont (hx_lim.prodMk_nhds hu_lim)
    exact hmid_lim.congr'
      ((eLpNorm_prod_piecewise_Ici_atTop_eq xu.1 x_mid xu.2 u_mid).mono fun t ht ↦ ht.symm)

private lemma isBehaviourallyStabilizable_iff_rank_aux :
    ∀ n : ℕ, ∀ {ℓ m : ℕ} (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜),
      IsBehaviourallyStabilizable E A B ↔
        ∀ z ∈ closedRightHalfPlane,
          (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank :=
  fun n ↦ Nat.strongRecOn (motive := fun k ↦ ∀ {ℓ m : ℕ} (E A : Matrix (Fin ℓ) (Fin k) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜), IsBehaviourallyStabilizable E A B ↔
      ∀ z ∈ closedRightHalfPlane,
        (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank) n
    fun n ih {ℓ m} E A B ↦ by
      have hle : (blockCols2 E B).rank ≤ (blockCols3 E A B).rank := by
        change Module.finrank 𝕜 (LinearMap.range (blockCols2 E B).mulVecLin) ≤
          Module.finrank 𝕜 (LinearMap.range (blockCols3 E A B).mulVecLin)
        rw [blockCols3_def, range_blockCols2, range_blockCols2, range_blockCols2, sup_right_comm]
        exact Submodule.finrank_mono le_sup_left
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨_, n', r₂, E', A', B', hn'_lt, hpC, hpR, hbeh_iff⟩ :=
          isBehaviourallyStabilizable_iff_of_reduction hlt
        rw [hbeh_iff, ih n' hn'_lt E' A' B']
        exact forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
          rw [hpC z, hpR]; constructor <;> intro h <;> omega
      · exact isBehaviourallyStabilizable_iff_of_freelyInitializable heq

/-- **Proposition 2.2(iii)** (`Prop:Stab`, `arXiv:2302.05156v1`): `(E, A, B)` is behaviourally
stabilizable if and only if `rk_ℂ [λ E - A, B] = rk_{𝕜(x)} [x E - A, B]` for all
`λ ∈ cl(ℂ_+)`. -/
theorem isBehaviourallyStabilizable_iff_rank (E A : Matrix (Fin ℓ) (Fin n) 𝕜)
    (B : Matrix (Fin ℓ) (Fin m) 𝕜) : IsBehaviourallyStabilizable E A B ↔
      ∀ z ∈ closedRightHalfPlane,
        (daePencilComplex E A B z).rank = (daePencilRatFunc E A B).rank :=
  isBehaviourallyStabilizable_iff_rank_aux n E A B

end Prop22

end Papers.arxiv_2302_05156
