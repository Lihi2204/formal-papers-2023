module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, Xiaowen Zhu, "Topological
   Edge Spectrum Along Curved Interfaces", arXiv:2311.00918, https://arxiv.org/abs/2311.00918,
   DOI: https://doi.org/10.1093/imrn/rnae212. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00918.HaldaneModel
public import Papers.arxiv_2311_00918.Estimates

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Strip-Localized Inverse Bounds and Edge-Hamiltonian Invertibility

This module proves the strip-localized uncertainty-principle inverse estimates for the Haldane
bulk Hamiltonians $H_\pm$ (`lemma: H_+_inv_lower_bound`), the counterexample disproving the
$L^{1/3}$ scaling as $L \to 0^+$ along with the repaired $(L+1)^{1/3}$ and $L \ge 1$ bounds, and
the invertibility of the Haldane edge Hamiltonian $H_e$ in strips (`prop: He_invertible`) under
standard Lean axioms.

## Main declarations

- `exists_const_norm_ringInverse_haldaneHPos_strip_y_le`,
  `exists_const_norm_ringInverse_haldaneHPos_strip_x_le`,
  `exists_const_norm_ringInverse_haldaneHNeg_strip_y_le`,
  `exists_const_norm_ringInverse_haldaneHNeg_strip_x_le`,
  `exists_const_norm_ringInverse_haldaneHPos_strip_y_le_of_one_le`:
  strip-localized bounds $\|H_\pm^{-1} u\| \le C_0 (L+1)^{1/3} s^{-2/3} \|u\|$ and the
  $L \ge 1$ specialization.
- `not_lemma_H_pos_inv_lower_bound_all_pos`: disproof of the unshifted $L^{1/3}$ estimate for
  arbitrarily small $L > 0$.
- `exists_pos_notMem_spectrum_zero_haldaneHe_strip_x`,
  `exists_pos_notMem_spectrum_zero_haldaneHe_strip_y`,
  `exists_pos_notMem_spectrum_zero_haldaneHe_strip_x_of_one_le`,
  `prop_He_invertible_repaired`, `prop_He_invertible_scaled`: invertibility of $H_e$ (and its
  uniformly rescaled version) in strips when $s \le \rho_0 (L + 1)^{-1}$.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2311.00918`, Section 5):
- `\label{lemma: H_+_inv_lower_bound}` (`main2.tex:882-922`).
- `\label{prop: He_invertible}` (`main2.tex:784, 928-957`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00918

open Filter MeasureTheory Set Topology ContinuousLinearMap UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace lp Matrix

/-! ### 1. Fourier Symbol Pointwise Identity and Strip Uncertainty Estimate -/

private lemma torusVolEq_strip :
    (volume : Measure (UnitAddTorus (Fin 2))) = Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle

private lemma unitAddCircle_volume_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private def lpCastVol_strip {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ _

private lemma lpCastVol_strip_ae {μ₁ μ₂ : Measure (UnitAddTorus (Fin 2))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) : (lpCastVol_strip h f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μ₁] f := by
  subst h; rfl

private lemma measurePreserving_eval_torus (i : Fin 2) :
    MeasurePreserving (fun t : UnitAddTorus (Fin 2) ↦ t i) volume AddCircle.haarAddCircle := by
  rw [torusVolEq_strip]
  exact MeasureTheory.measurePreserving_eval (fun _ ↦ AddCircle.haarAddCircle) i

private lemma complex_normSq_symbol_eq (a : ℝ) (ω z₀ z₁ : ℂ) :
    Complex.normSq (-(a : ℂ) * z₀ + star ω * z₁) + Complex.normSq (ω * z₀ + (a : ℂ) * z₁) =
      (a ^ 2 + Complex.normSq ω) * (Complex.normSq z₀ + Complex.normSq z₁) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma lp_norm_sq_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : Integrable (fun t : α ↦ ‖(f : α → ℂ) t‖ ^ 2) μ := by
  simpa [RCLike.re_to_complex, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    using Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner f f)

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ t : α, ‖(f : α → ℂ) t‖ ^ 2 ∂μ := by
  have hre := congrArg Complex.reCLM (MeasureTheory.L2.inner_def f f)
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner f f)] at hre
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.reCLM_apply] using hre

private lemma fourierSpace_norm_sq_eq (w : FourierSpace) :
    ‖w‖ ^ 2 = ∫ t : UnitAddTorus (Fin 2), (‖(w 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 +
      ‖(w 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2) ∂volume := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, lp_norm_sq_eq_integral volume (w 0),
    lp_norm_sq_eq_integral volume (w 1),
    ← integral_add (lp_norm_sq_integrable volume (w 0)) (lp_norm_sq_integrable volume (w 1))]

private lemma mFourierCoeff_torus_eq_iff (f g : TorusL2)
    (h : ∀ k : Fin 2 → ℤ,
      mFourierCoeff ((f : TorusL2) : UnitAddTorus (Fin 2) → ℂ) k =
      mFourierCoeff ((g : TorusL2) : UnitAddTorus (Fin 2) → ℂ) k) : f = g := by
  let castVol := lpCastVol_strip torusVolEq_strip
  refine castVol.injective (mFourierBasis.repr.injective ?_)
  ext k
  rw [mFourierBasis_repr, mFourierBasis_repr]
  have hmc (φ : TorusL2) :
      mFourierCoeff ((castVol φ : Lp ℂ 2 (Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle)) :
        UnitAddTorus (Fin 2) → ℂ) k =
      mFourierCoeff ((φ : TorusL2) : UnitAddTorus (Fin 2) → ℂ) k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae <| (lpCastVol_strip_ae torusVolEq_strip φ).mono fun _ hz ↦ by
      dsimp only; rw [hz]
  rw [hmc f, hmc g, h k]

private def otherDir (dir : Fin 2) : Fin 2 := if dir = 0 then 1 else 0

private def coordAt (dir : Fin 2) (x : ℤ × ℤ) : ℤ := if dir = 0 then x.1 else x.2

private def pairOf (dir : Fin 2) (a b : ℤ) : ℤ × ℤ := if dir = 0 then (a, b) else (b, a)

private def modeAt (dir : Fin 2) (n m : ℤ) : Fin 2 → ℤ := fun i ↦ if i = dir then n else m

private def pairEquiv (dir : Fin 2) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := pairOf dir (-p.1) (-p.2)
  invFun x := (-coordAt dir x, -coordAt (otherDir dir) x)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases dir <;> simp [pairOf, coordAt, otherDir]
  right_inv x := by rcases x with ⟨a, b⟩; fin_cases dir <;> simp [pairOf, coordAt, otherDir]

private lemma pairOf_neg_modeAt (dir : Fin 2) (n m : ℤ) :
    (-modeAt dir n m 0, -modeAt dir n m 1) = pairOf dir (-n) (-m) := by
  fin_cases dir <;> simp [modeAt, pairOf]

private lemma neg_coord_eq_pairOf (dir : Fin 2) (k : Fin 2 → ℤ) :
    (-k 0, -k 1) = pairOf dir (-k dir) (-k (otherDir dir)) := by
  fin_cases dir <;> simp [pairOf, otherDir]

private lemma haarAddCircle_two_balls_le (δ : ℝ) (hδ : 0 ≤ δ) :
    AddCircle.haarAddCircle.real {θ : UnitAddCircle |
        |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (-1 / 3)| < δ ∨
        |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (1 / 3)| < δ} ≤ 4 * δ := by
  let S : Set ℝ := Metric.ball (-1 / 3 : ℝ) δ ∪ Metric.ball (1 / 3 : ℝ) δ
  let T : Set UnitAddCircle := {θ : UnitAddCircle |
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (-1 / 3)| < δ ∨
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (1 / 3)| < δ}
  have hT_eq : T = (AddCircle.equivIoc (1 : ℝ) (-1 / 2)) ⁻¹' (Subtype.val ⁻¹' S) := by
    ext θ; simp [T, S, Real.dist_eq]
  have hS_meas : MeasurableSet S := (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet
  have hmp := AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := -1 / 2)
  have hmeas : AddCircle.haarAddCircle T ≤ ENNReal.ofReal (4 * δ) := by
    rw [← unitAddCircle_volume_eq_haar, hT_eq,
      hmp.measure_preimage (hS_meas.preimage measurable_subtype_coe).nullMeasurableSet,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
    refine (measure_mono (Set.image_preimage_subset Subtype.val S)).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  change AddCircle.haarAddCircle.real T ≤ 4 * δ
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas

private lemma memLp_sum_finset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [show (fun _ : α ↦ (0 : ℂ)) = 0 from funext fun _ ↦ rfl]
      exact MemLp.zero
  | @insert a s ha ih =>
      have ha' : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
      have hs' : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd : MemLp (f a + fun x ↦ ∑ i ∈ s, f i x) 2 μ := ha'.add hs'
      rw [Pi.add_def] at hadd
      simpa only [Finset.sum_insert ha] using hadd

private lemma strip_fourier_decomp (dir : Fin 2) {L : ℝ} (u : LatticeL2 2)
    (hsupp : ∀ x : ℤ × ℤ, L < |(coordAt dir x : ℝ)| → u x = 0) :
    let I : Finset ℤ := Finset.Icc (-(⌊L⌋₊ : ℤ)) (⌊L⌋₊ : ℤ)
    ∃ g : ℤ → Fin 2 → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
      (∑ n ∈ I, (‖g n 0‖ ^ 2 + ‖g n 1‖ ^ 2) ≤ ‖u‖ ^ 2) ∧
      ∀ j : Fin 2, ((haldaneFourierEquiv u j : TorusL2) : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
        fun t ↦ ∑ n ∈ I, fourier n (t dir) * (g n j : UnitAddCircle → ℂ) (t (otherDir dir)) := by
  classical
  intro I
  have hu2 : Summable fun x : ℤ × ℤ ↦ ‖u x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using u.2.summable (by norm_num)
  have hu_norm : ‖u‖ ^ 2 = ∑' x : ℤ × ℤ, ‖u x‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  have hseq_mem (n : ℤ) (j : Fin 2) :
      Memℓp (fun m : ℤ ↦ u (pairOf dir (-n) (-m)) j) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
    have hinj : Function.Injective (fun m : ℤ ↦ pairOf dir (-n) (-m)) := fun a b hab ↦ by
      fin_cases dir <;> simp_all [pairOf]
    have hle (m : ℤ) :
        ‖u (pairOf dir (-n) (-m)) j‖ ^ (2 : ℝ) ≤ ‖u (pairOf dir (-n) (-m))‖ ^ 2 := by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ j) 2
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hu2.comp_injective hinj)
  let g (n : ℤ) (j : Fin 2) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    fourierBasis.repr.symm ⟨fun m ↦ u (pairOf dir (-n) (-m)) j, hseq_mem n j⟩
  have hg_coeff (n : ℤ) (j : Fin 2) (m : ℤ) :
      fourierCoeff (g n j : UnitAddCircle → ℂ) m = u (pairOf dir (-n) (-m)) j := by
    rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  have hg_norm (n : ℤ) (j : Fin 2) :
      ‖g n j‖ ^ 2 = ∑' m : ℤ, ‖u (pairOf dir (-n) (-m)) j‖ ^ 2 := by
    dsimp [g]; rw [LinearIsometryEquiv.norm_map]
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
        (⟨fun m ↦ u (pairOf dir (-n) (-m)) j, hseq_mem n j⟩ : lp (fun _ : ℤ ↦ ℂ) 2)
  refine ⟨g, ?_, ?_⟩
  · have hsum_pair : Summable fun p : ℤ × ℤ ↦ ‖u (pairEquiv dir p)‖ ^ 2 :=
      (pairEquiv dir).summable_iff.2 hu2
    have hsum_row (n : ℤ) : Summable fun m : ℤ ↦ ‖u (pairEquiv dir (n, m))‖ ^ 2 :=
      ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hsum_pair).1 n
    have hsum_outer : Summable fun n : ℤ ↦ ∑' m : ℤ, ‖u (pairEquiv dir (n, m))‖ ^ 2 :=
      ((summable_prod_of_nonneg (fun _ ↦ by positivity)).1 hsum_pair).2
    have hn_eq (n : ℤ) :
        ‖g n 0‖ ^ 2 + ‖g n 1‖ ^ 2 = ∑' m : ℤ, ‖u (pairEquiv dir (n, m))‖ ^ 2 := by
      have hsj (j : Fin 2) : Summable fun m : ℤ ↦ ‖u (pairEquiv dir (n, m)) j‖ ^ 2 := by
        simpa [pairEquiv] using
          (hseq_mem n j).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      rw [hg_norm n 0, hg_norm n 1]
      change (∑' m : ℤ, ‖u (pairEquiv dir (n, m)) 0‖ ^ 2) +
        (∑' m : ℤ, ‖u (pairEquiv dir (n, m)) 1‖ ^ 2) = _
      rw [← (hsj 0).tsum_add (hsj 1)]
      exact tsum_congr fun m ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    calc ∑ n ∈ I, (‖g n 0‖ ^ 2 + ‖g n 1‖ ^ 2)
        = ∑ n ∈ I, ∑' m : ℤ, ‖u (pairEquiv dir (n, m))‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ hn_eq n
      _ ≤ ∑' n : ℤ, ∑' m : ℤ, ‖u (pairEquiv dir (n, m))‖ ^ 2 :=
          hsum_outer.sum_le_tsum I (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity)
      _ = ∑' p : ℤ × ℤ, ‖u (pairEquiv dir p)‖ ^ 2 := (hsum_pair.tsum_prod).symm
      _ = ‖u‖ ^ 2 := by rw [(pairEquiv dir).tsum_eq fun x ↦ ‖u x‖ ^ 2, hu_norm]
  · intro j
    let F (n : ℤ) (t : UnitAddTorus (Fin 2)) : ℂ :=
      fourier n (t dir) * (g n j : UnitAddCircle → ℂ) (t (otherDir dir))
    have hF_mem (n : ℤ) : MemLp (F n) 2 volume := by
      have hg_eval : MemLp (fun t : UnitAddTorus (Fin 2) ↦
          (g n j : UnitAddCircle → ℂ) (t (otherDir dir))) 2 volume :=
        (Lp.memLp (g n j)).comp_measurePreserving (measurePreserving_eval_torus (otherDir dir))
      have haesm : AEStronglyMeasurable (F n) volume :=
        ((fourier n).continuous.comp (continuous_apply dir)).aestronglyMeasurable.mul
          hg_eval.aestronglyMeasurable
      refine MemLp.of_le_mul (c := 1) hg_eval haesm (.of_forall fun t ↦ ?_)
      rw [one_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    have hsum_mem : MemLp (fun t : UnitAddTorus (Fin 2) ↦ ∑ n ∈ I, F n t) 2 volume :=
      memLp_sum_finset volume I F fun n _ ↦ hF_mem n
    let fSum : TorusL2 := hsum_mem.toLp _
    have hcoeff_eq : haldaneFourierEquiv u j = fSum := by
      refine mFourierCoeff_torus_eq_iff _ _ fun k ↦ ?_
      rw [mFourierCoeff_haldaneFourierEquiv,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have h_int_eq :
          ∫ t : UnitAddTorus (Fin 2), mFourier (-k) t • (fSum : UnitAddTorus (Fin 2) → ℂ) t =
          ∫ t : UnitAddTorus (Fin 2), ∑ n ∈ I, mFourier (-k) t * F n t := by
        refine integral_congr_ae <| (hsum_mem.coeFn_toLp).mono fun t ht ↦ ?_
        dsimp only at ht ⊢; rw [ht, smul_eq_mul, Finset.mul_sum]
      have hint (n : ℤ) :
          Integrable (fun t : UnitAddTorus (Fin 2) ↦ mFourier (-k) t * F n t) volume := by
        have hmem_prod :
            MemLp (fun t : UnitAddTorus (Fin 2) ↦ mFourier (-k) t * F n t) 2 volume :=
          MemLp.of_le_mul (c := 1) (hF_mem n)
            ((mFourier (-k)).continuous.aestronglyMeasurable.mul
              (hF_mem n).aestronglyMeasurable)
            (.of_forall fun t ↦ by
              have hm : ‖mFourier (-k) t‖ = 1 := by
                simp [mFourier, Fin.prod_univ_two, fourier_apply, Circle.norm_coe]
              rw [one_mul, norm_mul, hm, one_mul])
        exact hmem_prod.integrable one_le_two
      rw [h_int_eq, integral_finsetSum I fun n _ ↦ hint n]
      have hterm (n : ℤ) :
          ∫ t : UnitAddTorus (Fin 2), mFourier (-k) t * F n t =
            if k dir = n then u (pairOf dir (-k dir) (-k (otherDir dir))) j else 0 := by
        let hf (i : Fin 2) (θ : UnitAddCircle) : ℂ :=
          if i = dir then fourier (-k dir) θ * fourier n θ
          else fourier (-k (otherDir dir)) θ * (g n j : UnitAddCircle → ℂ) θ
        have hprod_eq (t : UnitAddTorus (Fin 2)) :
            mFourier (-k) t * F n t = ∏ i : Fin 2, hf i (t i) := by
          fin_cases dir <;> simp [hf, F, otherDir, mFourier, Fin.prod_univ_two] <;> ring
        simp_rw [hprod_eq]
        rw [torusVolEq_strip, MeasureTheory.integral_fin_nat_prod_eq_prod]
        have hdir_int : (∫ θ : UnitAddCircle, hf dir θ ∂AddCircle.haarAddCircle) =
            if k dir = n then 1 else 0 := by
          have hfdir : (fun θ : UnitAddCircle ↦ hf dir θ) =
              fun θ ↦ fourier (-k dir) θ • fourier n θ := by
            ext θ; simp [hf, smul_eq_mul]
          rw [hfdir]
          change fourierCoeff (fourier n) (k dir) = _
          rw [fourierCoeff_fourier, Pi.single_apply]
        have hoth_int : (∫ φ : UnitAddCircle, hf (otherDir dir) φ ∂AddCircle.haarAddCircle) =
            u (pairOf dir (-n) (-k (otherDir dir))) j := by
          have hne : otherDir dir ≠ dir := by fin_cases dir <;> simp [otherDir]
          have hfoth : (fun φ : UnitAddCircle ↦ hf (otherDir dir) φ) =
              fun φ ↦ fourier (-k (otherDir dir)) φ • (g n j : UnitAddCircle → ℂ) φ := by
            ext φ; simp [hf, hne, smul_eq_mul]
          rw [hfoth]
          exact hg_coeff n j (k (otherDir dir))
        have hfin : (∏ i : Fin 2, ∫ θ : UnitAddCircle, hf i θ ∂AddCircle.haarAddCircle) =
            (∫ θ : UnitAddCircle, hf dir θ ∂AddCircle.haarAddCircle) *
              (∫ φ : UnitAddCircle, hf (otherDir dir) φ ∂AddCircle.haarAddCircle) := by
          fin_cases dir
          · simp [otherDir, Fin.prod_univ_two]
          · conv_lhs => rw [Fin.prod_univ_two, mul_comm]
            simp [otherDir]
        rw [hfin, hdir_int, hoth_int]
        split_ifs with hkn
        · rw [hkn, one_mul]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
      by_cases hmem : k dir ∈ I
      · rw [Finset.sum_eq_single (k dir)
            (fun n _ hne ↦ by split_ifs with h <;> [exact absurd h.symm hne; rfl])
            (fun h ↦ absurd hmem h)]
        split_ifs with h
        · rw [neg_coord_eq_pairOf dir k]
        · exact absurd rfl h
      · rw [Finset.sum_eq_zero fun n hn ↦ by
          split_ifs with h <;> [exact absurd (h ▸ hn) hmem; rfl]]
        have hgt : ⌊L⌋₊ < (k dir).natAbs := by
          by_contra hle
          have hle' : (k dir).natAbs ≤ ⌊L⌋₊ := not_lt.1 hle
          exact hmem (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have hLlt : L < |(coordAt dir (-k 0, -k 1) : ℝ)| := by
          have hca : coordAt dir (-k 0, -k 1) = -k dir := by
            fin_cases dir <;> simp [coordAt]
          rw [hca, Int.cast_neg, abs_neg, ← Int.cast_abs, ← Int.natCast_natAbs,
            Int.cast_natCast]
          exact (Nat.lt_floor_add_one L).trans_le (by exact_mod_cast hgt)
        exact congrArg (fun v : FiberSpace 2 ↦ v j) (hsupp (-k 0, -k 1) hLlt)
    rw [hcoeff_eq]
    exact hsum_mem.coeFn_toLp

private lemma norm_ringInverse_haldane_strip_sq {s σ : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (hσ : σ = 1 ∨ σ = -1) (H : LatticeL2 2 →L[ℂ] LatticeL2 2) (hunit : IsUnit H)
    (hconj : haldaneFourierEquiv.conjStarAlgEquiv H = haldaneFourierSymbolOp s σ)
    {lam₀ μ₀ : ℝ} (hlam0 : 0 < lam₀)
    (hlam : ∀ ξ : Fin 2 → ℝ, lam₀ * s ≤ haldaneLambda s ξ)
    (hmu0 : 0 < μ₀)
    (hmu : ∀ ξ : Fin 2 → ℝ, (∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi) →
      μ₀ * min ‖ξ - diracPointPlus‖ ‖ξ - diracPointMinus‖ ≤ ‖haldaneOmega ξ‖)
    {L : ℝ} (hL : 0 < L) (dir : Fin 2) (u : LatticeL2 2)
    (hsupp : ∀ x : ℤ × ℤ, L < |(coordAt dir x : ℝ)| → u x = 0) :
    ‖Ring.inverse H u‖ ^ 2 ≤ ((2 * Real.pi * μ₀)⁻¹ ^ 2 + 8 * lam₀⁻¹ ^ 2) *
      ((L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3)) ^ 2 * ‖u‖ ^ 2 := by
  let v := Ring.inverse H u
  let w := haldaneFourierEquiv v
  let uhat := haldaneFourierEquiv u
  have hv_eq : H v = u := by
    have h := congrArg (· u) (Ring.mul_inverse_cancel H hunit)
    simpa [v] using h
  have hsym_eq : haldaneFourierSymbolOp s σ w = uhat := by
    have h := congrArg (· w) hconj.symm
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      haldaneFourierEquiv.symm_apply_apply, hv_eq] at h
  have hpt : ∀ᵐ t : UnitAddTorus (Fin 2) ∂volume,
      ‖(uhat 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 + ‖(uhat 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 =
      haldaneLambda s ((2 * Real.pi) • fun i ↦
        (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ)) ^ 2 *
        (‖(w 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 +
          ‖(w 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2) := by
    filter_upwards [haldaneFourierSymbolOp_ae s σ w 0,
      haldaneFourierSymbolOp_ae s σ w 1] with t h0 h1
    let x : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ)
    have hsym := haldaneTorusSymbol_apply_coe s σ x
    rw [show (fun i ↦ (x i : UnitAddCircle)) = t from funext fun _ ↦ AddCircle.coe_equivIoc]
      at hsym
    have halg := complex_normSq_symbol_eq (σ * 2 * s * haldaneEta ((2 * Real.pi) • x))
      (haldaneOmega ((2 * Real.pi) • x)) ((w 0 : UnitAddTorus (Fin 2) → ℂ) t)
      ((w 1 : UnitAddTorus (Fin 2) → ℂ) t)
    rw [← hsym_eq]
    simp_rw [← Complex.normSq_eq_norm_sq]
    rw [h0, h1, Fin.sum_univ_two, Fin.sum_univ_two, hsym, haldaneSymbolMatrix_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    push_cast at halg ⊢
    rw [halg]
    simp_rw [Complex.normSq_eq_norm_sq]
    rw [show (σ * 2 * s * haldaneEta ((2 * Real.pi) • x)) ^ 2 +
        ‖haldaneOmega ((2 * Real.pi) • x)‖ ^ 2 = haldaneLambda s ((2 * Real.pi) • x) ^ 2 by
      rw [haldaneLambda_def, Real.sq_sqrt (by positivity)]; rcases hσ with rfl | rfl <;> ring]
  have hs0 : 0 < s := hs.1
  have hpi : 0 < Real.pi := Real.pi_pos
  let A : ℝ := (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3)
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := A⁻¹
  have hδ_pos : 0 < δ := inv_pos.2 hA_pos
  have hA_cube : A ^ 3 = (L + 1) * s ^ (-2 : ℝ) := by
    have hL1 : 0 ≤ L + 1 := by linarith
    have hs_le : 0 ≤ s := hs0.le
    dsimp [A]
    rw [mul_pow, ← Real.rpow_natCast ((L + 1) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hL1,
      ← Real.rpow_natCast (s ^ (-(2 : ℝ) / 3)) 3, ← Real.rpow_mul hs_le]
    norm_num
  let T_δ : Set UnitAddCircle := {θ : UnitAddCircle |
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (-1 / 3)| < δ ∨
    |(AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) - (1 / 3)| < δ}
  let S_dir : Set (UnitAddTorus (Fin 2)) := {t : UnitAddTorus (Fin 2) | t dir ∈ T_δ}
  have hT_meas : MeasurableSet T_δ := by
    have hmeas : Measurable fun θ : UnitAddCircle ↦
        (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ) :=
      continuous_subtype_val.measurable.comp
        (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := -1 / 2)).measurable
    have hEq : T_δ = (fun θ : UnitAddCircle ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ : ℝ)) ⁻¹'
        (Metric.ball (-1 / 3 : ℝ) δ ∪ Metric.ball (1 / 3 : ℝ) δ) := by
      ext θ; simp [T_δ, Real.dist_eq]
    rw [hEq]
    exact (Metric.isOpen_ball.union Metric.isOpen_ball).measurableSet.preimage hmeas
  have hS_meas : MeasurableSet S_dir := hT_meas.preimage (measurable_pi_apply dir)
  let fw : UnitAddTorus (Fin 2) → ℝ := fun t ↦
    ‖(w 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 + ‖(w 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2
  let fu : UnitAddTorus (Fin 2) → ℝ := fun t ↦
    ‖(uhat 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 + ‖(uhat 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2
  have hfw_int : Integrable fw volume :=
    (lp_norm_sq_integrable volume (w 0)).add (lp_norm_sq_integrable volume (w 1))
  have hfu_int : Integrable fu volume :=
    (lp_norm_sq_integrable volume (uhat 0)).add (lp_norm_sq_integrable volume (uhat 1))
  have hsplit : ‖v‖ ^ 2 = (∫ t, S_dirᶜ.indicator fw t) + ∫ t, S_dir.indicator fw t := by
    rw [← haldaneFourierEquiv.norm_map v, fourierSpace_norm_sq_eq w,
      ← integral_add (hfw_int.indicator hS_meas.compl) (hfw_int.indicator hS_meas)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    exact (congrFun (Set.indicator_compl_add_self S_dir fw) t).symm
  have hout_le : ∫ t, S_dirᶜ.indicator fw t ≤ (2 * Real.pi * μ₀)⁻¹ ^ 2 * A ^ 2 * ‖u‖ ^ 2 := by
    have h_ae : S_dirᶜ.indicator fw ≤ᵐ[volume]
        fun t ↦ ((2 * Real.pi * μ₀)⁻¹ ^ 2 * A ^ 2) * fu t := by
      filter_upwards [hpt] with t hpt_t
      by_cases ht : t ∈ S_dirᶜ
      · rw [Set.indicator_of_mem ht]
        have htnot : t dir ∉ T_δ := by simpa [S_dir] using ht
        let x : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ)
        have hxd : δ ≤ |x dir - (-1 / 3)| ∧ δ ≤ |x dir - 1 / 3| := by
          simpa [T_δ, x, not_or] using htnot
        have hx_box : ∀ i, ((2 * Real.pi) • x) i ∈ Set.Icc (-Real.pi) Real.pi := fun i ↦ by
          have hi := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i)).2
          simp only [Pi.smul_apply, smul_eq_mul, x]
          constructor <;> nlinarith [Real.pi_pos, hi.1, hi.2]
        have hdist_dir (ξ₀ : Fin 2 → ℝ) (hξ₀ : ξ₀ = diracPointPlus ∨ ξ₀ = diracPointMinus) :
            2 * Real.pi * δ ≤ ‖(2 * Real.pi) • x - ξ₀‖ := by
          have hpi2 : 0 < 2 * Real.pi := by linarith
          have hcoord : 2 * Real.pi * δ ≤ |((2 * Real.pi) • x - ξ₀) dir| := by
            rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hcases : ξ₀ dir = 2 * Real.pi / 3 ∨ ξ₀ dir = -2 * Real.pi / 3 := by
              rcases hξ₀ with rfl | rfl <;> fin_cases dir <;>
                simp [diracPointPlus_def, diracPointMinus_def]
            rcases hcases with hξd | hξd
            · rw [hξd, show 2 * Real.pi * x dir - 2 * Real.pi / 3 =
                  2 * Real.pi * (x dir - 1 / 3) by ring, abs_mul, abs_of_pos hpi2]
              exact mul_le_mul_of_nonneg_left hxd.2 hpi2.le
            · rw [hξd, show 2 * Real.pi * x dir - -2 * Real.pi / 3 =
                  2 * Real.pi * (x dir - -1 / 3) by ring, abs_mul, abs_of_pos hpi2]
              exact mul_le_mul_of_nonneg_left hxd.1 hpi2.le
          refine hcoord.trans ?_
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm ((2 * Real.pi) • x - ξ₀) dir
        have hω : 2 * Real.pi * μ₀ * δ ≤ haldaneLambda s ((2 * Real.pi) • x) := by
          calc 2 * Real.pi * μ₀ * δ
              = μ₀ * (2 * Real.pi * δ) := by ring
            _ ≤ μ₀ * min ‖(2 * Real.pi) • x - diracPointPlus‖
                  ‖(2 * Real.pi) • x - diracPointMinus‖ :=
                mul_le_mul_of_nonneg_left (le_min (hdist_dir _ (.inl rfl))
                  (hdist_dir _ (.inr rfl))) hmu0.le
            _ ≤ ‖haldaneOmega ((2 * Real.pi) • x)‖ := hmu _ hx_box
            _ ≤ haldaneLambda s ((2 * Real.pi) • x) := by
                rw [haldaneLambda_def]
                exact Real.le_sqrt_of_sq_le
                  (by nlinarith [sq_nonneg (2 * s * haldaneEta ((2 * Real.pi) • x))])
        have hsq : (2 * Real.pi * μ₀ * δ) ^ 2 ≤ haldaneLambda s ((2 * Real.pi) • x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hω 2
        have hpos_sq : 0 < (2 * Real.pi * μ₀ * δ) ^ 2 := by positivity
        have hmul_le : (2 * Real.pi * μ₀ * δ) ^ 2 * fw t ≤ fu t := by
          dsimp [fu]
          rw [hpt_t]
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
        have hc : ((2 * Real.pi * μ₀ * δ) ^ 2)⁻¹ = (2 * Real.pi * μ₀)⁻¹ ^ 2 * A ^ 2 := by
          dsimp [δ]; rw [mul_pow, mul_inv]; simp only [← inv_pow, inv_inv]
        rw [← hc]
        exact (le_inv_mul_iff₀ hpos_sq).2 hmul_le
      · rw [Set.indicator_of_notMem ht]
        exact mul_nonneg (by positivity) (by positivity)
    refine (integral_mono_ae (hfw_int.indicator hS_meas.compl)
      (hfu_int.const_mul _) h_ae).trans_eq ?_
    rw [integral_const_mul, ← fourierSpace_norm_sq_eq uhat, haldaneFourierEquiv.norm_map u]
  have hin_le : ∫ t, S_dir.indicator fw t ≤ 8 * lam₀⁻¹ ^ 2 * A ^ 2 * ‖u‖ ^ 2 := by
    let I : Finset ℤ := Finset.Icc (-(⌊L⌋₊ : ℤ)) (⌊L⌋₊ : ℤ)
    obtain ⟨g, hg_norm, hg_ae⟩ := strip_fourier_decomp dir u hsupp
    let G (φ : UnitAddCircle) : ℝ :=
      ∑ n ∈ I, (‖(g n 0 : UnitAddCircle → ℂ) φ‖ ^ 2 + ‖(g n 1 : UnitAddCircle → ℂ) φ‖ ^ 2)
    have hG_int : Integrable G AddCircle.haarAddCircle :=
      integrable_finsetSum I fun n _ ↦
        (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 0)).add
          (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 1))
    have hG_val : ∫ φ : UnitAddCircle, G φ ∂AddCircle.haarAddCircle ≤ ‖u‖ ^ 2 := by
      dsimp [G]
      rw [integral_finsetSum (f := fun n φ ↦
          ‖(g n 0 : UnitAddCircle → ℂ) φ‖ ^ 2 + ‖(g n 1 : UnitAddCircle → ℂ) φ‖ ^ 2) I
        fun n _ ↦ (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 0)).add
          (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 1))]
      refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hg_norm
      rw [integral_add (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 0))
          (lp_norm_sq_integrable AddCircle.haarAddCircle (g n 1)),
        ← lp_norm_sq_eq_integral AddCircle.haarAddCircle (g n 0),
        ← lp_norm_sq_eq_integral AddCircle.haarAddCircle (g n 1)]
    let P (t : UnitAddTorus (Fin 2)) : ℝ :=
      T_δ.indicator (fun _ ↦ (1 : ℝ)) (t dir) * G (t (otherDir dir))
    have hP_int : Integrable P volume := by
      let hf (i : Fin 2) (θ : UnitAddCircle) : ℝ :=
        if i = dir then T_δ.indicator (fun _ ↦ (1 : ℝ)) θ else G θ
      have hP_eq : P = fun t : UnitAddTorus (Fin 2) ↦ ∏ i : Fin 2, hf i (t i) := by
        ext t; fin_cases dir
        · simp [P, hf, otherDir, Fin.prod_univ_two]
        · conv_rhs => rw [Fin.prod_univ_two, mul_comm]
          simp [P, hf, otherDir]
      rw [hP_eq]
      rw [torusVolEq_strip]
      have hfi (i : Fin 2) : Integrable (hf i) AddCircle.haarAddCircle := by
        fin_cases dir <;> fin_cases i <;>
          first
          | exact (integrable_const (1 : ℝ)).indicator hT_meas
          | exact hG_int
      exact MeasureTheory.Integrable.fintype_prod hfi
    have h_ae : S_dir.indicator fw ≤ᵐ[volume]
        fun t ↦ (lam₀ * s)⁻¹ ^ 2 * (I.card : ℝ) * P t := by
      filter_upwards [hpt, hg_ae 0, hg_ae 1] with t hpt_t hg0 hg1
      by_cases ht : t ∈ S_dir
      · rw [Set.indicator_of_mem ht]
        have htdir : t dir ∈ T_δ := ht
        have hlam_bd := hlam ((2 * Real.pi) • fun i ↦
          (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ))
        have hlam_sq : (lam₀ * s) ^ 2 ≤ haldaneLambda s
            ((2 * Real.pi) • fun i ↦ (AddCircle.equivIoc (1 : ℝ) (-1 / 2) (t i) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlam_bd 2
        have hj_bd (j : Fin 2) (hgj : ((uhat j : TorusL2) : UnitAddTorus (Fin 2) → ℂ) t =
            ∑ n ∈ I, fourier n (t dir) * (g n j : UnitAddCircle → ℂ) (t (otherDir dir))) :
            ‖(uhat j : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 ≤
              (I.card : ℝ) * ∑ n ∈ I, ‖(g n j : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 := by
          rw [hgj]
          calc ‖∑ n ∈ I, fourier n (t dir) * (g n j : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2
              ≤ (∑ n ∈ I, ‖fourier n (t dir) *
                  (g n j : UnitAddCircle → ℂ) (t (otherDir dir))‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ = (∑ n ∈ I, ‖(g n j : UnitAddCircle → ℂ) (t (otherDir dir))‖) ^ 2 := by
                congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
                  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
            _ ≤ (I.card : ℝ) * ∑ n ∈ I, ‖(g n j : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 :=
                sq_sum_le_card_mul_sum_sq
        have hfu_le : fu t ≤ (I.card : ℝ) * P t := by
          have hP_val : P t = G (t (otherDir dir)) := by
            simp [P, htdir]
          rw [hP_val, Finset.mul_sum]
          dsimp [fu, G]
          have h0 := hj_bd 0 hg0
          have h1 := hj_bd 1 hg1
          calc ‖(uhat 0 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2 +
                ‖(uhat 1 : UnitAddTorus (Fin 2) → ℂ) t‖ ^ 2
              ≤ (I.card : ℝ) * ∑ n ∈ I, ‖(g n 0 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 +
                  (I.card : ℝ) * ∑ n ∈ I, ‖(g n 1 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 :=
                add_le_add h0 h1
            _ = (I.card : ℝ) * ∑ n ∈ I, (‖(g n 0 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 +
                  ‖(g n 1 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2) := by
                rw [← mul_add, ← Finset.sum_add_distrib]
            _ = ∑ n ∈ I, (I.card : ℝ) * (‖(g n 0 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2 +
                  ‖(g n 1 : UnitAddCircle → ℂ) (t (otherDir dir))‖ ^ 2) := Finset.mul_sum _ _ _
        have hpos_sq : 0 < (lam₀ * s) ^ 2 := by positivity
        have hmul_le : (lam₀ * s) ^ 2 * fw t ≤ (I.card : ℝ) * P t := by
          refine le_trans ?_ hfu_le
          dsimp [fu]
          rw [hpt_t]
          exact mul_le_mul_of_nonneg_right hlam_sq (by positivity)
        rw [mul_assoc, inv_pow]
        exact (le_inv_mul_iff₀ hpos_sq).2 hmul_le
      · rw [Set.indicator_of_notMem ht]
        exact mul_nonneg (by positivity) (by
          dsimp [P]; exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hP_int_eq : ∫ t, P t =
        AddCircle.haarAddCircle.real T_δ * ∫ φ : UnitAddCircle, G φ ∂AddCircle.haarAddCircle := by
      let hf (i : Fin 2) (θ : UnitAddCircle) : ℝ :=
        if i = dir then T_δ.indicator (fun _ ↦ (1 : ℝ)) θ else G θ
      have hP_eq (t : UnitAddTorus (Fin 2)) : P t = ∏ i : Fin 2, hf i (t i) := by
        fin_cases dir
        · simp [P, hf, otherDir, Fin.prod_univ_two]
        · conv_rhs => rw [Fin.prod_univ_two, mul_comm]
          simp [P, hf, otherDir]
      simp_rw [hP_eq]
      rw [torusVolEq_strip, MeasureTheory.integral_fin_nat_prod_eq_prod]
      have hfin : (∏ i : Fin 2, ∫ θ : UnitAddCircle, hf i θ ∂AddCircle.haarAddCircle) =
          (∫ θ : UnitAddCircle, hf dir θ ∂AddCircle.haarAddCircle) *
            (∫ φ : UnitAddCircle, hf (otherDir dir) φ ∂AddCircle.haarAddCircle) := by
        fin_cases dir
        · simp [otherDir, Fin.prod_univ_two]
        · conv_lhs => rw [Fin.prod_univ_two, mul_comm]
          simp [otherDir]
      have hne : otherDir dir ≠ dir := by fin_cases dir <;> simp [otherDir]
      rw [hfin]
      simp only [hf, ↓reduceIte, hne]
      rw [show (fun θ ↦ T_δ.indicator (fun _ ↦ (1 : ℝ)) θ) = T_δ.indicator 1 from rfl,
        MeasureTheory.integral_indicator_one hT_meas]
    have hcard_le : (I.card : ℝ) ≤ 2 * (L + 1) := by
      have hcc : I.card = 2 * ⌊L⌋₊ + 1 := by
        dsimp [I]
        rw [Int.card_Icc]
        omega
      rw [hcc]; push_cast
      linarith [Nat.floor_le hL.le]
    have hball := haarAddCircle_two_balls_le δ hδ_pos.le
    calc ∫ t, S_dir.indicator fw t
        ≤ ∫ t, (lam₀ * s)⁻¹ ^ 2 * (I.card : ℝ) * P t :=
          integral_mono_ae (hfw_int.indicator hS_meas) ((hP_int.const_mul _)) h_ae
      _ = (lam₀ * s)⁻¹ ^ 2 * (I.card : ℝ) * ∫ t, P t := integral_const_mul _ _
      _ = (lam₀ * s)⁻¹ ^ 2 * (I.card : ℝ) *
            (AddCircle.haarAddCircle.real T_δ *
              ∫ φ : UnitAddCircle, G φ ∂AddCircle.haarAddCircle) := by
          rw [hP_int_eq]
      _ ≤ (lam₀ * s)⁻¹ ^ 2 * (2 * (L + 1)) * (4 * δ * ‖u‖ ^ 2) := by
          have hG0 : 0 ≤ ∫ φ : UnitAddCircle, G φ ∂AddCircle.haarAddCircle :=
            integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by positivity))
            (mul_le_mul hball hG_val hG0 (by positivity))
            (mul_nonneg MeasureTheory.measureReal_nonneg hG0) (by positivity)
      _ = 8 * lam₀⁻¹ ^ 2 * ((L + 1) * s ^ (-2 : ℝ) * δ) * ‖u‖ ^ 2 := by
          rw [Real.rpow_neg hs.1.le, Real.rpow_two]; ring
      _ = 8 * lam₀⁻¹ ^ 2 * A ^ 2 * ‖u‖ ^ 2 := by
          rw [← hA_cube, show δ = A⁻¹ from rfl,
            show A ^ 3 * A⁻¹ = A ^ 2 by field_simp [hA_pos.ne']]
  calc ‖Ring.inverse H u‖ ^ 2
      = (∫ t, S_dirᶜ.indicator fw t) + ∫ t, S_dir.indicator fw t := hsplit
    _ ≤ (2 * Real.pi * μ₀)⁻¹ ^ 2 * A ^ 2 * ‖u‖ ^ 2 +
          8 * lam₀⁻¹ ^ 2 * A ^ 2 * ‖u‖ ^ 2 := add_le_add hout_le hin_le
    _ = ((2 * Real.pi * μ₀)⁻¹ ^ 2 + 8 * lam₀⁻¹ ^ 2) *
          ((L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3)) ^ 2 * ‖u‖ ^ 2 := by
        dsimp [A]; ring

/-! ### 2. Strip-Localized Inverse Bounds, $L \ge 1$ Specialization, and $L \to 0^+$ Disproof -/

private lemma exists_const_norm_ringInverse_haldaneHPos_strip (dir : Fin 2) :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(coordAt dir x : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHPos s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by
  obtain ⟨lam₀, hlam0, hlam⟩ := exists_pos_haldaneLambda_ge
  obtain ⟨μ₀, hmu0, hmu⟩ := exists_pos_haldaneOmega_ge_dist
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨Real.sqrt ((2 * Real.pi * μ₀)⁻¹ ^ 2 + 8 * lam₀⁻¹ ^ 2),
    Real.sqrt_pos.2 (by positivity), fun s hs L hL u hsupp ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have hsq := norm_ringInverse_haldane_strip_sq hs (Or.inl rfl) (haldaneHPos s)
    (isUnit_haldaneHPos hs) (haldaneFourierEquiv_conj_haldaneHPos s) hlam0 (hlam s hs)
    hmu0 hmu hL dir u hsupp
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg u)]
  ring

private lemma exists_const_norm_ringInverse_haldaneHNeg_strip (dir : Fin 2) :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(coordAt dir x : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHNeg s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by
  obtain ⟨lam₀, hlam0, hlam⟩ := exists_pos_haldaneLambda_ge
  obtain ⟨μ₀, hmu0, hmu⟩ := exists_pos_haldaneOmega_ge_dist
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨Real.sqrt ((2 * Real.pi * μ₀)⁻¹ ^ 2 + 8 * lam₀⁻¹ ^ 2),
    Real.sqrt_pos.2 (by positivity), fun s hs L hL u hsupp ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have hsq := norm_ringInverse_haldane_strip_sq hs (Or.inr rfl) (haldaneHNeg s)
    (isUnit_haldaneHNeg hs) (haldaneFourierEquiv_conj_haldaneHNeg s) hlam0 (hlam s hs)
    hmu0 hmu hL dir u hsupp
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg u)]
  ring

/-- Repaired strip-localized inverse bound for $H_+(s)$ on horizontal strips
$\mathbb{Z} \times [-L, L]$ (`\label{lemma: H_+_inv_lower_bound}`), replacing $L^{1/3}$ by
$(L + 1)^{1/3}$ for all $L > 0$. -/
theorem exists_const_norm_ringInverse_haldaneHPos_strip_y_le :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.2 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHPos s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ :=
  exists_const_norm_ringInverse_haldaneHPos_strip 1

/-- Repaired strip-localized inverse bound for $H_+(s)$ on vertical strips
$[-L, L] \times \mathbb{Z}$, valid for all $L > 0$. -/
theorem exists_const_norm_ringInverse_haldaneHPos_strip_x_le :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.1 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHPos s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ :=
  exists_const_norm_ringInverse_haldaneHPos_strip 0

/-- Repaired strip-localized inverse bound for $H_-(s)$ on horizontal strips
$\mathbb{Z} \times [-L, L]$, valid for all $L > 0$. -/
theorem exists_const_norm_ringInverse_haldaneHNeg_strip_y_le :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.2 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHNeg s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ :=
  exists_const_norm_ringInverse_haldaneHNeg_strip 1

/-- Repaired strip-localized inverse bound for $H_-(s)$ on vertical strips
$[-L, L] \times \mathbb{Z}$, valid for all $L > 0$. -/
theorem exists_const_norm_ringInverse_haldaneHNeg_strip_x_le :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.1 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHNeg s) u‖ ≤
        C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ :=
  exists_const_norm_ringInverse_haldaneHNeg_strip 0

/-- Specialization of the strip-localized inverse bound for $H_+(s)$ to $L \ge 1$, matching the
$C_0' L^{1/3} s^{-2/3} \|u\|$ bound stated in `\label{lemma: H_+_inv_lower_bound}`. -/
theorem exists_const_norm_ringInverse_haldaneHPos_strip_y_le_of_one_le :
    ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L : ℝ, 1 ≤ L → ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.2 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHPos s) u‖ ≤
        C₀ * L ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_const_norm_ringInverse_haldaneHPos_strip_y_le
  refine ⟨C₀ * (2 : ℝ) ^ ((1 : ℝ) / 3), by positivity, fun s hs L hL u hsupp ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  have h1 := hbd s hs L (by linarith) u hsupp
  have hrpow : (L + 1) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow zero_le_two (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  calc ‖Ring.inverse (haldaneHPos s) u‖
      ≤ C₀ * (L + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := h1
    _ ≤ C₀ * ((2 : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3)) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by
        gcongr
    _ = C₀ * (2 : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by ring

private lemma norm_haldaneH0_le : ‖haldaneH0‖ ≤ 6 := by
  have hT (m : ℤ × ℤ) : ‖translateOp 2 m‖ ≤ 1 :=
    translateOp_def 2 m ▸ LinearIsometry.norm_toContinuousLinearMap_le _
  have h1 : ‖(1 : LatticeL2 2 →L[ℂ] LatticeL2 2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hleft (m₁ m₂ : ℤ × ℤ) :
      ‖(1 + translateOp 2 m₁ + translateOp 2 m₂)‖ ≤ 3 :=
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 (hT m₁)))
      (hT m₂))).trans_eq (by norm_num)
  rw [haldaneH0_def]
  refine (norm_add_le _ _).trans ?_
  calc ‖(1 + translateOp 2 e1Vec + translateOp 2 e2Vec) * fiberMulOp eAB‖ +
        ‖(1 + translateOp 2 (-e1Vec) + translateOp 2 (-e2Vec)) * fiberMulOp eBA‖
      ≤ ‖1 + translateOp 2 e1Vec + translateOp 2 e2Vec‖ * ‖fiberMulOp eAB‖ +
          ‖1 + translateOp 2 (-e1Vec) + translateOp 2 (-e2Vec)‖ * ‖fiberMulOp eBA‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ 3 * 1 + 3 * 1 := by
        rw [norm_fiberMulOp, norm_fiberMulOp, norm_eAB, norm_eBA]
        exact add_le_add (by gcongr; exact hleft _ _) (by gcongr; exact hleft _ _)
    _ = 6 := by norm_num

/-- Counterexample disproving the verbatim $L^{1/3}$ estimate of
`\label{lemma: H_+_inv_lower_bound}` for arbitrarily small $L > 0$: testing at $s = 1$,
$u = \delta_{(0,0)} \otimes e_0$, and $L = (1 / (25 C_0))^3$ yields
$\|H_+(1)^{-1} u\| \ge 1/12 > 1/25 = C_0 L^{1/3} \|u\|$. -/
theorem not_lemma_H_pos_inv_lower_bound_all_pos :
    ¬ ∃ C₀ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ u : LatticeL2 2,
      (∀ x : ℤ × ℤ, L < |(x.2 : ℝ)| → u x = 0) →
      ‖Ring.inverse (haldaneHPos s) u‖ ≤ C₀ * L ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖u‖ := by
  rintro ⟨C₀, hC₀, hbd⟩
  let u : LatticeL2 2 := latticeBasis 2 ((0, 0), 0)
  have hu_norm : ‖u‖ = 1 := (latticeBasis 2).orthonormal.norm_eq_one ((0, 0), 0)
  let L : ℝ := (1 / (25 * C₀)) ^ 3
  have hL : 0 < L := by positivity
  have hsupp : ∀ x : ℤ × ℤ, L < |(x.2 : ℝ)| → u x = 0 := fun x hx ↦ by
    have hne : x ≠ (0, 0) := fun h ↦ by subst h; simp at hx; linarith
    dsimp [u]; rw [latticeBasis_apply]
    exact lp.single_apply_ne (E := fun _ : ℤ × ℤ ↦ FiberSpace 2) 2 (0, 0) _ hne
  have hH_norm : ‖haldaneHPos 1‖ ≤ 12 := by
    rw [haldaneHPos_def]
    have hS1 : ‖haldaneS 1‖ ≤ 6 := by simpa using norm_haldaneS_le 1
    linarith [norm_add_le haldaneH0 (haldaneS 1), norm_haldaneH0_le, hS1]
  have hinv_cancel : haldaneHPos 1 (Ring.inverse (haldaneHPos 1) u) = u := by
    have h := congrArg (· u) (Ring.mul_inverse_cancel (haldaneHPos 1)
      (isUnit_haldaneHPos ⟨zero_lt_one, le_rfl⟩))
    simpa using h
  have hlow : 1 ≤ 12 * ‖Ring.inverse (haldaneHPos 1) u‖ := by
    calc (1 : ℝ) = ‖u‖ := hu_norm.symm
      _ = ‖haldaneHPos 1 (Ring.inverse (haldaneHPos 1) u)‖ := by rw [hinv_cancel]
      _ ≤ ‖haldaneHPos 1‖ * ‖Ring.inverse (haldaneHPos 1) u‖ := (haldaneHPos 1).le_opNorm _
      _ ≤ 12 * ‖Ring.inverse (haldaneHPos 1) u‖ :=
          mul_le_mul_of_nonneg_right hH_norm (norm_nonneg _)
  have hup := hbd 1 ⟨zero_lt_one, le_rfl⟩ L hL u hsupp
  have hL_rpow : L ^ ((1 : ℝ) / 3) = 1 / (25 * C₀) := by
    dsimp [L]
    rw [← Real.rpow_natCast (1 / (25 * C₀)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hL_rpow, Real.one_rpow, hu_norm, mul_one, mul_one] at hup
  have hup' : ‖Ring.inverse (haldaneHPos 1) u‖ ≤ 1 / 25 := by
    refine hup.trans_eq ?_
    field_simp [hC₀.ne']
  linarith

/-! ### 3. Invertibility of $H_e$ in Strips (`prop: He_invertible`, Repaired & Scaled) -/

private lemma haldaneHe_eq_haldaneHNeg_add (s : ℝ) (Ω : Set (ℤ × ℤ)) :
    haldaneHe s Ω = haldaneHNeg s +
      (2 : ℂ) • (indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω) := by
  rw [haldaneHe_def, haldaneHPos_def, haldaneHNeg_def]
  have hsub : haldaneS s - (2 : ℂ) • (indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ) =
      -haldaneS s + (2 : ℂ) • (indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω) := by
    have hsplit : indOp 2 Ω * haldaneS s * indOp 2 Ω + indOp 2 Ω * haldaneS s * indOp 2 Ωᶜ =
        indOp 2 Ω * haldaneS s := by
      rw [← mul_add, indOp_add_indOp_compl, mul_one]
    have h1' : haldaneS s = indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω +
        indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ := by
      calc haldaneS s = (indOp 2 Ω + indOp 2 Ωᶜ) * haldaneS s * (indOp 2 Ω + indOp 2 Ωᶜ) := by
            rw [indOp_add_indOp_compl, one_mul, mul_one]
        _ = (indOp 2 Ω * haldaneS s * indOp 2 Ω + indOp 2 Ω * haldaneS s * indOp 2 Ωᶜ) +
              indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ := by
            simp only [add_mul, mul_add]; abel
        _ = indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω +
              indOp 2 Ωᶜ * haldaneS s * indOp 2 Ωᶜ := by rw [hsplit]
    conv_lhs => lhs; rw [h1']
    conv_rhs => lhs; rw [h1']
    module
  rw [add_sub_assoc, hsub, sub_eq_add_neg, add_assoc]

private lemma strip_pert_support (dir : Fin 2) {L : ℝ} (Ω : Set (ℤ × ℤ))
    (hΩ : ∀ x ∈ Ω, |(coordAt dir x : ℝ)| ≤ L) (s : ℝ) (u : LatticeL2 2) (x : ℤ × ℤ)
    (hx : L + 1 < |(coordAt dir x : ℝ)|) :
    ((indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω) u) x = 0 := by
  have hx_not : x ∉ Ω := fun hmem ↦ by linarith [hΩ x hmem]
  have hy_not (d : ℤ × ℤ) (hd : |(coordAt dir d : ℝ)| ≤ 1) : x + d ∉ Ω := fun hmem ↦ by
    have htri : |(coordAt dir x : ℝ)| ≤ |(coordAt dir (x + d) : ℝ)| + |(coordAt dir d : ℝ)| := by
      have hc : (coordAt dir x : ℝ) = (coordAt dir (x + d) : ℝ) - (coordAt dir d : ℝ) := by
        fin_cases dir <;> simp [coordAt]
      rw [hc]
      exact abs_sub _ _
    linarith [hΩ (x + d) hmem]
  have hd_e1 : |(coordAt dir e1Vec : ℝ)| ≤ 1 := by fin_cases dir <;> simp [coordAt, e1Vec_def]
  have hd_neg_e1 : |(coordAt dir (-e1Vec) : ℝ)| ≤ 1 := by
    fin_cases dir <;> simp [coordAt, e1Vec_def]
  have hd_e2 : |(coordAt dir e2Vec : ℝ)| ≤ 1 := by fin_cases dir <;> simp [coordAt, e2Vec_def]
  have hd_neg_e2 : |(coordAt dir (-e2Vec) : ℝ)| ≤ 1 := by
    fin_cases dir <;> simp [coordAt, e2Vec_def]
  have hd_e21 : |(coordAt dir (e2Vec - e1Vec) : ℝ)| ≤ 1 := by
    fin_cases dir <;> simp [coordAt, e1Vec_def, e2Vec_def]
  have hd_e12 : |(coordAt dir (e1Vec - e2Vec) : ℝ)| ≤ 1 := by
    fin_cases dir <;> simp [coordAt, e1Vec_def, e2Vec_def]
  have hind0 (d : ℤ × ℤ) (hd : |(coordAt dir d : ℝ)| ≤ 1) : indOp 2 Ω u (x + d) = 0 := by
    simp [indOp_apply, hy_not d hd]
  have hS0_0 : (haldaneS s (indOp 2 Ω u) x) 0 = 0 := by
    rw [haldaneS_apply_zero]
    have h1 := hind0 e1Vec hd_e1
    have h2 := hind0 (-e1Vec) hd_neg_e1
    have h3 := hind0 (-e2Vec) hd_neg_e2
    have h4 := hind0 e2Vec hd_e2
    have h5 := hind0 (e2Vec - e1Vec) hd_e21
    have h6 := hind0 (e1Vec - e2Vec) hd_e12
    simp only [← sub_eq_add_neg] at h2 h3
    rw [← add_sub_assoc] at h5 h6
    simp [h1, h2, h3, h4, h5, h6]
  have hS0_1 : (haldaneS s (indOp 2 Ω u) x) 1 = 0 := by
    rw [haldaneS_apply_one]
    have h1 := hind0 e1Vec hd_e1
    have h2 := hind0 (-e1Vec) hd_neg_e1
    have h3 := hind0 (-e2Vec) hd_neg_e2
    have h4 := hind0 e2Vec hd_e2
    have h5 := hind0 (e2Vec - e1Vec) hd_e21
    have h6 := hind0 (e1Vec - e2Vec) hd_e12
    simp only [← sub_eq_add_neg] at h2 h3
    rw [← add_sub_assoc] at h5 h6
    simp [h1, h2, h3, h4, h5, h6]
  have hS0 : haldaneS s (indOp 2 Ω u) x = 0 := by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    · simpa using hS0_0
    · simpa using hS0_1
  simp [indOp_apply, hx_not, hS0]

private lemma isUnit_haldaneHe_strip (dir : Fin 2) :
    ∃ ρ₀ > 0, ∀ L > 0, ∀ Ω : Set (ℤ × ℤ), (∀ x ∈ Ω, |(coordAt dir x : ℝ)| ≤ L) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ≤ ρ₀ * (L + 1)⁻¹ → IsUnit (haldaneHe s Ω) := by
  obtain ⟨C₀, hC₀, hneg⟩ := exists_const_norm_ringInverse_haldaneHNeg_strip dir
  refine ⟨(1 / (48 * C₀)) ^ 3 / 2, by positivity, fun L hL Ω hΩ s hs hsle ↦ ?_⟩
  have hs0 : 0 < s := hs.1
  let pert : LatticeL2 2 →L[ℂ] LatticeL2 2 :=
    (2 : ℂ) • (indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω)
  let T : LatticeL2 2 →L[ℂ] LatticeL2 2 := Ring.inverse (haldaneHNeg s) * pert
  have hpert_norm : ‖pert‖ ≤ 24 * s := by
    have hsum_norm : ‖indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω‖ ≤ 12 * s := by
      calc ‖indOp 2 Ω * haldaneS s + indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω‖
          ≤ ‖indOp 2 Ω * haldaneS s‖ + ‖indOp 2 Ωᶜ * haldaneS s * indOp 2 Ω‖ := norm_add_le _ _
        _ ≤ ‖indOp 2 Ω‖ * ‖haldaneS s‖ + ‖indOp 2 Ωᶜ‖ * ‖haldaneS s‖ * ‖indOp 2 Ω‖ := by
            refine add_le_add (opNorm_comp_le _ _) ?_
            exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
              (opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * (6 * s) + 1 * (6 * s) * 1 := by
            have hS : ‖haldaneS s‖ ≤ 6 * s := by
              simpa [abs_of_pos hs0] using norm_haldaneS_le s
            exact add_le_add
              (mul_le_mul (norm_indOp_le_one 2 Ω) hS (norm_nonneg _) zero_le_one)
              (mul_le_mul
                (mul_le_mul (norm_indOp_le_one 2 Ωᶜ) hS (norm_nonneg _) zero_le_one)
                (norm_indOp_le_one 2 Ω) (norm_nonneg _) (by positivity))
        _ = 12 * s := by ring
    dsimp [pert]
    rw [norm_smul, Complex.norm_ofNat]
    linarith
  have hT_norm : ‖T‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    have hsupp : ∀ x : ℤ × ℤ, L + 1 < |(coordAt dir x : ℝ)| → (pert u) x = 0 := fun x hx ↦ by
      dsimp [pert]; rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
        strip_pert_support dir Ω hΩ s u x hx, smul_zero]
    have hinv := hneg s hs (L + 1) (by linarith) (pert u) hsupp
    have hpu : ‖pert u‖ ≤ 24 * s * ‖u‖ :=
      (pert.le_opNorm u).trans (mul_le_mul_of_nonneg_right hpert_norm (norm_nonneg _))
    have hs_pow : s ^ (-(2 : ℝ) / 3) * s = s ^ ((1 : ℝ) / 3) := by
      conv_lhs => rhs; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs0]
      norm_num
    have hLs_bd : ((L + 1 + 1) * s) ^ ((1 : ℝ) / 3) ≤ 1 / (48 * C₀) := by
      have hmul : (L + 1 + 1) * s ≤ (1 / (48 * C₀)) ^ 3 := by
        have h2L : L + 1 + 1 ≤ 2 * (L + 1) := by linarith
        calc (L + 1 + 1) * s
            ≤ 2 * (L + 1) * s := mul_le_mul_of_nonneg_right h2L hs0.le
          _ ≤ 2 * (L + 1) * ((1 / (48 * C₀)) ^ 3 / 2 * (L + 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hsle (by linarith)
          _ = (1 / (48 * C₀)) ^ 3 := by field_simp [(by linarith : L + 1 ≠ 0)]
      calc ((L + 1 + 1) * s) ^ ((1 : ℝ) / 3)
          ≤ ((1 / (48 * C₀)) ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hmul (by norm_num)
        _ = 1 / (48 * C₀) := by
            rw [← Real.rpow_natCast (1 / (48 * C₀)) 3, ← Real.rpow_mul (by positivity)]
            norm_num
    calc ‖T u‖ = ‖Ring.inverse (haldaneHNeg s) (pert u)‖ := rfl
      _ ≤ C₀ * ((L + 1) + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * ‖pert u‖ := hinv
      _ ≤ C₀ * ((L + 1) + 1) ^ ((1 : ℝ) / 3) * s ^ (-(2 : ℝ) / 3) * (24 * s * ‖u‖) :=
          mul_le_mul_of_nonneg_left hpu (by positivity)
      _ = 24 * C₀ * (((L + 1 + 1) ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3)) * ‖u‖) := by
          rw [← hs_pow]; ring
      _ = 24 * C₀ * (((L + 1 + 1) * s) ^ ((1 : ℝ) / 3) * ‖u‖) := by
          rw [Real.mul_rpow (by linarith) hs0.le]
      _ ≤ 24 * C₀ * ((1 / (48 * C₀)) * ‖u‖) := by gcongr
      _ = 1 / 2 * ‖u‖ := by field_simp [hC₀.ne']; ring
  have h1T : IsUnit (1 + T) := by
    have hlt : ‖-T‖ < 1 := by rw [norm_neg]; exact hT_norm.trans_lt (by norm_num)
    simpa [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hlt
  have hHe_eq : haldaneHe s Ω = haldaneHNeg s * (1 + T) := by
    rw [haldaneHe_eq_haldaneHNeg_add, mul_add, mul_one]
    dsimp [T]; rw [← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_haldaneHNeg hs), one_mul]
  rw [hHe_eq]
  exact (isUnit_haldaneHNeg hs).mul h1T

private lemma notMem_spectrum_zero_of_isUnit {H : LatticeL2 2 →L[ℂ] LatticeL2 2} (h : IsUnit H) :
    (0 : ℝ) ∉ spectrum ℝ H := by
  rw [spectrum.notMem_iff, map_zero, zero_sub]; exact h.neg

/-- Invertibility of $H_e(s, \Omega)$ in vertical strips $\Omega \subseteq [-L, L] \times
\mathbb{Z}$ (`\label{prop: He_invertible}`, repaired for all $L > 0$ with $s \le \rho_0 (L +
1)^{-1}$). -/
theorem exists_pos_notMem_spectrum_zero_haldaneHe_strip_x :
    ∃ ρ₀ > 0, ∀ L > 0, ∀ Ω : Set (ℤ × ℤ), (∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ≤ ρ₀ * (L + 1)⁻¹ → (0 : ℝ) ∉ spectrum ℝ (haldaneHe s Ω) :=
  let ⟨ρ₀, hρ₀, h⟩ := isUnit_haldaneHe_strip 0
  ⟨ρ₀, hρ₀, fun L hL Ω hΩ s hs hsle ↦ notMem_spectrum_zero_of_isUnit (h L hL Ω hΩ s hs hsle)⟩

/-- Invertibility of $H_e(s, \Omega)$ in horizontal strips $\Omega \subseteq \mathbb{Z} \times
[-L, L]$ for all $L > 0$ with $s \le \rho_0 (L + 1)^{-1}$. -/
theorem exists_pos_notMem_spectrum_zero_haldaneHe_strip_y :
    ∃ ρ₀ > 0, ∀ L > 0, ∀ Ω : Set (ℤ × ℤ), (∀ x ∈ Ω, |(x.2 : ℝ)| ≤ L) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ≤ ρ₀ * (L + 1)⁻¹ → (0 : ℝ) ∉ spectrum ℝ (haldaneHe s Ω) :=
  let ⟨ρ₀, hρ₀, h⟩ := isUnit_haldaneHe_strip 1
  ⟨ρ₀, hρ₀, fun L hL Ω hΩ s hs hsle ↦ notMem_spectrum_zero_of_isUnit (h L hL Ω hΩ s hs hsle)⟩

/-- Specialization of vertical-strip invertibility of $H_e(s, \Omega)$ to $L \ge 1$, matching
the verbatim threshold $s \le \rho_0' L^{-1}$ in `\label{prop: He_invertible}`. -/
theorem exists_pos_notMem_spectrum_zero_haldaneHe_strip_x_of_one_le :
    ∃ ρ₀ > 0, ∀ L : ℝ, 1 ≤ L → ∀ Ω : Set (ℤ × ℤ), (∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) →
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, s ≤ ρ₀ * L⁻¹ → (0 : ℝ) ∉ spectrum ℝ (haldaneHe s Ω) := by
  obtain ⟨ρ₀, hρ₀, h⟩ := exists_pos_notMem_spectrum_zero_haldaneHe_strip_x
  refine ⟨ρ₀ / 2, by positivity, fun L hL Ω hΩ s hs hsle ↦ h L (by linarith) Ω hΩ s hs ?_⟩
  have hinv : (2 * L)⁻¹ ≤ (L + 1)⁻¹ :=
    (inv_anti₀ (by linarith) (by linarith))
  calc s ≤ (ρ₀ / 2) * L⁻¹ := hsle
    _ = ρ₀ * (2 * L)⁻¹ := by ring
    _ ≤ ρ₀ * (L + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv hρ₀.le

/-- Repaired `\label{prop: He_invertible}` for the unscaled edge operator $H_e$: satisfies
Assumption 2 for all $\nu \in (0, 1/4]$ and has $0 \notin \Sigma(H_e)$ in vertical strips
$\Omega \subseteq [-L, L] \times \mathbb{Z}$ whenever $s \le \rho_0 (L + 1)^{-1}$. -/
theorem prop_He_invertible_repaired :
    ∃ ρ₀ > 0, ∀ ν ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ L > 0, ∀ Ω : Set (ℤ × ℤ),
      (∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Assumption2 ν (haldaneHPos s) (haldaneHNeg s) (haldaneHe s Ω) Ω ∧
        (s ≤ ρ₀ * (L + 1)⁻¹ → (0 : ℝ) ∉ spectrum ℝ (haldaneHe s Ω)) :=
  let ⟨ρ₀, hρ₀, h⟩ := exists_pos_notMem_spectrum_zero_haldaneHe_strip_x
  ⟨ρ₀, hρ₀, fun _ hν L hL Ω hΩ s hs ↦
    ⟨assumption2_haldaneHe hν.1 hν.2 hs Ω, h L hL Ω hΩ s hs⟩⟩

/-- Uniformly rescaled `\label{prop: He_invertible}`: for all $\nu \in (0, 1]$, the rescaled
operator $c_\nu H_e$ satisfies Assumption 2 and has $0 \notin \Sigma(c_\nu H_e)$ in vertical
strips $\Omega \subseteq [-L, L] \times \mathbb{Z}$ whenever $s \le \rho_0 (L + 1)^{-1}$. -/
theorem prop_He_invertible_scaled :
    ∃ ρ₀ > 0, ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∀ L > 0, ∀ Ω : Set (ℤ × ℤ),
      (∀ x ∈ Ω, |(x.1 : ℝ)| ≤ L) → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      Assumption2 ν ((haldaneScale ν : ℂ) • haldaneHPos s)
          ((haldaneScale ν : ℂ) • haldaneHNeg s) ((haldaneScale ν : ℂ) • haldaneHe s Ω) Ω ∧
        (s ≤ ρ₀ * (L + 1)⁻¹ →
          (0 : ℝ) ∉ spectrum ℝ ((haldaneScale ν : ℂ) • haldaneHe s Ω)) := by
  obtain ⟨ρ₀, hρ₀, h⟩ := isUnit_haldaneHe_strip 0
  refine ⟨ρ₀, hρ₀, fun ν hν L hL Ω hΩ s hs ↦
    ⟨assumption2_smul_haldaneHe hν hs Ω, fun hsle ↦ ?_⟩⟩
  have hunit := h L hL Ω hΩ s hs hsle
  have hcu : IsUnit ((haldaneScale ν : ℂ) • (1 : LatticeL2 2 →L[ℂ] LatticeL2 2)) := by
    have hne : (haldaneScale ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (haldaneScale_pos hν.1).ne'
    exact IsUnit.smul (Units.mk0 (haldaneScale ν : ℂ) hne) isUnit_one
  refine notMem_spectrum_zero_of_isUnit ?_
  rw [show (haldaneScale ν : ℂ) • haldaneHe s Ω =
      ((haldaneScale ν : ℂ) • (1 : LatticeL2 2 →L[ℂ] LatticeL2 2)) * haldaneHe s Ω by
    rw [smul_mul_assoc, one_mul]]
  exact hcu.mul hunit

end Papers.arxiv_2311_00918
