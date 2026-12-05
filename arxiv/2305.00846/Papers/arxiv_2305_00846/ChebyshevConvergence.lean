module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.Properties
public import Papers.arxiv_2305_00846.AnalyticTaylor
public import Papers.arxiv_2305_00846.ChebyshevAlgo
public import TauCeti.Analysis.Complex.Laurent.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chebyshev Convergence, ODE Analysis, and Error Bounds

Completes Section 4.2 of Al-Saidi, Kuznetsov, and
Nediak (`arXiv:2305.00846v1`) under standard Lean axioms: the ODE
$A_m F(z) + z F'(z) = (1 - z)^{b_m - 1} f(z)$ (`hasDerivAt_genBetaReg`, `genBetaReg_ode`) using
the complex analytic continuation `genBetaRegComplex` from `AnalyticTaylor`, Bernstein-ellipse
Chebyshev coefficient decay (`chebCoeff_decay_of_analytic_slit`, `chebBetaCoeff_decay`),
pointwise Chebyshev series convergence (`hasSum_chebCoeff_shiftedChebyshevT`,
`hasSum_chebBetaCoeff`), Step 2 Chebyshev–Gauss quadrature error
(`chebAlgoStep2_quadrature_error`), Theorem 2 (`thm_Chebyshev_bound`), and the remark bound for
all $\rho \in (0, 3 + \sqrt{8})$ (`thm_Chebyshev_bound_of_lt`).
-/

public section

namespace Papers.arxiv_2305_00846

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Complex Analytic Continuation on $\mathbb{C} \setminus [1, \infty)$ -/
private lemma cos_map_mem_Icc' (θ : ℝ) : (1 + Real.cos θ) / 4 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
private lemma cos_map_mem_Ioo' {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (1 + Real.cos θ) / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hc1 : -1 < Real.cos θ := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  have hc2 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  exact ⟨by linarith, by linarith⟩
private lemma abs_shiftedChebyshevT_le_one (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |shiftedChebyshevT k z| ≤ 1 := by
  have hcos := Real.cos_arccos (by linarith [hz.1] : -1 ≤ 4 * z - 1) (by linarith [hz.2])
  rw [show z = (1 + Real.cos (Real.arccos (4 * z - 1))) / 4 by linarith, shiftedChebyshevT_cos]
  exact Real.abs_cos_le_one _
private lemma hasSum_split_nat {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] [T2Space α] {f : ℕ → α} {s : α} (hf : HasSum f s) (K : ℕ) :
    s = (∑ i ∈ Finset.range K, f i) + ∑' m : ℕ, f (m + K) :=
  eq_add_of_sub_eq' ((hasSum_nat_add_iff K).mpr (by rwa [sub_add_cancel (a := s)])).tsum_eq.symm
private lemma mem_compl_Ici_one_iff_slitPlane {z : ℂ} :
    z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ)) ↔ 1 - z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  simp only [mem_image, mem_Ici, Complex.ext_iff, Complex.ofReal_re, Complex.ofReal_im,
    mem_union, mem_ofPred_eq, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    zero_sub, neg_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ⟨x, hx, hxr, hxi⟩ ↦ ?_⟩
  · by_cases him : z.im = 0
    · left; have : ¬ (1 ≤ z.re) := fun hre ↦ h ⟨z.re, hre, rfl, him.symm⟩; linarith
    · exact Or.inr him
  · rcases h with hre | him
    · linarith
    · exact him hxi.symm
private lemma ofReal_mem_compl_Ici_one {z : ℝ} (hz : z < 1) :
    (z : ℂ) ∉ (Complex.ofReal '' Set.Ici (1 : ℝ)) := by
  rw [mem_compl_Ici_one_iff_slitPlane, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_mem_slitPlane]; exact sub_pos.mpr hz
private lemma isOpen_compl_Ici_one : IsOpen {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))} := by
  have heq : {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))} =
      (fun z : ℂ ↦ 1 - z) ⁻¹' Complex.slitPlane := by ext z; exact mem_compl_Ici_one_iff_slitPlane
  rw [heq]; exact Complex.isOpen_slitPlane.preimage (by fun_prop)
private noncomputable def genBetaSuccIntegrand {n : ℕ} (a b : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
    genIncompleteBeta (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) x
private lemma genBetaSuccIntegrand_eq {n : ℕ} (a b : Fin (n + 1) → ℝ) {x : ℝ} (hx : 0 < x) :
    genBetaSuccIntegrand a b x =
      x ^ ((∑ i : Fin (n + 1), a i) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
        genBetaReg (Fin.init a) (Fin.init b) x := by
  dsimp [genBetaSuccIntegrand]; rw [genBetaReg_def]
  have hxA : x ^ ((∑ i : Fin (n + 1), a i) - 1) =
      x ^ (∑ i : Fin n, Fin.init a i) * x ^ (a (Fin.last n) - 1) := by
    rw [← Real.rpow_add hx]; congr 1; simp [Fin.sum_univ_castSucc, Fin.init]; ring
  change x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
      genIncompleteBeta (Fin.init a) (Fin.init b) x =
    x ^ ((∑ i : Fin (n + 1), a i) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
      ((x ^ (∑ i : Fin n, Fin.init a i))⁻¹ * genIncompleteBeta (Fin.init a) (Fin.init b) x)
  rw [hxA]; field_simp [(Real.rpow_pos_of_pos hx _).ne']

/-! ### Differential Equation for $\beta(a_1, \dots, a_m; b_1, \dots, b_m \mid z)$ -/
private lemma continuousOn_of_holo_eq {s : Set ℝ} (hs : ∀ z ∈ s, z < 1) {g : ℝ → ℝ} {g_ℂ : ℂ → ℂ}
    (hg_holo : DifferentiableOn ℂ g_ℂ {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))})
    (hg_eq : ∀ z ∈ s, g_ℂ z = (g z : ℂ)) : ContinuousOn g s := by
  have hre : ContinuousOn (fun z : ℝ ↦ (g_ℂ (z : ℂ)).re) s := fun z hz ↦
    (Complex.continuous_re.continuousAt.comp ((hg_holo.continuousOn.continuousAt
        (isOpen_compl_Ici_one.mem_nhds (ofReal_mem_compl_Ici_one (hs z hz)))).comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  exact hre.congr fun z hz ↦ by dsimp only; rw [hg_eq z hz, Complex.ofReal_re]

/-- Explicit derivative of $z \mapsto \beta(a_1, \dots, a_{n+1}; b_1, \dots, b_{n+1} \mid z)$
for $z \in (0, 1)$. -/
theorem hasDerivAt_genBetaReg {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (genBetaReg a b)
      (((1 - z) ^ (b (Fin.last n) - 1) * genBetaReg (Fin.init a) (Fin.init b) z -
        (∑ i, a i) * genBetaReg a b z) / z) z := by
  set A := ∑ i : Fin (n + 1), a i; let φ := genBetaSuccIntegrand a b
  have hf0 : ContinuousOn (genBetaReg (Fin.init a) (Fin.init b)) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_of_holo_eq (s := Set.Ioo (0 : ℝ) 1) (fun _ ht ↦ ht.2)
      (differentiableOn_genBetaRegComplex_compl_Ici fun i ↦ ha i.castSucc)
      (fun _ ht ↦ genBetaRegComplex_eq_genBetaReg (fun i ↦ ha i.castSucc)
        (fun i ↦ hb i.castSucc) ht)
  have hφ_cont : ContinuousOn φ (Set.Ioo (0 : ℝ) 1) :=
    (((ContinuousOn.rpow_const (continuousOn_id (s := Set.Ioo (0 : ℝ) 1))
        fun x hx ↦ Or.inl hx.1.ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_id (s := Set.Ioo (0 : ℝ) 1)))
        fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne')).mul hf0).congr
      (fun x hx ↦ genBetaSuccIntegrand_eq a b hx.1)
  have hφ_int : IntervalIntegrable φ volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨ha (Fin.last n), hb (Fin.last n)⟩).const_mul (genBeta (fun i : Fin n ↦ a i.castSucc)
        (fun i : Fin n ↦ b i.castSucc))).mono' (hφ_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp [φ, genBetaSuccIntegrand]
    have hnonneg := genIncompleteBeta_nonneg (fun i : Fin n ↦ a i.castSucc)
      (fun i : Fin n ↦ b i.castSucc) ⟨hx.1.le, hx.2.le⟩
    have hle_beta : genIncompleteBeta (fun i : Fin n ↦ a i.castSucc)
        (fun i : Fin n ↦ b i.castSucc) x ≤
        genBeta (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) := by
      rw [genBeta_def, genIncompleteBeta_def, genIncompleteBeta_def]
      exact setIntegral_mono_set (integrableOn_genBetaIntegrand_orderedSimplex
          (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc))
        (ae_restrict_of_forall_mem (measurableSet_orderedSimplex n) fun u hu ↦
          genBetaIntegrand_nonneg _ _ hu.1 hu.2.2)
        (Filter.Eventually.of_forall fun u hu ↦ ⟨hu.1, hu.2.1, fun i ↦ (hu.2.2 i).trans hx.2.le⟩)
    have hp1 : 0 ≤ x ^ (a (Fin.last n) - 1) := Real.rpow_nonneg hx.1.le _
    have hp2 : 0 ≤ (1 - x) ^ (b (Fin.last n) - 1) := Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hnonneg)]; nlinarith [mul_nonneg hp1 hp2]
  set c := z / 2; set d := (z + 1) / 2
  have hc_pos : 0 < c := half_pos hz.1; have hcz : c < z := half_lt_self hz.1
  have hzd : z < d := by dsimp [d]; linarith [hz.2]
  have hd_lt : d < 1 := by dsimp [d]; linarith [hz.2]
  have hφ_cd : ContinuousOn φ (Set.uIcc c d) := by
    rw [Set.uIcc_of_le (hcz.trans hzd).le]
    exact hφ_cont.mono fun _ hx ↦ ⟨hc_pos.trans_le hx.1, hx.2.trans_lt hd_lt⟩
  have hhz_mem : z ∈ Set.uIcc c d := by
    rw [Set.uIcc_of_le (hcz.trans hzd).le]; exact ⟨hcz.le, hzd.le⟩
  have hftc : HasDerivAt (fun t ↦ ∫ x in c..t, φ x) (φ z) z :=
    intervalIntegral.integral_hasDerivAt_right
      (hφ_cd.mono (Set.uIcc_subset_uIcc_left hhz_mem)).intervalIntegrable
      (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hz))
  have hd_inc : HasDerivAt (genIncompleteBeta a b) (φ z) z := by
    refine (hftc.const_add (∫ x in (0 : ℝ)..c, φ x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    rw [genIncompleteBeta_succ_eq_integral ha hb ⟨ht.1.le, ht.2.le⟩]
    have hc_mem : c ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hc_pos.le, (hcz.trans hz.2).le⟩
    have ht_mem : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨ht.1.le, ht.2.le⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hφ_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hc_mem))
      (hφ_int.mono_set (Set.uIcc_subset_uIcc hc_mem ht_mem))).symm
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (t ^ A)⁻¹) (-(A * z ^ (A - 1)) / (z ^ A) ^ 2) z :=
    (Real.hasDerivAt_rpow_const (Or.inl hz.1.ne')).inv (Real.rpow_pos_of_pos hz.1 _).ne'
  refine (hd_pow.mul hd_inc).congr_deriv ?_
  have hzA_split : z ^ A = z ^ (A - 1) * z := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring, Real.rpow_add hz.1, Real.rpow_one]
  have hreg_z : genIncompleteBeta a b z = z ^ A * genBetaReg a b z := by
    rw [genBetaReg_def, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hz.1 _).ne']
  rw [show φ z = genBetaSuccIntegrand a b z from rfl, genBetaSuccIntegrand_eq a b hz.1,
    hreg_z, hzA_split]
  field_simp [hz.1.ne', (Real.rpow_pos_of_pos hz.1 _).ne']; ring

/-- First-order linear ODE satisfied by the normalized generalized incomplete beta function
(Equation `diff_eqn_F_f`, line 906):
$A_m F(z) + z F'(z) = (1 - z)^{b_m - 1} f(z)$ for $z \in (0, 1)$. -/
theorem genBetaReg_ode {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i, a i) * genBetaReg a b z + z * deriv (genBetaReg a b) z =
      (1 - z) ^ (b (Fin.last n) - 1) * genBetaReg (Fin.init a) (Fin.init b) z := by
  rw [(hasDerivAt_genBetaReg ha hb hz).deriv]; field_simp [hz.1.ne']; ring

/-! ### Bernstein-Ellipse Chebyshev Coefficient Decay -/
private noncomputable def joukowskyMap (w : ℂ) : ℂ := (w + 1) ^ 2 / (8 * w)
private lemma joukowskyMap_circleMap_one (θ : ℝ) :
    joukowskyMap (circleMap 0 1 θ) = (((1 + Real.cos θ) / 4 : ℝ) : ℂ) := by
  have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
  rw [joukowskyMap, hcm]
  have hne := Complex.exp_ne_zero ((θ : ℂ) * Complex.I)
  have hcos : 2 * Complex.cos (θ : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [Complex.two_cos,
      show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring, Complex.exp_neg]
  push_cast; rw [div_eq_div_iff (mul_ne_zero (by norm_num) hne) (by norm_num)]
  linear_combination -(4 * Complex.exp ((θ : ℂ) * Complex.I)) * hcos - 4 * mul_inv_cancel₀ hne
private lemma three_add_sqrt_eight_pos : 0 < 3 + Real.sqrt 8 := by positivity
private lemma joukowskyMap_notMem_Ici_one {w : ℂ}
    (hw_low : (3 + Real.sqrt 8)⁻¹ < ‖w‖) (hw_high : ‖w‖ < 3 + Real.sqrt 8) :
    joukowskyMap w ∉ (Complex.ofReal '' Set.Ici (1 : ℝ)) := by
  rintro ⟨x, hx, hxw⟩
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr three_add_sqrt_eight_pos) hw_low)
  have hquad : (w + 1) ^ 2 = (x : ℂ) * (8 * w) := by
    have hxw' : (w + 1) ^ 2 / (8 * w) = (x : ℂ) := hxw.symm
    rwa [div_eq_iff (mul_ne_zero (by norm_num) hw_ne)] at hxw'
  set t : ℝ := 4 * x - 1; have ht3 : 3 ≤ t := by dsimp [t]; linarith [show (1 : ℝ) ≤ x from hx]
  have hdisc_ge : 8 ≤ t ^ 2 - 1 := by nlinarith
  set s : ℝ := Real.sqrt (t ^ 2 - 1)
  have hs_ge : Real.sqrt 8 ≤ s := Real.sqrt_le_sqrt hdisc_ge
  have hs_sq : s ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith [ht3])
  have hfac : (w - (t : ℂ) - (s : ℂ)) * (w - (t : ℂ) + (s : ℂ)) = 0 := by
    have hs_sq_c : (s : ℂ) ^ 2 = ((t ^ 2 - 1 : ℝ) : ℂ) := by exact_mod_cast hs_sq
    calc (w - (t : ℂ) - (s : ℂ)) * (w - (t : ℂ) + (s : ℂ))
        = (w - (t : ℂ)) ^ 2 - (s : ℂ) ^ 2 := by ring
      _ = (w + 1) ^ 2 - (x : ℂ) * (8 * w) := by rw [hs_sq_c]; dsimp [t]; push_cast; ring
      _ = 0 := sub_eq_zero.mpr hquad
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · have hw_eq : w = ((t + s : ℝ) : ℂ) := by push_cast; linear_combination hplus
    rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.sqrt_nonneg (t ^ 2 - 1)])]
      at hw_high; linarith
  · have hw_eq : w = ((t - s : ℝ) : ℂ) := by push_cast; linear_combination hminus
    have hprod1 : (t + s) * (t - s) = 1 := by linarith [show t ^ 2 - s ^ 2 = 1 by linarith]
    have htms_pos : 0 < t - s := by
      nlinarith [show 0 < t + s by linarith [three_add_sqrt_eight_pos]]
    rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg htms_pos.le] at hw_low
    have hle_inv : t - s ≤ (3 + Real.sqrt 8)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_right hprod1]; exact inv_anti₀ three_add_sqrt_eight_pos (by linarith)
    linarith
private lemma integral_cos_map_exp_eq {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2))) (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g ((1 + Real.cos θ) / 4) : ℂ) * Complex.exp (-((m : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) =
    ((2 * ∫ u in (0 : ℝ)..Real.pi, g ((1 + Real.cos u) / 4) * Real.cos ((m : ℝ) * u) : ℝ) : ℂ) := by
  have hg_cos_cont : Continuous fun θ : ℝ ↦ (g ((1 + Real.cos θ) / 4) : ℂ) :=
    Complex.continuous_ofReal.comp (hg_cont.comp_continuous (by fun_prop) cos_map_mem_Icc')
  let F_int : ℝ → ℂ := fun θ ↦
    (g ((1 + Real.cos θ) / 4) : ℂ) * Complex.exp (-((m : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))
  let G_int : ℝ → ℂ := fun u ↦
    (g ((1 + Real.cos u) / 4) : ℂ) * Complex.exp (((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I))
  have hF_int : IntervalIntegrable F_int volume 0 Real.pi :=
    (hg_cos_cont.mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have hG_int : IntervalIntegrable G_int volume 0 Real.pi :=
    (hg_cos_cont.mul (by fun_prop)).intervalIntegrable 0 Real.pi
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), F_int θ) =
      (∫ θ in (0 : ℝ)..Real.pi, F_int θ) + ∫ θ in Real.pi..(2 * Real.pi), F_int θ :=
    (intervalIntegral.integral_add_adjacent_intervals hF_int
      ((hg_cos_cont.mul (by fun_prop)).intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl : (∫ θ in Real.pi..(2 * Real.pi), F_int θ) = ∫ u in (0 : ℝ)..Real.pi, G_int u := by
    have hsub := intervalIntegral.integral_comp_sub_left F_int (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only [F_int, G_int]; rw [Real.cos_two_pi_sub]; congr 1
    rw [show -((m : ℤ) : ℂ) * (((2 * Real.pi - u : ℝ) : ℂ) * Complex.I) =
      -(((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) + ((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_int_mul,
      Complex.exp_two_pi_mul_I, one_zpow, inv_one, one_mul]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), F_int θ) = _
  rw [hsplit, hrefl, ← intervalIntegral.integral_add hF_int hG_int]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  dsimp only [F_int, G_int]
  have h2cos : Complex.exp (((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I)) +
      Complex.exp (-((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I)) =
      2 * (Real.cos ((m : ℝ) * u) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.two_cos]; push_cast; ring_nf
  calc F_int u + G_int u = (g ((1 + Real.cos u) / 4) : ℂ) *
        (Complex.exp (((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I)) +
          Complex.exp (-((m : ℤ) : ℂ) * ((u : ℂ) * Complex.I))) := by dsimp [F_int, G_int]; ring
    _ = 2 * (((g ((1 + Real.cos u) / 4) * Real.cos ((m : ℝ) * u) : ℝ) : ℂ)) := by
          rw [h2cos, Complex.ofReal_mul]; ring
private lemma chebCoeff_eq_two_mul_re_circleLaurentCoeff {g : ℝ → ℝ} {g_ℂ : ℂ → ℂ}
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)))
    (hg_eq : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), g_ℂ z = (g z : ℂ)) (k : ℕ) :
    chebCoeff g k =
      2 * (TauCeti.circleLaurentCoeff (fun w ↦ g_ℂ (joukowskyMap w)) 0 1 (k : ℤ)).re := by
  let F_int : ℝ → ℂ := fun θ ↦
    (g ((1 + Real.cos θ) / 4) : ℂ) * Complex.exp (-((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))
  have hstep1 : TauCeti.circleLaurentCoeff (fun w ↦ g_ℂ (joukowskyMap w)) 0 1 (k : ℤ) =
        ((2 * Real.pi)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_int θ := by
    rw [TauCeti.circleLaurentCoeff_def, circleIntegral, smul_eq_mul,
      ← intervalIntegral.integral_const_mul (μ := volume) (2 * (Real.pi : ℂ) * Complex.I)⁻¹ _,
      ← intervalIntegral.integral_const_mul (μ := volume) ((2 * Real.pi)⁻¹ : ℂ) F_int]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [joukowskyMap_circleMap_one, hg_eq _ (cos_map_mem_Icc' θ), deriv_circleMap]
    simp only [circleMap, zero_add, sub_zero, one_mul, Complex.ofReal_one, smul_eq_mul]
    have hexp_ne := Complex.exp_ne_zero ((θ : ℂ) * Complex.I)
    rw [zpow_sub_one₀ hexp_ne, zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show -((k : ℕ) * ((θ : ℂ) * Complex.I)) = -((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I) by
        push_cast; ring]; push_cast
    calc
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) *
          ((Complex.exp (-((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
              (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) * (g ((1 + Real.cos θ) / 4) : ℂ)))
        = (2 * (Real.pi : ℂ))⁻¹ * F_int θ *
          ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Complex.I⁻¹ * Complex.I) := by dsimp [F_int]; rw [mul_inv, mul_inv]; ring
      _ = (2 * (Real.pi : ℂ))⁻¹ * F_int θ := by
          rw [inv_mul_cancel₀ hexp_ne, inv_mul_cancel₀ Complex.I_ne_zero, mul_one, mul_one]
  rw [hstep1, integral_cos_map_exp_eq hg_cont (k : ℤ), Int.cast_natCast]
  have hre : (((2 * Real.pi)⁻¹ : ℂ) * ((2 * ∫ u in (0 : ℝ)..Real.pi,
      g ((1 + Real.cos u) / 4) * Real.cos ((k : ℝ) * u) : ℝ) : ℂ)).re =
      (2 * Real.pi)⁻¹ * (2 * ∫ u in (0 : ℝ)..Real.pi,
        g ((1 + Real.cos u) / 4) * Real.cos ((k : ℝ) * u)) := by norm_cast
  rw [hre, chebCoeff_def]; field_simp [Real.pi_ne_zero]

/-- **Section 4.2 Fact** (lines 856–869): if $g_{\mathbb{C}} : \mathbb{C} \to \mathbb{C}$ is
holomorphic on $\mathbb{C} \setminus [1, \infty)$ and agrees with $g : \mathbb{R} \to \mathbb{R}$
on $[0, 1/2]$, then the shifted Chebyshev coefficients $w_k = \mathrm{chebCoeff}\ g\ k$ satisfy
$w_k = O(\rho^{-k})$ for every $\rho \in (0, 3 + \sqrt{8})$. -/
theorem chebCoeff_decay_of_analytic_slit {g : ℝ → ℝ} {g_ℂ : ℂ → ℂ}
    (hg_holo : DifferentiableOn ℂ g_ℂ {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))})
    (hg_eq : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), g_ℂ z = (g z : ℂ))
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (3 + Real.sqrt 8)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |chebCoeff g k| ≤ C * ρ ^ (-(k : ℤ)) := by
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_of_holo_eq (fun _ hz ↦ by linarith [hz.2]) hg_holo hg_eq
  let H : ℂ → ℂ := fun w ↦ g_ℂ (joukowskyMap w)
  have hH_diff_ann : ∀ w : ℂ, (3 + Real.sqrt 8)⁻¹ < ‖w‖ → ‖w‖ < 3 + Real.sqrt 8 →
      DifferentiableAt ℂ H w := fun w hw1 hw2 ↦ by
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr three_add_sqrt_eight_pos) hw1)
    have hJ_diff : DifferentiableAt ℂ joukowskyMap w :=
      ((differentiableAt_id.add_const 1).pow 2).div
        (differentiableAt_id.const_mul 8) (mul_ne_zero (by norm_num) hw_ne)
    exact (hg_holo.differentiableAt
      (isOpen_compl_Ici_one.mem_nhds (joukowskyMap_notMem_Ici_one hw1 hw2))).comp w hJ_diff
  have hgt1 : (1 : ℝ) < 3 + Real.sqrt 8 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)]
  have hinv_lt1 : (3 + Real.sqrt 8)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  by_cases hρ1 : ρ ≤ 1
  · obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn fun w hw ↦ by
      rw [mem_sphere_iff_norm, sub_zero] at hw
      exact (hH_diff_ann w (by linarith [hinv_lt1])
        (by linarith [hgt1])).continuousAt.continuousWithinAt
    refine ⟨2 * (|M| + 1), by positivity, fun k ↦ ?_⟩
    rw [chebCoeff_eq_two_mul_re_circleLaurentCoeff hg_cont hg_eq k, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcoeff_le := TauCeti.norm_circleLaurentCoeff_le (c := (0 : ℂ)) (R := 1) (M := |M| + 1)
      zero_le_one (fun w hw ↦ (hM w hw).trans (le_trans (le_abs_self M) (by linarith))) (k : ℤ)
    rw [one_zpow, mul_one] at hcoeff_le
    have hzpow_ge : 1 ≤ ρ ^ (-(k : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_le_inv₀ (pow_pos hρ.1 k)]; exact pow_le_one₀ hρ.1.le hρ1
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcoeff_le)
      (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hzpow_ge)
  · push Not at hρ1
    set R₂ := (ρ + (3 + Real.sqrt 8)) / 2
    have hρR₂ : ρ < R₂ := by dsimp [R₂]; linarith [hρ.2]
    have hR₂_lt : R₂ < 3 + Real.sqrt 8 := by dsimp [R₂]; linarith [hρ.2]
    have hR₂_gt1 : 1 < R₂ := hρ1.trans hρR₂
    set r₁ := R₂⁻¹
    have hr₁_gt_inv : (3 + Real.sqrt 8)⁻¹ < r₁ := inv_strictAnti₀ (zero_lt_one.trans hR₂_gt1) hR₂_lt
    have hr₁_lt1 : r₁ < 1 := inv_lt_one_of_one_lt₀ hR₂_gt1
    have hH_ann_diff : ∀ w ∈ Metric.closedBall (0 : ℂ) R₂ \ Metric.ball (0 : ℂ) r₁,
        DifferentiableAt ℂ H w := fun w hw ↦ by
      rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hw
      exact hH_diff_ann w (lt_of_lt_of_le hr₁_gt_inv hw.2) (lt_of_le_of_lt hw.1 hR₂_lt)
    have hH_ann_cont : ContinuousOn H (Metric.closedBall (0 : ℂ) R₂ \ Metric.ball (0 : ℂ) r₁) :=
      fun w hw ↦ (hH_ann_diff w hw).continuousAt.continuousWithinAt
    have hR₂_eq : ∀ r : ℝ, 0 < r → r₁ ≤ r → r ≤ R₂ →
        TauCeti.circleLaurentCoeff H 0 R₂ = TauCeti.circleLaurentCoeff H 0 r :=
      fun r hr hr1 hr2 ↦ by
        ext k; exact TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
          (r := r) (R := R₂) hr hr2 Set.countable_empty
          (hH_ann_cont.mono (Set.sdiff_subset_sdiff_right (Metric.ball_subset_ball hr1)))
          (fun w hw ↦ hH_ann_diff w ⟨Metric.ball_subset_closedBall hw.1.1, fun h ↦ hw.1.2
              (Metric.closedBall_subset_closedBall hr1 (Metric.ball_subset_closedBall h))⟩) k
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn fun w hw ↦ by
      rw [mem_sphere_iff_norm, sub_zero] at hw
      exact (hH_diff_ann w (lt_trans hinv_lt1 (hw ▸ hρ1))
        (hw ▸ hρ.2)).continuousAt.continuousWithinAt
    refine ⟨2 * (|M| + 1), by positivity, fun k ↦ ?_⟩
    rw [chebCoeff_eq_two_mul_re_circleLaurentCoeff hg_cont hg_eq k, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hR₂_eq 1 zero_lt_one hr₁_lt1.le hR₂_gt1.le,
      hR₂_eq ρ hρ.1 (hr₁_lt1.trans hρ1).le hρR₂.le]
    have hbound_ρ := (Complex.abs_re_le_norm _).trans
      (TauCeti.norm_circleLaurentCoeff_le (c := (0 : ℂ)) (R := ρ) (M := |M| + 1)
        hρ.1.le (fun w hw ↦ (hM w hw).trans (le_trans (le_abs_self M) (by linarith))) (k : ℤ))
    nlinarith
private lemma genBetaRegComplex_zero_im :
    ∀ {m : ℕ} (a' b' : Fin m → ℝ), (genBetaRegComplex a' b' 0).im = 0
  | 0, a', b' => by simp
  | m + 1, a', b' => by
    rw [genBetaRegComplex_succ]
    simp_rw [show ∀ y : ℝ, (y : ℂ) ^ ((∑ i : Fin (m + 1), a' i : ℝ) - 1 : ℂ) *
        (1 - (y : ℂ) * (0 : ℂ)) ^ ((b' (Fin.last m) - 1 : ℝ) : ℂ) *
        genBetaRegComplex (fun i ↦ a' i.castSucc) (fun i ↦ b' i.castSucc)
          ((y : ℂ) * (0 : ℂ)) =
      (y : ℂ) ^ ((∑ i : Fin (m + 1), a' i : ℝ) - 1 : ℂ) *
        genBetaRegComplex (fun i ↦ a' i.castSucc) (fun i ↦ b' i.castSucc) 0 from
      fun y ↦ by simp]
    rw [intervalIntegral.integral_mul_const]
    have hreal_int :
        (∫ y in (0 : ℝ)..1, (y : ℂ) ^ ((∑ i : Fin (m + 1), a' i : ℝ) - 1 : ℂ)) =
          ((∫ y in (0 : ℝ)..1, y ^ ((∑ i : Fin (m + 1), a' i) - 1) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hy
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hy.1]
    rw [hreal_int]
    simp [genBetaRegComplex_zero_im (fun i ↦ a' i.castSucc) (fun i ↦ b' i.castSucc)]
private lemma genBetaRegComplex_re_eq_on_Icc {m : ℕ} {a' b' : Fin m → ℝ}
    (ha : ∀ i, 0 < a' i) (hb : ∀ i, 0 < b' i) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    genBetaRegComplex a' b' (z : ℂ) = (((genBetaRegComplex a' b' (z : ℂ)).re : ℝ) : ℂ) := by
  rcases hz.1.eq_or_lt with rfl | hz_pos
  · exact Complex.ext rfl (by simp [genBetaRegComplex_zero_im a' b'])
  · rw [genBetaRegComplex_eq_genBetaReg ha hb ⟨hz_pos, by linarith [hz.2]⟩, Complex.ofReal_re]
private lemma chebCoeff_congr_on_Ioo {f g : ℝ → ℝ}
    (hfg : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), f z = g z) (k : ℕ) :
    chebCoeff f k = chebCoeff g k := by
  rw [chebCoeff_def, chebCoeff_def]; congr 1; rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by rw [hfg _ (cos_map_mem_Ioo' hθ)]

/-- Exponential decay of the Chebyshev coefficients $\xi_k^{(n)} = \mathrm{chebBetaCoeff}\ a\ b\ k$
of the normalized generalized incomplete beta function for every $\rho \in (0, 3 + \sqrt{8})$. -/
theorem chebBetaCoeff_decay {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (3 + Real.sqrt 8)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |chebBetaCoeff a b k| ≤ C * ρ ^ (-(k : ℤ)) := by
  obtain ⟨C, hC_pos, hC_bound⟩ := chebCoeff_decay_of_analytic_slit
    (differentiableOn_genBetaRegComplex_compl_Ici ha)
    (fun z hz ↦ genBetaRegComplex_re_eq_on_Icc ha hb hz) hρ
  refine ⟨C, hC_pos, fun k ↦ ?_⟩
  rw [chebBetaCoeff_def, chebCoeff_congr_on_Ioo
    (g := fun z : ℝ ↦ (genBetaRegComplex a b (z : ℂ)).re)
    (fun z hz ↦ by
      rw [genBetaRegComplex_eq_genBetaReg ha hb ⟨hz.1, by linarith [hz.2]⟩,
        Complex.ofReal_re]) k]
  exact hC_bound k

/-! ### Pointwise Chebyshev Convergence and Step 2 Quadrature Error -/
/-- Pointwise convergence of the shifted Chebyshev series
$\frac{1}{2} w_0 + \sum_{k \ge 1} w_k T_k(4z - 1) = g(z)$ on $[0, 1/2]$ when $g$ is continuous on
$[0, 1/2]$ and $|w_k| \le C \rho^{-k}$ for some $\rho > 1$. -/
theorem hasSum_chebCoeff_shiftedChebyshevT {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)))
    {C ρ : ℝ} (hρ : 1 < ρ)
    (hdecay : ∀ k : ℕ, |chebCoeff g k| ≤ C * ρ ^ (-(k : ℤ)))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then (1 / 2 : ℝ) else 1) * chebCoeff g k * shiftedChebyshevT k z) (g z) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let φ : ℝ → ℂ := fun θ ↦ (g ((1 + Real.cos θ) / 4) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (hg_cont.comp_continuous (by fun_prop) cos_map_mem_Icc')
  have hφ_compat : ∀ θ₁ θ₂ : ℝ,
      (QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi))) θ₁ θ₂ → φ θ₁ = φ θ₂ := by
    intro θ₁ θ₂ h
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨m, hm⟩ := h; rw [zsmul_eq_mul] at hm
    have hper : Function.Periodic φ (2 * Real.pi) := fun θ ↦ by dsimp [φ]; rw [Real.cos_add_two_pi]
    rw [show θ₂ = θ₁ + m * (2 * Real.pi) by linarith]; exact (hper.int_mul m θ₁).symm
  let Φ : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨Quotient.lift φ hφ_compat, hφ_cont.quotient_lift hφ_compat⟩
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have harg (n : ℤ) (t : ℝ) : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * ((t : ℂ) * Complex.I) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr h2pi_ne]
  have hfc : ∀ m : ℤ,
      fourierCoeff Φ m = (((1 / 2 : ℝ) * chebCoeff g m.natAbs : ℝ) : ℂ) := fun m ↦ by
    rw [fourierCoeff_eq_intervalIntegral Φ m 0, zero_add]
    have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), @fourier (2 * Real.pi) (-m) θ • Φ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (g ((1 + Real.cos θ) / 4) : ℂ) *
            Complex.exp (-((m : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [fourier_coe_apply, smul_eq_mul]
      change Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi)) * φ θ = _
      rw [harg (-m) θ]; push_cast; simp only [φ]; ring
    rw [hint_eq, integral_cos_map_exp_eq hg_cont m]
    have hcos_nat : ∀ u : ℝ, Real.cos ((m : ℝ) * u) = Real.cos ((m.natAbs : ℝ) * u) := fun u ↦ by
      obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg <;> simp [neg_mul, Real.cos_neg]
    simp_rw [hcos_nat]; rw [Complex.real_smul, chebCoeff_def]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h2pi_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hsum_nat : Summable (fun k : ℕ ↦ (C / 2) * (ρ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hρ).le)
      (inv_lt_one_of_one_lt₀ hρ)).mul_left (C / 2)
  have hnorm_bound : ∀ m : ℤ, ‖fourierCoeff Φ m‖ ≤ (C / 2) * (ρ⁻¹) ^ m.natAbs := fun m ↦ by
    rw [hfc m, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hb := hdecay m.natAbs; rw [zpow_neg, zpow_natCast, ← inv_pow] at hb; linarith
  have hsum_fc : Summable (fourierCoeff Φ) :=
    Summable.of_norm (summable_int_iff_summable_nat_and_neg.mpr
      ⟨hsum_nat.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
          by simpa only [Int.natAbs_natCast] using hnorm_bound (n : ℤ),
        hsum_nat.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
          by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnorm_bound (-(n : ℤ))⟩)
  set θ := Real.arccos (4 * z - 1)
  let cθ : AddCircle (2 * Real.pi) := (θ : AddCircle (2 * Real.pi))
  have hcos_θ := Real.cos_arccos (by linarith [hz.1] : -1 ≤ 4 * z - 1) (by linarith [hz.2])
  have hmap_θ : (1 + Real.cos θ) / 4 = z := by linarith
  let term : ℕ → ℂ := fun k ↦
    (((if k = 0 then (1 / 2 : ℝ) else 1) * chebCoeff g k * shiftedChebyshevT k z : ℝ) : ℂ)
  have hpt0 := (has_pointwise_sum_fourier_series_of_summable hsum_fc cθ).nat_add_neg
  have hpt_nat : HasSum (fun k : ℕ ↦ term (k + 1)) ((Φ cθ + fourierCoeff Φ 0 • fourier 0 cθ) -
        ∑ i ∈ Finset.range 1, (fourierCoeff Φ (i : ℤ) • fourier (i : ℤ) cθ +
          fourierCoeff Φ (-(i : ℤ)) • fourier (-(i : ℤ)) cθ)) := by
    have h1 := (hasSum_nat_add_iff 1).mpr
      (by rwa [sub_add_cancel (a := Φ cθ + fourierCoeff Φ 0 • fourier 0 cθ)])
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [term, cθ]; rw [hfc, hfc, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      fourier_coe_apply, fourier_coe_apply, smul_eq_mul, smul_eq_mul,
      harg ((k + 1 : ℕ) : ℤ) θ, harg (-((k + 1 : ℕ) : ℤ)) θ]
    have h2cos : Complex.exp ((((k + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) +
        Complex.exp (-((((k + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I))) =
        2 * (Real.cos (((k + 1 : ℕ) : ℝ) * θ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos]; push_cast; ring_nf
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_mul]
    rw [← hmap_θ, shiftedChebyshevT_cos]
    have hrearr : (((1 / 2 : ℝ) * chebCoeff g (k + 1) : ℝ) : ℂ) *
            Complex.exp ((((k + 1 : ℕ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) +
          (((1 / 2 : ℝ) * chebCoeff g (k + 1) : ℝ) : ℂ) *
            Complex.exp (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
          (((1 / 2 : ℝ) * chebCoeff g (k + 1) : ℝ) : ℂ) *
            (Complex.exp ((((k + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)) +
              Complex.exp (-((((k + 1 : ℕ) : ℝ) : ℂ) * ((θ : ℂ) * Complex.I)))) := by
      push_cast; ring_nf
    rw [hrearr, h2cos]; push_cast; ring
  have hpt_all := (hasSum_nat_add_iff 1).mp hpt_nat
  have hrhs : ((Φ cθ + fourierCoeff Φ 0 • fourier 0 cθ) -
        ∑ i ∈ Finset.range 1, (fourierCoeff Φ (i : ℤ) • fourier (i : ℤ) cθ +
          fourierCoeff Φ (-(i : ℤ)) • fourier (-(i : ℤ)) cθ)) +
      ∑ i ∈ Finset.range 1, term i = ((g z : ℝ) : ℂ) := by
    simp only [term, Finset.range_one, Finset.sum_singleton, Int.ofNat_zero, neg_zero, fourier_zero,
      smul_eq_mul, mul_one, ↓reduceIte, shiftedChebyshevT_zero, hfc 0, Int.natAbs_zero]
    have hΦθ : Φ cθ = ((g z : ℝ) : ℂ) := by change φ θ = _; dsimp [φ]; rw [hmap_θ]
    rw [hΦθ]; push_cast; ring
  rw [hrhs] at hpt_all; exact Complex.reCLM.hasSum hpt_all

/-- Pointwise Chebyshev expansion of the normalized generalized incomplete beta function
$\beta(a; b \mid z) = \frac{1}{2}\xi_0^{(n)} + \sum_{k \ge 1} \xi_k^{(n)} T_k(4z - 1)$
for $z \in (0, 1/2]$ (Equation `expansion_beta_n`). -/
theorem hasSum_chebBetaCoeff {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then (1 / 2 : ℝ) else 1) * chebBetaCoeff a b k * shiftedChebyshevT k z)
      (genBetaReg a b z) := by
  let g : ℝ → ℝ := fun t ↦ (genBetaRegComplex a b (t : ℂ)).re
  have h2_lt : (2 : ℝ) < 3 + Real.sqrt 8 := by linarith [Real.sqrt_nonneg 8]
  have hholo := differentiableOn_genBetaRegComplex_compl_Ici (b := b) ha
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), genBetaRegComplex a b (t : ℂ) = (g t : ℂ) :=
    fun t ht ↦ genBetaRegComplex_re_eq_on_Icc ha hb ht
  obtain ⟨C, _, hdecay⟩ := chebCoeff_decay_of_analytic_slit hholo heq ⟨by norm_num, h2_lt⟩
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_of_holo_eq (fun _ ht ↦ by linarith [ht.2]) hholo heq
  have hsum := hasSum_chebCoeff_shiftedChebyshevT hg_cont (by norm_num : (1 : ℝ) < 2)
    hdecay (Set.Ioc_subset_Icc_self hz)
  have hcoeff : ∀ k : ℕ, chebCoeff g k = chebBetaCoeff a b k := fun k ↦ by
    rw [chebBetaCoeff_def]
    exact chebCoeff_congr_on_Ioo (fun t ht ↦ by
      dsimp only [g]
      rw [genBetaRegComplex_eq_genBetaReg ha hb ⟨ht.1, by linarith [ht.2]⟩,
        Complex.ofReal_re]) k
  have hgz : g z = genBetaReg a b z := by
    dsimp only [g]
    rw [genBetaRegComplex_eq_genBetaReg ha hb ⟨hz.1, by linarith [hz.2]⟩, Complex.ofReal_re]
  simpa only [hcoeff, hgz] using hsum
private lemma sum_cos_chebNode_zero {N : ℕ} {m : ℤ} (hm : ¬ (2 * ((N + 1 : ℕ) : ℤ)) ∣ m) :
    ∑ j : Fin (N + 1), Real.cos ((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) = 0 := by
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set α : ℝ := Real.pi * (m : ℝ) / ((N + 1 : ℕ) : ℝ)
  set w : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hw_ne : w ≠ 1 := by
    intro hw1; rw [Complex.exp_eq_one_iff] at hw1; obtain ⟨q, hq⟩ := hw1
    have hq' : ((m : ℂ) * (Real.pi : ℂ)) * Complex.I =
        ((2 * ((N + 1 : ℕ) : ℤ) * q : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
      have hmul := congr_arg (fun z : ℂ ↦ z * ((N : ℂ) + 1)) hq
      dsimp [α] at hmul; push_cast at hmul ⊢
      have hN1c : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast hN1
      calc ((m : ℂ) * (Real.pi : ℂ)) * Complex.I
          = ((Real.pi : ℂ) * (m : ℂ) / ((N : ℂ) + 1) * Complex.I) * ((N : ℂ) + 1) := by
              field_simp [hN1c]
        _ = ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((N : ℂ) + 1) := hmul
        _ = 2 * ((N : ℂ) + 1) * (q : ℂ) * (Real.pi : ℂ) * Complex.I := by ring
    have hq'' : (m : ℂ) = ((2 * ((N + 1 : ℕ) : ℤ) * q : ℤ) : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (mul_right_cancel₀ Complex.I_ne_zero hq')
    exact hm ⟨q, by exact_mod_cast hq''⟩
  set u : ℂ := Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)
  have hu_sq : u ^ 2 = w := by dsimp [u, w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hu_inv : u * Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
    dsimp [u]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hterm : ∀ j : Fin (N + 1),
      Real.cos ((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) = (u * w ^ j.1).re :=
    fun j ↦ by
      dsimp [u, w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : (((α / 2 : ℝ) : ℂ) * Complex.I + (j.1 : ℂ) * ((α : ℂ) * Complex.I)) =
          (((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) : ℝ) : ℂ) * Complex.I := by
        dsimp [α]; push_cast; field_simp [hN1]; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hw_ne (N + 1)]
  have hw_pow : w ^ (N + 1) = (-1 : ℂ) ^ m := by
    dsimp [w]; rw [← Complex.exp_nat_mul]
    rw [show ((N + 1 : ℕ) : ℂ) * ((α : ℂ) * Complex.I) = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by
      dsimp [α]; push_cast; field_simp [hN1], Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hw_pow]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, zpow_mul]; norm_num
    simp [h1]
  · have hm1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
    rw [hm1, ← hu_sq]
    have hsub_ne : u ^ 2 - 1 ≠ 0 := by rw [hu_sq]; exact sub_ne_zero.mpr hw_ne
    have hsin_eq : u - Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I)) =
        (2 * (Real.sin (α / 2) : ℂ)) * Complex.I := by
      dsimp [u]; rw [Complex.ofReal_sin]; push_cast
      rw [show -((α : ℂ) / 2 * Complex.I) = -((α : ℂ) / 2) * Complex.I by ring]
      linear_combination -(Complex.I * Complex.two_sin ((α : ℂ) / 2)) +
        (Complex.exp ((α : ℂ) / 2 * Complex.I) - Complex.exp (-((α : ℂ) / 2) * Complex.I)) *
          Complex.I_sq
    have hquot : u * ((-1 - 1) / (u ^ 2 - 1)) = ((1 / Real.sin (α / 2) : ℝ) : ℂ) * Complex.I := by
      have hsin_ne : (Real.sin (α / 2) : ℂ) ≠ 0 := by
        intro hs; have hzero : u - Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I)) = 0 := by
          rw [hsin_eq, hs]; simp
        have hmul_u := congr_arg (· * u) hzero
        rw [sub_mul, zero_mul,
          mul_comm (Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))) u, hu_inv, ← sq] at hmul_u
        exact hsub_ne hmul_u
      rw [mul_div, div_eq_iff hsub_ne]
      have hid : (u - Complex.exp (-(((α / 2 : ℝ) : ℂ) * Complex.I))) * u = u ^ 2 - 1 := by
        linear_combination -hu_inv
      calc u * (-1 - 1) = -2 * u := by ring
        _ = ((1 / (Real.sin (α / 2) : ℂ)) * Complex.I) *
              ((2 * (Real.sin (α / 2) : ℂ)) * Complex.I * u) := by
              field_simp [hsin_ne]; linear_combination -u * Complex.I_sq
        _ = (((1 / Real.sin (α / 2) : ℝ) : ℂ) * Complex.I) * (u ^ 2 - 1) := by
              rw [← hsin_eq, hid]; push_cast; ring
    rw [hquot, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
private lemma chebAlgoStep2_poly_exact (N : ℕ) (θ : ℕ → ℝ) (k : Fin (N + 1)) : (2 / (N + 1 : ℝ)) *
      ∑ j : Fin (N + 1), (∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * θ r.1 *
            shiftedChebyshevT r.1 ((1 + chebNode N j) / 4)) *
        Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) = θ k.1 := by
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have horth : ∀ r : Fin (N + 1), (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
          shiftedChebyshevT r.1 ((1 + chebNode N j) / 4) *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
      if r = k then (if k.1 = 0 then 2 else 1) else 0 := by
    intro r
    have hterm : ∀ j : Fin (N + 1), shiftedChebyshevT r.1 ((1 + chebNode N j) / 4) *
          Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
        (1 / 2 : ℝ) * (Real.cos ((((r.1 : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) *
              (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) +
            Real.cos ((((r.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) *
              (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)))) := fun j ↦ by
      set α := Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)
      rw [chebNode_def, shiftedChebyshevT_cos]
      rw [show (r.1 : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) = (r.1 : ℝ) * α by rfl,
        show Real.pi * (k.1 : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ) = (k.1 : ℝ) * α by
          dsimp [α]; ring,
        show (((r.1 : ℤ) + (k.1 : ℤ) : ℤ) : ℝ) * α = (r.1 : ℝ) * α + (k.1 : ℝ) * α by
          rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast]; ring,
        show (((r.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * α = (r.1 : ℝ) * α - (k.1 : ℝ) * α by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring,
        Real.cos_add, Real.cos_sub]; ring
    simp_rw [hterm]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hrN : (r.1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp r.2
    have hkN : (k.1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have hnot_dvd : ∀ {x d : ℤ}, 0 < x → x < d → ¬ d ∣ x := by
      rintro x d hx hxd ⟨q, rfl⟩
      have hd_pos : 0 < d := by nlinarith
      have hq_ge : 1 ≤ q := by nlinarith
      nlinarith
    have hndvd_add : ¬ (r.1 = 0 ∧ k.1 = 0) →
        ¬ (2 * ((N + 1 : ℕ) : ℤ)) ∣ ((r.1 : ℤ) + (k.1 : ℤ)) := fun h ↦
      hnot_dvd (by omega) (by push_cast; omega)
    have hndvd_sub : r ≠ k → ¬ (2 * ((N + 1 : ℕ) : ℤ)) ∣ ((r.1 : ℤ) - (k.1 : ℤ)) := fun hrk ↦ by
      rcases lt_or_gt_of_ne (fun h ↦ hrk (Fin.ext h)) with hlt | hgt
      · rw [← dvd_neg]; exact hnot_dvd (by omega) (by push_cast; omega)
      · exact hnot_dvd (by omega) (by push_cast; omega)
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      by_cases hr0 : r.1 = 0
      · rw [show (r.1 : ℤ) + (r.1 : ℤ) = 0 by omega]
        simp only [hr0, ↓reduceIte, Int.cast_zero, zero_mul, Real.cos_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hN1_pos.ne']; ring
      · rw [sum_cos_chebNode_zero (hndvd_add fun h ↦ hr0 h.1)]
        simp only [hr0, ↓reduceIte]; push_cast; field_simp [hN1_pos.ne']; ring
    · simp only [hrk, ↓reduceIte]
      rw [sum_cos_chebNode_zero (hndvd_add fun h ↦ hrk (Fin.ext (h.1.trans h.2.symm))),
        sum_cos_chebNode_zero (hndvd_sub hrk)]; ring
  have hswap : (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1), (∑ r : Fin (N + 1),
            (if r.1 = 0 then (1 / 2 : ℝ) else 1) * θ r.1 *
              shiftedChebyshevT r.1 ((1 + chebNode N j) / 4)) *
          Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
      ∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * θ r.1 * ((2 / (N + 1 : ℝ)) *
            ∑ j : Fin (N + 1), shiftedChebyshevT r.1 ((1 + chebNode N j) / 4) *
                Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]; simp_rw [horth]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hk0 : k.1 = 0 <;> simp [hk0]; ring
private lemma chebCoeff_tail_bound {K ρ : ℝ} {w : ℕ → ℝ} (hK : 0 < K) (hρ : 1 < ρ)
    (hw : ∀ r : ℕ, |w r| ≤ K * ρ ^ (-(r : ℤ))) (N : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |∑' m : ℕ, (if m + (N + 1) = 0 then (1 / 2 : ℝ) else 1) *
      w (m + (N + 1)) * shiftedChebyshevT (m + (N + 1)) z| ≤
    K / (ρ - 1) * ρ ^ (-(N : ℤ)) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom : Summable (fun m : ℕ ↦ K * ρ ^ (-(N : ℤ)) * (ρ⁻¹) ^ (m + 1)) :=
    ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le) hinv_lt1).comp_injective
      (add_left_injective 1)).mul_left _
  have hterm_le : ∀ m : ℕ, ‖(if m + (N + 1) = 0 then (1 / 2 : ℝ) else 1) *
        w (m + (N + 1)) * shiftedChebyshevT (m + (N + 1)) z‖ ≤
      K * ρ ^ (-(N : ℤ)) * (ρ⁻¹) ^ (m + 1) := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      show |(if m + (N + 1) = 0 then (1 / 2 : ℝ) else 1)| = 1 by simp, one_mul]
    have hw_le : |w (m + (N + 1))| ≤ K * ρ ^ (-(N : ℤ)) * (ρ⁻¹) ^ (m + 1) :=
      (hw _).trans (le_of_eq (by
        rw [zpow_neg, zpow_natCast, pow_add, mul_inv, zpow_neg, zpow_natCast, inv_pow]; ring))
    exact (mul_le_mul_of_nonneg_left (abs_shiftedChebyshevT_le_one _ hz) (abs_nonneg _)).trans
      (by linarith)
  have htsum_geom :
      (∑' m : ℕ, K * ρ ^ (-(N : ℤ)) * (ρ⁻¹) ^ (m + 1)) = K / (ρ - 1) * ρ ^ (-(N : ℤ)) := by
    simp_rw [pow_succ, ← mul_assoc]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le) hinv_lt1]
    field_simp [hρ_pos.ne', (sub_pos.mpr hρ).ne', (sub_pos.mpr hinv_lt1).ne']
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le hgeom).trans (le_of_eq htsum_geom))
private lemma chebAlgoStep2_unif_bound {bm : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)))
    {C₁ C₂ ρ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ : 1 < ρ)
    (hf_decay : ∀ k : ℕ, |chebCoeff f k| ≤ C₁ * ρ ^ (-(k : ℤ)))
    (hθ_decay : ∀ k : ℕ, |chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) k| ≤ C₂ * ρ ^ (-(k : ℤ)))
    (N : ℕ) (p : Fin (N + 1) → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let Mb := max (1 : ℝ) ((1 / 2 : ℝ) ^ (bm - 1))
    |(1 - z) ^ (bm - 1) * (∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r *
          shiftedChebyshevT r.1 z) -
      ∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) *
        chebCoeff (fun t ↦ (1 - t) ^ (bm - 1) * f t) r.1 * shiftedChebyshevT r.1 z| ≤
    Mb * ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| +
      (Mb * C₁ + C₂) / (ρ - 1) * ρ ^ (-(N : ℤ)) := by
  intro Mb
  let θfn : ℝ → ℝ := fun t ↦ (1 - t) ^ (bm - 1) * f t
  let tm (w : ℕ → ℝ) (r : ℕ) : ℝ := (if r = 0 then (1 / 2 : ℝ) else 1) * w r * shiftedChebyshevT r z
  have hh_cont : ContinuousOn θfn (Set.Icc (0 : ℝ) (1 / 2)) := (ContinuousOn.rpow_const
      (continuousOn_const.sub (continuousOn_id (s := Set.Icc (0 : ℝ) (1 / 2))))
      fun _ ht ↦ Or.inl (by dsimp; linarith [ht.2])).mul hf_cont
  have hf_eq := hasSum_split_nat
    (hasSum_chebCoeff_shiftedChebyshevT hf_cont hρ hf_decay hz) (N + 1)
  have hh_eq := hasSum_split_nat
    (hasSum_chebCoeff_shiftedChebyshevT hh_cont hρ hθ_decay hz) (N + 1)
  rw [← Fin.sum_univ_eq_sum_range] at hf_eq hh_eq
  have hdiff_sum :
      |(∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r * shiftedChebyshevT r.1 z) -
        ∑ r : Fin (N + 1), tm (chebCoeff f) r.1| ≤
      ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hfac : (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r * shiftedChebyshevT r.1 z -
        tm (chebCoeff f) r.1 =
        (if r.1 = 0 then (1 / 2 : ℝ) else 1) * (p r - chebCoeff f r.1) *
          shiftedChebyshevT r.1 z := by dsimp [tm]; ring
    rw [hfac, abs_mul, abs_mul]
    have hif_le : |(if r.1 = 0 then (1 / 2 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
    calc
      |(if r.1 = 0 then (1 / 2 : ℝ) else 1)| * |p r - chebCoeff f r.1| * |shiftedChebyshevT r.1 z|
        ≤ 1 * |p r - chebCoeff f r.1| * 1 := by gcongr; exact abs_shiftedChebyshevT_le_one r.1 hz
      _ = |p r - chebCoeff f r.1| := by ring
  have hb_nn : 0 ≤ (1 - z) ^ (bm - 1) := Real.rpow_nonneg (by linarith [hz.2]) _
  have hb_le : (1 - z) ^ (bm - 1) ≤ Mb := by
    by_cases hb1 : 0 ≤ bm - 1
    · exact (Real.rpow_le_one (by linarith [hz.2]) (by linarith [hz.1]) hb1).trans (le_max_left _ _)
    · push Not at hb1
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hz.2]) hb1.le).trans
        (le_max_right _ _)
  have hh_eq' : (1 - z) ^ (bm - 1) * ((∑ r : Fin (N + 1), tm (chebCoeff f) r.1) +
      ∑' m : ℕ, tm (chebCoeff f) (m + (N + 1))) =
      (∑ r : Fin (N + 1), tm (chebCoeff θfn) r.1) + ∑' m : ℕ, tm (chebCoeff θfn) (m + (N + 1)) := by
    rw [← hf_eq]; exact hh_eq
  have h1 := eq_sub_of_add_eq hh_eq'.symm
  have hdecomp : (1 - z) ^ (bm - 1) *
          (∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r *
            shiftedChebyshevT r.1 z) -
        ∑ r : Fin (N + 1), tm (chebCoeff θfn) r.1 =
      (1 - z) ^ (bm - 1) * ((∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r *
            shiftedChebyshevT r.1 z) -
          ∑ r : Fin (N + 1), tm (chebCoeff f) r.1 -
          ∑' m : ℕ, tm (chebCoeff f) (m + (N + 1))) +
      ∑' m : ℕ, tm (chebCoeff θfn) (m + (N + 1)) := by rw [h1]; ring
  change |(1 - z) ^ (bm - 1) * _ - ∑ r : Fin (N + 1), tm (chebCoeff θfn) r.1| ≤ _
  rw [hdecomp]
  have hleft : |(1 - z) ^ (bm - 1) * ((∑ r : Fin (N + 1),
        (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r * shiftedChebyshevT r.1 z) -
      ∑ r : Fin (N + 1), tm (chebCoeff f) r.1 - ∑' m : ℕ, tm (chebCoeff f) (m + (N + 1)))| ≤
      Mb * ((∑ r : Fin (N + 1), |p r - chebCoeff f r.1|) + C₁ / (ρ - 1) * ρ ^ (-(N : ℤ))) := by
    rw [abs_mul, abs_of_nonneg hb_nn]
    exact mul_le_mul hb_le
      ((abs_sub _ _).trans (add_le_add hdiff_sum (chebCoeff_tail_bound hC₁ hρ hf_decay N hz)))
      (abs_nonneg _) (hb_nn.trans hb_le)
  have hright := chebCoeff_tail_bound hC₂ hρ hθ_decay N hz
  have htri := abs_add_le ((1 - z) ^ (bm - 1) * ((∑ r : Fin (N + 1),
        (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r * shiftedChebyshevT r.1 z) -
      ∑ r : Fin (N + 1), tm (chebCoeff f) r.1 - ∑' m : ℕ, tm (chebCoeff f) (m + (N + 1))))
    (∑' m : ℕ, tm (chebCoeff θfn) (m + (N + 1)))
  linarith [show Mb * ((∑ r : Fin (N + 1), |p r - chebCoeff f r.1|) +
      C₁ / (ρ - 1) * ρ ^ (-(N : ℤ))) + C₂ / (ρ - 1) * ρ ^ (-(N : ℤ)) =
    Mb * ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| +
      (Mb * C₁ + C₂) / (ρ - 1) * ρ ^ (-(N : ℤ)) by ring]

/-- Chebyshev–Gauss quadrature error bound for Step 2 (Section 4.2, lines 1032–1039):
comparing $\eta_k = \mathrm{chebAlgoStep2}\ N\ b_m\ (\mathrm{chebAlgoStep1}\ N\ p)\ k$ against
the exact Chebyshev coefficient $\theta_k$ of $(1 - z)^{b_m - 1} f(z)$. -/
theorem chebAlgoStep2_quadrature_error {bm : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)))
    {C₁ C₂ ρ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ : 1 < ρ)
    (hf_decay : ∀ k : ℕ, |chebCoeff f k| ≤ C₁ * ρ ^ (-(k : ℤ)))
    (hθ_decay : ∀ k : ℕ, |chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) k| ≤ C₂ * ρ ^ (-(k : ℤ)))
    (N : ℕ) (p : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    let Mb := max (1 : ℝ) ((1 / 2 : ℝ) ^ (bm - 1))
    |chebAlgoStep2 N bm (chebAlgoStep1 N p) k - chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) k.1| ≤
      2 * Mb * ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| +
        2 * (Mb * C₁ + C₂) / (ρ - 1) * ρ ^ (-(N : ℤ)) := by
  intro Mb
  have hstep2_def : chebAlgoStep2 N bm (chebAlgoStep1 N p) k = (2 / (N + 1 : ℝ)) *
      ∑ j : Fin (N + 1), (1 - (1 + chebNode N j) / 4) ^ (bm - 1) * chebAlgoStep1 N p j *
        Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) := rfl
  rw [← chebAlgoStep2_poly_exact N (chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z)) k,
    hstep2_def, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / (N + 1 : ℝ)), ← Finset.sum_sub_distrib]
  have hnode_mem : ∀ j : Fin (N + 1), (1 + chebNode N j) / 4 ∈ Set.Icc (0 : ℝ) (1 / 2) := fun j ↦ by
    have hn := Set.mem_Ioo.mp (chebNode_mem_Ioo N j); exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hstep1_eq : ∀ j : Fin (N + 1), chebAlgoStep1 N p j =
      ∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) * p r *
        shiftedChebyshevT r.1 ((1 + chebNode N j) / 4) := fun j ↦
    Finset.sum_congr rfl fun r _ ↦ by
      rw [chebNode_def, shiftedChebyshevT_cos]; congr 2; ring
  have hsum_j :
      |∑ j : Fin (N + 1), ((1 - (1 + chebNode N j) / 4) ^ (bm - 1) * chebAlgoStep1 N p j *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) -
          (∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) *
              chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) r.1 *
              shiftedChebyshevT r.1 ((1 + chebNode N j) / 4)) *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)))| ≤
      ((N + 1 : ℕ) : ℝ) * (Mb * ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| +
          (Mb * C₁ + C₂) / (ρ - 1) * ρ ^ (-(N : ℤ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin (N + 1),
        |(1 - (1 + chebNode N j) / 4) ^ (bm - 1) * chebAlgoStep1 N p j *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) -
          (∑ r : Fin (N + 1), (if r.1 = 0 then (1 / 2 : ℝ) else 1) *
              chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) r.1 *
              shiftedChebyshevT r.1 ((1 + chebNode N j) / 4)) *
            Real.cos (Real.pi * (k : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))| ≤
        Mb * ∑ r : Fin (N + 1), |p r - chebCoeff f r.1| +
          (Mb * C₁ + C₂) / (ρ - 1) * ρ ^ (-(N : ℤ)) := fun j ↦ by
      rw [← sub_mul, abs_mul, hstep1_eq j]
      have hun := chebAlgoStep2_unif_bound hf_cont hC₁ hC₂ hρ hf_decay hθ_decay N p (hnode_mem j)
      dsimp only [Mb] at hun ⊢
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
        (by rw [mul_one]; exact hun)
    exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_rfl])
  refine (mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans ?_
  apply le_of_eq; push_cast; field_simp [(by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]

/-! ### Overall Convergence Bound of the Chebyshev Algorithm (Theorem 2) -/
private lemma cheb_ode_coeff_zero_Ioo {Am bm : ℝ} {F F' f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)))
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) (1 / 2)))
    (hode : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), Am * F z + z * F' z = (1 - z) ^ (bm - 1) * f z) :
    Am * chebCoeff F 0 + (chebCoeff F' 0 + chebCoeff F' 1) / 4 =
      chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) 0 := by
  have hzF' : ContinuousOn (fun z : ℝ ↦ z * F' z) (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_id.mul hF'_cont
  have hadd : chebCoeff (fun z ↦ Am * F z + z * F' z) 0 =
      Am * chebCoeff F 0 + chebCoeff (fun z ↦ z * F' z) 0 := by
    rw [← chebCoeff_const_mul, ← chebCoeff_add (hF_cont.const_mul Am) hzF' 0]
  rw [chebCoeff_mul_id_zero hF'_cont] at hadd; linarith [chebCoeff_congr_on_Ioo hode 0]
private lemma cheb_ode_coeff_succ_Ioo {Am bm : ℝ} {F F' f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2)))
    (hF_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (F' z) z)
    (hF'_cont : ContinuousOn F' (Set.Icc (0 : ℝ) (1 / 2)))
    (hode : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), Am * F z + z * F' z = (1 - z) ^ (bm - 1) * f z)
    {k : ℕ} (hk : 1 ≤ k) :
    Am * (chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ)) +
      (chebCoeff F' (k - 1) + 2 * chebCoeff F' k + chebCoeff F' (k + 1)) / 8 =
      chebCoeff (fun z ↦ (1 - z) ^ (bm - 1) * f z) k := by
  have hzF' : ContinuousOn (fun z : ℝ ↦ z * F' z) (Set.Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_id.mul hF'_cont
  have hadd : chebCoeff (fun z ↦ Am * F z + z * F' z) k =
      Am * chebCoeff F k + chebCoeff (fun z ↦ z * F' z) k := by
    rw [← chebCoeff_const_mul, ← chebCoeff_add (hF_cont.const_mul Am) hzF' k]
  rw [chebCoeff_antideriv_rel hF_cont hF_deriv hF'_cont hk,
    chebCoeff_mul_id_succ hF'_cont hk] at hadd
  have h := chebCoeff_congr_on_Ioo hode k
  linarith [show Am * ((chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ))) =
    Am * (chebCoeff F' (k - 1) - chebCoeff F' (k + 1)) / (8 * (k : ℝ)) by ring]
private noncomputable def homDownAux (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | 1 => u₁
  | d + 2 => let m := M - d; (1 + Am / (m : ℝ))⁻¹ *
      (-2 * homDownAux Am M u₀ u₁ (d + 1) - homDownAux Am M u₀ u₁ d * (1 - Am / (m : ℝ)))
private noncomputable def homSeq (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) (idx : ℕ) : ℝ :=
  if idx ≤ M + 1 then homDownAux Am M u₀ u₁ (M + 1 - idx) else 0
private lemma homSeq_gt (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) {idx : ℕ} (h : M + 1 < idx) :
    homSeq Am M u₀ u₁ idx = 0 := by simp [homSeq, not_le.mpr h]
private lemma homSeq_succ_self (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) :
    homSeq Am M u₀ u₁ (M + 1) = u₀ := by simp [homSeq, homDownAux]
private lemma homSeq_pred_succ (Am : ℝ) {s : ℕ} (hs : 1 ≤ s) (u₀ u₁ : ℝ) :
    homSeq Am (s - 1) u₀ u₁ s = u₀ := by
  have h : s = (s - 1) + 1 := by omega
  conv_lhs => rw [h]; exact homSeq_succ_self Am (s - 1) u₀ u₁
private lemma homSeq_self (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) : homSeq Am M u₀ u₁ M = u₁ := by
  have h1 : M + 1 - M = 1 := by omega
  simp [homSeq, h1, homDownAux]
private lemma homSeq_step (Am : ℝ) (M : ℕ) (u₀ u₁ : ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    homSeq Am M u₀ u₁ (m - 1) = (1 + Am / (m : ℝ))⁻¹ *
        (-2 * homSeq Am M u₀ u₁ m - homSeq Am M u₀ u₁ (m + 1) * (1 - Am / (m : ℝ))) := by
  have h0 : M + 1 - (m - 1) = (M - m) + 2 := by omega
  have h1 : M + 1 - m = (M - m) + 1 := by omega
  have h2 : M + 1 - (m + 1) = M - m := by omega
  have hm_eq : M - (M - m) = m := by omega
  simp only [homSeq, show m - 1 ≤ M + 1 by omega, show m ≤ M + 1 by omega,
    show m + 1 ≤ M + 1 by omega, ↓reduceIte, h0, h1, h2, homDownAux, hm_eq]
private lemma abs_homSeq_le {Am : ℝ} (hAm : 0 < Am) (M : ℕ) (u₀ u₁ : ℝ) {k : ℕ} (hk : k ≤ M + 1) :
    |homSeq Am M u₀ u₁ k| ≤ 6 * ((M : ℝ) + 2) * max |u₁| |u₀| := by
  have hmax_nn : 0 ≤ max |u₁| |u₀| := le_trans (abs_nonneg _) (le_max_left _ _)
  rcases eq_or_lt_of_le hk with rfl | hkM
  · rw [homSeq_succ_self]; have : |u₀| ≤ max |u₁| |u₀| := le_max_right _ _
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  · have hstab := cheb_backward_stability hAm (Nat.lt_succ_iff.mp hkM)
      (fun m hm1 hm2 ↦ homSeq_step Am M u₀ u₁ hm1 hm2)
    rw [homSeq_self, homSeq_succ_self] at hstab
    have hk_le : |homSeq Am M u₀ u₁ k| ≤ max |homSeq Am M u₀ u₁ k| |homSeq Am M u₀ u₁ (k + 1)| :=
      le_max_left _ _
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
private lemma cheb_backward_inhom_bound {Am : ℝ} (hAm : 0 < Am) {N : ℕ}
    {η : Fin (N + 1) → ℝ} {η' θ ν : ℕ → ℝ}
    (hη' : ∀ s : ℕ, (hs : s ≤ N) → η' s = η ⟨s, Nat.lt_succ_of_le hs⟩)
    (hν : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ν (m - 1) = (1 + Am / (m : ℝ))⁻¹ * (8 * θ m - 2 * ν m - ν (m + 1) * (1 - Am / (m : ℝ))))
    {k : ℕ} (hk : k ≤ N + 1) :
    |chebAlgoStep3 N Am η k - ν k| ≤ 6 * ((N : ℝ) + 2) * max |ν N| |ν (N + 1)| +
        48 * ((N : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, |η' s - θ s| := by
  let e : ℕ → ℝ := fun idx ↦ chebAlgoStep3 N Am η idx - ν idx
  let y0 : ℕ → ℝ := homSeq Am N (-ν (N + 1)) (-ν N)
  let δ : ℕ → ℝ := fun s ↦ (1 + Am / (s : ℝ))⁻¹ * (8 * (η' s - θ s))
  let ys : ℕ → ℕ → ℝ := fun s ↦ homSeq Am (s - 1) 0 (δ s)
  have hdecomp : ∀ d : ℕ, d ≤ N + 1 →
      e (N + 1 - d) = y0 (N + 1 - d) + ∑ s ∈ Finset.Icc 1 N, ys s (N + 1 - d) := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd; rcases d with _ | _ | d
      · simp only [Nat.sub_zero, e, chebAlgoStep3_succ_self, zero_sub, y0, homSeq_succ_self]
        rw [Finset.sum_eq_zero (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨_, hsN⟩; exact homSeq_gt _ _ _ _ (by omega)), add_zero]
      · have hN1 : N + 1 - 1 = N := by omega
        simp only [hN1, e, chebAlgoStep3_self, zero_sub, y0, homSeq_self]
        rw [Finset.sum_eq_zero (fun s hs ↦ by
          rcases Finset.mem_Icc.mp hs with ⟨hs1, hsN⟩
          rcases lt_or_eq_of_le hsN with hlt | rfl
          · exact homSeq_gt _ _ _ _ (by omega)
          · exact homSeq_pred_succ Am hs1 0 (δ s)), add_zero]
      · set m := N - d; have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        rw [show N + 1 - (d + 2) = m - 1 by omega]
        have he_step : e (m - 1) =
            (1 + Am / (m : ℝ))⁻¹ * (-2 * e m - e (m + 1) * (1 - Am / (m : ℝ))) + δ m := by
          dsimp [e, δ]; rw [chebAlgoStep3_step N Am η hm1 hmN, hν m hm1 hmN, hη' m hmN]; ring
        have hys_step : ∀ s ∈ Finset.Icc 1 N, ys s (m - 1) =
              (1 + Am / (m : ℝ))⁻¹ * (-2 * ys s m - ys s (m + 1) * (1 - Am / (m : ℝ))) +
                if s = m then δ m else 0 := fun s hs ↦ by
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
          by_cases hlt1 : s + 1 < m
          · dsimp [ys]; rw [homSeq_gt _ _ _ _ (by omega), homSeq_gt _ _ _ _ (by omega),
              homSeq_gt _ _ _ _ (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; ring
          · by_cases heq1 : s + 1 = m
            · dsimp [ys]
              have g0 : homSeq Am (s - 1) 0 (δ s) (m - 1) = 0 := by
                rw [show m - 1 = s by omega]; exact homSeq_pred_succ Am hs1 0 (δ s)
              rw [g0, homSeq_gt _ _ _ _ (by omega), homSeq_gt _ _ _ _ (by omega),
                ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; ring
            · by_cases hsm : s = m
              · rw [hsm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; dsimp [ys]
                rw [homSeq_self, homSeq_pred_succ Am hm1 0 (δ m), homSeq_gt _ _ _ _ (by omega)];
                  ring
              · dsimp [ys]
                rw [homSeq_step Am (s - 1) 0 (δ s) hm1 (by omega : m ≤ s - 1),
                  ite_eq_right_iff.mpr fun h ↦ absurd h hsm]; ring
        have ihm := ih (d + 1) (by omega) (by omega); have ihmp := ih d (by omega) (by omega)
        rw [show N + 1 - (d + 1) = m by omega] at ihm; rw [show N + 1 - d = m + 1 by omega] at ihmp
        rw [he_step, ihm, ihmp]; dsimp [y0]; rw [homSeq_step Am N (-ν (N + 1)) (-ν N) hm1 hmN,
          Finset.sum_congr rfl hys_step, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hm1, hmN⟩) h,
          ← Finset.mul_sum]
        simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, neg_mul_eq_neg_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]; ring
  have he_k : e k = y0 k + ∑ s ∈ Finset.Icc 1 N, ys s k := by
    have h := hdecomp (N + 1 - k) (by omega); rwa [show N + 1 - (N + 1 - k) = k by omega] at h
  change |e k| ≤ _; rw [he_k]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [y0, abs_neg] using abs_homSeq_le hAm N (-ν (N + 1)) (-ν N) hk
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsN⟩
    have hden_ge : (1 : ℝ) ≤ 1 + Am / (s : ℝ) := by
      linarith [div_pos hAm (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < s)]
    have hα_le : |(1 + Am / (s : ℝ))⁻¹| ≤ 1 := by
      rw [abs_inv, abs_of_pos (by linarith)]; exact inv_le_one_of_one_le₀ hden_ge
    have hδ_le : max |δ s| 0 ≤ 8 * |η' s - θ s| := by
      rw [max_eq_left (abs_nonneg _)]; dsimp [δ]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [abs_nonneg (η' s - θ s)]
    by_cases hks : k ≤ s
    · have h1 := abs_homSeq_le hAm (s - 1) 0 (δ s) (by omega : k ≤ (s - 1) + 1)
      simp only [abs_zero] at h1
      have hs_cast : ((s - 1 : ℕ) : ℝ) + 2 ≤ (N : ℝ) + 2 := by
        exact_mod_cast (show s - 1 + 2 ≤ N + 2 by omega)
      have hmax_nn : 0 ≤ max |δ s| 0 := le_max_right _ _
      calc |ys s k| ≤ 6 * (((s - 1 : ℕ) : ℝ) + 2) * max |δ s| 0 := h1
        _ ≤ 6 * ((N : ℝ) + 2) * (8 * |η' s - θ s|) := by gcongr
        _ = 48 * ((N : ℝ) + 2) * |η' s - θ s| := by ring
    · dsimp [ys]; rw [homSeq_gt _ _ _ _ (by omega : (s - 1) + 1 < k), abs_zero]; positivity
private lemma cube_mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ((N : ℝ) + 1) ^ 3 * q ^ N ≤ B := by
  set u : ℝ := q ^ (1 / 4 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 _
  have hu1 : u < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  set c : ℝ := u⁻¹ - 1
  have hc : 0 < c := sub_pos.mpr ((one_lt_inv₀ hu0).mpr hu1)
  set M : ℝ := 1 + c + c⁻¹
  refine ⟨(M * c⁻¹) ^ 3, by positivity, fun N ↦ ?_⟩
  have hbern : 1 + (N : ℝ) * c ≤ (u⁻¹) ^ N := by
    have hb := one_add_mul_le_pow (by linarith [hc] : -2 ≤ c) N
    rwa [show 1 + c = u⁻¹ by dsimp [c]; ring] at hb
  have hlin : ((N : ℝ) + 1) * u ^ N ≤ M * c⁻¹ := by
    have hid : M * (1 + (N : ℝ) * c) =
        ((N : ℝ) + 1) * c + (1 + (N : ℝ) * c ^ 2 + c⁻¹ + (N : ℝ)) := by
      dsimp [M]; rw [add_mul, add_mul, mul_add, mul_add, mul_add, one_mul, mul_one,
        ← mul_assoc c⁻¹ (N : ℝ) c, mul_comm c⁻¹ (N : ℝ), mul_assoc (N : ℝ) c⁻¹ c,
        inv_mul_cancel₀ hc.ne', mul_one]; ring
    have hmul : ((N : ℝ) + 1) * c ≤ M * (1 + (N : ℝ) * c) := by
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N, inv_pos.mpr hc, sq_nonneg c]
    have h1 : (((N : ℝ) + 1) * u ^ N) * c ≤ M := calc
      (((N : ℝ) + 1) * u ^ N) * c = (((N : ℝ) + 1) * c) * u ^ N := by ring
      _ ≤ (M * (1 + (N : ℝ) * c)) * u ^ N := by gcongr
      _ ≤ (M * (u⁻¹) ^ N) * u ^ N := by gcongr
      _ = M * ((u⁻¹ * u) ^ N) := by rw [mul_pow]; ring
      _ = M := by rw [inv_mul_cancel₀ hu0.ne', one_pow, mul_one]
    calc ((N : ℝ) + 1) * u ^ N = (((N : ℝ) + 1) * u ^ N * c) * c⁻¹ := by field_simp [hc.ne']
      _ ≤ M * c⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hc.le)
  have hcube : ((N : ℝ) + 1) ^ 3 * (u ^ 3) ^ N ≤ (M * c⁻¹) ^ 3 := by
    have h3 := pow_le_pow_left₀ (by positivity) hlin 3
    rwa [mul_pow, ← pow_mul, mul_comm N 3, pow_mul] at h3
  have hq_eq : q = u ^ 3 * u := by
    dsimp [u]; rw [← Real.rpow_natCast (q ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hq0.le,
      ← Real.rpow_add hq0]; norm_num
  rw [hq_eq, mul_pow]
  calc ((N : ℝ) + 1) ^ 3 * ((u ^ 3) ^ N * u ^ N)
      = (((N : ℝ) + 1) ^ 3 * (u ^ 3) ^ N) * u ^ N := by ring
    _ ≤ (M * c⁻¹) ^ 3 * 1 := by gcongr; exact pow_le_one₀ hu0.le hu1.le
    _ = (M * c⁻¹) ^ 3 := mul_one _
private lemma genBetaRegComplex_deriv_eq_on_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hF'_holo : DifferentiableOn ℂ (deriv (genBetaRegComplex a b))
      {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))}) :
    (∀ z ∈ Set.Ioo (0 : ℝ) 1,
      deriv (genBetaRegComplex a b) (z : ℂ) = ((deriv (genBetaReg a b) z : ℝ) : ℂ)) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
      deriv (genBetaRegComplex a b) (z : ℂ) =
        (((deriv (genBetaRegComplex a b) (z : ℂ)).re : ℝ) : ℂ)) := by
  have hIoo : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      deriv (genBetaRegComplex a b) (z : ℂ) = ((deriv (genBetaReg a b) z : ℝ) : ℂ) := fun z hz ↦ by
    have hdC : HasDerivAt (fun t : ℝ ↦ genBetaRegComplex a b (t : ℂ))
        (deriv (genBetaRegComplex a b) (z : ℂ) * 1) z :=
      ((differentiableOn_genBetaRegComplex_compl_Ici ha).differentiableAt
        (isOpen_compl_Ici_one.mem_nhds (ofReal_mem_compl_Ici_one hz.2))).hasDerivAt.comp z
        Complex.ofRealCLM.hasDerivAt
    have hd_real : HasDerivAt (genBetaReg a b) (deriv (genBetaReg a b) z) z := by
      have hd := hasDerivAt_genBetaReg ha hb hz; rwa [← hd.deriv] at hd
    have hdR : HasDerivAt (fun t : ℝ ↦ genBetaRegComplex a b (t : ℂ))
        ((deriv (genBetaReg a b) z : ℝ) : ℂ) z := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hd_real).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact genBetaRegComplex_eq_genBetaReg ha hb ht
    simpa using hdC.unique hdR
  refine ⟨hIoo, fun z hz ↦ ?_⟩
  rcases hz.1.eq_or_lt with rfl | hz_pos
  · refine Complex.ext rfl ?_
    have hcont_im : ContinuousOn (fun t : ℝ ↦ (deriv (genBetaRegComplex a b) (t : ℂ)).im)
        (Set.Icc (0 : ℝ) (1 / 2)) := fun t ht ↦
      (Complex.continuous_im.continuousAt.comp ((hF'_holo.continuousOn.continuousAt
          (isOpen_compl_Ici_one.mem_nhds (ofReal_mem_compl_Ici_one (by linarith [ht.2])))).comp
          Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) (1 / 2)] 0 :=
      nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun _ h ↦ Set.Ioo_subset_Icc_self h)
    have hlim_zero : Tendsto (fun t : ℝ ↦ (deriv (genBetaRegComplex a b) (t : ℂ)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [hIoo t ⟨ht.1, by linarith [ht.2]⟩, Complex.ofReal_im]
    simpa using tendsto_nhds_unique ((hcont_im 0 ⟨le_rfl, by norm_num⟩).mono_left hsub) hlim_zero
  · rw [hIoo z ⟨hz_pos, by linarith [hz.2]⟩, Complex.ofReal_re]
private lemma chebAlgoApprox_decay_bound {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (1 : ℝ) (3 + Real.sqrt 8)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ k : Fin (N + 1), |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ C * ρ ^ (-(N : ℤ)) := by
  induction n generalizing ρ with
  | zero =>
    refine ⟨1, zero_lt_one, fun N _ ↦ ?_⟩
    have hzero : ∀ k : Fin (N + 1),
        |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| = 0 := fun k ↦ by
      have ha0 : a = Fin.elim0 := Subsingleton.elim _ _
      have hb0 : b = Fin.elim0 := Subsingleton.elim _ _
      subst ha0 hb0; rw [chebAlgoApprox_zero, chebBetaCoeff_zero_params_eq_init, sub_self, abs_zero]
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg zero_le_one (zpow_nonneg (zero_lt_one.trans hρ.1).le _)
  | succ n ih =>
    set ρ₁ := (ρ + (3 + Real.sqrt 8)) / 2
    have hρρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; linarith [hρ.2]
    have hρ₁_lt : ρ₁ < 3 + Real.sqrt 8 := by dsimp [ρ₁]; linarith [hρ.2]
    have hρ₁_gt1 : 1 < ρ₁ := hρ.1.trans hρρ₁
    have hρ₁_pos : 0 < ρ₁ := zero_lt_one.trans hρ₁_gt1
    have ha' : ∀ i : Fin n, 0 < Fin.init a i := fun i ↦ ha i.castSucc
    have hb' : ∀ i : Fin n, 0 < Fin.init b i := fun i ↦ hb i.castSucc
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := ih ha' hb' ⟨hρ₁_gt1, hρ₁_lt⟩
    set Am := ∑ i : Fin (n + 1), a i
    have hAm_pos : 0 < Am := Finset.sum_pos (fun i _ ↦ ha i) ⟨Fin.last n, Finset.mem_univ _⟩
    set bm := b (Fin.last n)
    set Ω := {z : ℂ | z ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))}
    let FExt : ℝ → ℝ := fun z ↦ (genBetaRegComplex a b (z : ℂ)).re
    let F'Ext : ℝ → ℝ := fun z ↦ (deriv (genBetaRegComplex a b) (z : ℂ)).re
    let fExt : ℝ → ℝ := fun z ↦ (genBetaRegComplex (Fin.init a) (Fin.init b) (z : ℂ)).re
    let hExt : ℝ → ℝ := fun z ↦ (1 - z) ^ (bm - 1) * fExt z
    have hF_holo : DifferentiableOn ℂ (genBetaRegComplex a b) Ω :=
      differentiableOn_genBetaRegComplex_compl_Ici ha
    have hF'_holo : DifferentiableOn ℂ (deriv (genBetaRegComplex a b)) Ω :=
      hF_holo.deriv isOpen_compl_Ici_one
    have hf_holo : DifferentiableOn ℂ (genBetaRegComplex (Fin.init a) (Fin.init b)) Ω :=
      differentiableOn_genBetaRegComplex_compl_Ici ha'
    have hh_holo : DifferentiableOn ℂ (fun w : ℂ ↦
        ((1 - w) ^ ((bm - 1 : ℝ) : ℂ)) * genBetaRegComplex (Fin.init a) (Fin.init b) w) Ω :=
      fun w hw ↦ (((differentiableAt_id.const_sub 1).cpow_const (c := ((bm - 1 : ℝ) : ℂ))
          (mem_compl_Ici_one_iff_slitPlane.mp hw)).mul
          (hf_holo.differentiableAt (isOpen_compl_Ici_one.mem_nhds hw))).differentiableWithinAt
    obtain ⟨hF'_eq_Ioo, hF'_eq_Icc⟩ := genBetaRegComplex_deriv_eq_on_Icc ha hb hF'_holo
    have hh_eq_Icc : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        ((1 - (z : ℂ)) ^ ((bm - 1 : ℝ) : ℂ)) *
          genBetaRegComplex (Fin.init a) (Fin.init b) (z : ℂ) = (hExt z : ℂ) := fun z hz ↦ by
      rw [genBetaRegComplex_re_eq_on_Icc ha' hb' hz, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (by linarith [hz.2] : 0 ≤ 1 - z), ← Complex.ofReal_mul]
    obtain ⟨C_ν, hC_ν_pos, hC_ν⟩ :=
      chebCoeff_decay_of_analytic_slit hF'_holo hF'_eq_Icc ⟨hρ₁_pos, hρ₁_lt⟩
    obtain ⟨C_f, hC_f_pos, hC_f⟩ := chebCoeff_decay_of_analytic_slit hf_holo
      (fun z hz ↦ genBetaRegComplex_re_eq_on_Icc ha' hb' hz) ⟨hρ₁_pos, hρ₁_lt⟩
    obtain ⟨C_θ, hC_θ_pos, hC_θ⟩ :=
      chebCoeff_decay_of_analytic_slit hh_holo hh_eq_Icc ⟨hρ₁_pos, hρ₁_lt⟩
    have hfExt_cont : ContinuousOn fExt (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_of_holo_eq (fun _ hz ↦ by linarith [hz.2]) hf_holo
        (fun z hz ↦ genBetaRegComplex_re_eq_on_Icc ha' hb' hz)
    have hFExt_cont : ContinuousOn FExt (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_of_holo_eq (fun _ hz ↦ by linarith [hz.2]) hF_holo
        (fun z hz ↦ genBetaRegComplex_re_eq_on_Icc ha hb hz)
    have hF'Ext_cont : ContinuousOn F'Ext (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_of_holo_eq (fun _ hz ↦ by linarith [hz.2]) hF'_holo hF'_eq_Icc
    have hFExt_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt FExt (F'Ext z) z := fun z hz ↦ by
      have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
      have hd := hasDerivAt_genBetaReg ha hb hz01
      have hF'z : F'Ext z = (((1 - z) ^ (bm - 1) * genBetaReg (Fin.init a) (Fin.init b) z -
          Am * genBetaReg a b z) / z) := by
        dsimp [F'Ext]; rw [hF'_eq_Ioo z hz01, Complex.ofReal_re, hd.deriv]
      rw [hF'z]; refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hz01] with t ht
      dsimp [FExt]; rw [genBetaRegComplex_eq_genBetaReg ha hb ht, Complex.ofReal_re]
    have hode_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2),
        Am * FExt z + z * F'Ext z = (1 - z) ^ (bm - 1) * fExt z := fun z hz ↦ by
      have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
      dsimp [FExt, F'Ext, fExt]; rw [genBetaRegComplex_eq_genBetaReg ha hb hz01,
        genBetaRegComplex_eq_genBetaReg ha' hb' hz01, hF'_eq_Ioo z hz01]
      exact genBetaReg_ode ha hb hz01
    have hξ_eq : ∀ k : ℕ, chebBetaCoeff a b k = chebCoeff FExt k := fun k ↦ by
      rw [chebBetaCoeff_def]; exact chebCoeff_congr_on_Ioo (fun z hz ↦ by
        dsimp [FExt]; rw [genBetaRegComplex_eq_genBetaReg ha hb ⟨hz.1, by linarith [hz.2]⟩,
          Complex.ofReal_re]) k
    have hf_coeff_eq : ∀ k : ℕ, chebBetaCoeff (Fin.init a) (Fin.init b) k = chebCoeff fExt k :=
      fun k ↦ by
        rw [chebBetaCoeff_def]; exact chebCoeff_congr_on_Ioo (fun z hz ↦ by
          dsimp [fExt]; rw [genBetaRegComplex_eq_genBetaReg ha' hb' ⟨hz.1, by linarith [hz.2]⟩,
            Complex.ofReal_re]) k
    let Mb := max (1 : ℝ) ((1 / 2 : ℝ) ^ (bm - 1))
    let K_η := 2 * Mb * C₀ + 2 * (Mb * C_f + C_θ) / (ρ₁ - 1)
    have hK_η_pos : 0 < K_η := by have : 0 < ρ₁ - 1 := sub_pos.mpr hρ₁_gt1; positivity
    let K_e := 12 * C_ν + 96 * K_η
    let K_step := max (Am⁻¹ * (K_η + (1 / 2) * K_e)) (2 * K_e)
    have hK_step_pos : 0 < K_step := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨B, hB_pos, hB⟩ := cube_mul_pow_le (div_pos (zero_lt_one.trans hρ.1) hρ₁_pos)
      ((div_lt_one hρ₁_pos).mpr hρρ₁)
    refine ⟨K_step * B, mul_pos hK_step_pos hB_pos, fun N hN1 ↦ ?_⟩
    let p := chebAlgoApprox (Fin.init a) (Fin.init b) N
    let η := chebAlgoStep2 N bm (chebAlgoStep1 N p)
    let η' : ℕ → ℝ := fun s ↦ if hs : s ≤ N then η ⟨s, Nat.lt_succ_of_le hs⟩ else 0
    let μ := chebAlgoStep3 N Am η; let ν := chebCoeff F'Ext; let θ := chebCoeff hExt
    let E : ℝ := ((N : ℝ) + 1) ^ 2 * ρ₁ ^ (-(N : ℤ))
    have hη_bound : ∀ j : Fin (N + 1), |η j - θ j.1| ≤ K_η * ρ₁ ^ (-(N : ℤ)) := fun j ↦ by
      have hq := chebAlgoStep2_quadrature_error hfExt_cont hC_f_pos hC_θ_pos hρ₁_gt1 hC_f hC_θ N p j
      dsimp only at hq
      have hsum_p : ∑ r : Fin (N + 1), |p r - chebCoeff fExt r.1| ≤ C₀ * ρ₁ ^ (-(N : ℤ)) := by
        have heq : ∑ r : Fin (N + 1), |p r - chebCoeff fExt r.1| =
            ∑ r : Fin (N + 1), |p r - chebBetaCoeff (Fin.init a) (Fin.init b) r.1| :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hf_coeff_eq]
        rw [heq]; exact hC₀ N hN1
      calc |η j - θ j.1| ≤ 2 * Mb * ∑ r : Fin (N + 1), |p r - chebCoeff fExt r.1| +
            2 * (Mb * C_f + C_θ) / (ρ₁ - 1) * ρ₁ ^ (-(N : ℤ)) := hq
        _ ≤ 2 * Mb * (C₀ * ρ₁ ^ (-(N : ℤ))) +
              2 * (Mb * C_f + C_θ) / (ρ₁ - 1) * ρ₁ ^ (-(N : ℤ)) := by gcongr
        _ = K_η * ρ₁ ^ (-(N : ℤ)) := by dsimp [K_η]; ring
    have hν_rec : ∀ m : ℕ, 1 ≤ m → m ≤ N →
        ν (m - 1) = (1 + Am / (m : ℝ))⁻¹ * (8 * θ m - 2 * ν m - ν (m + 1) * (1 - Am / (m : ℝ))) :=
      fun m hm1 _ ↦ cheb_ode_coeff_rec hm1 hAm_pos
        (cheb_ode_coeff_succ_Ioo hFExt_cont hFExt_deriv hF'Ext_cont hode_Ioo hm1)
    have hη'_eq : ∀ s : ℕ, (hs : s ≤ N) → η' s = η ⟨s, Nat.lt_succ_of_le hs⟩ := fun s hs ↦ by
      dsimp [η']; split_ifs; rfl
    have he_bound : ∀ idx : ℕ, idx ≤ N + 1 → |μ idx - ν idx| ≤ K_e * E := fun idx hidx ↦ by
      have hinh := cheb_backward_inhom_bound hAm_pos hη'_eq hν_rec hidx
      have hν_max : max |ν N| |ν (N + 1)| ≤ C_ν * ρ₁ ^ (-(N : ℤ)) := by
        refine max_le (hC_ν N) ((hC_ν (N + 1)).trans ?_)
        have hstep_le : ρ₁ ^ (-((N + 1 : ℕ) : ℤ)) ≤ ρ₁ ^ (-(N : ℤ)) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          exact inv_anti₀ (pow_pos hρ₁_pos N) (pow_le_pow_right₀ hρ₁_gt1.le (Nat.le_succ N))
        gcongr
      have hsum_η : ∑ s ∈ Finset.Icc 1 N, |η' s - θ s| ≤ ((N : ℝ) + 1) * (K_η * ρ₁ ^ (-(N : ℤ))) :=
        calc _ ≤ ∑ _s ∈ Finset.Icc 1 N, K_η * ρ₁ ^ (-(N : ℤ)) := Finset.sum_le_sum fun s hs ↦ by
                  rw [hη'_eq s (Finset.mem_Icc.mp hs).2]; exact hη_bound _
          _ = (N : ℝ) * (K_η * ρ₁ ^ (-(N : ℤ))) := by simp [Nat.card_Icc]
          _ ≤ ((N : ℝ) + 1) * (K_η * ρ₁ ^ (-(N : ℤ))) := by gcongr; linarith
      have hN2 : (N : ℝ) + 2 ≤ 2 * ((N : ℝ) + 1) := by linarith
      have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
      have hN1_sq : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
      calc |μ idx - ν idx|
          ≤ 6 * ((N : ℝ) + 2) * max |ν N| |ν (N + 1)| +
              48 * ((N : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, |η' s - θ s| := hinh
        _ ≤ 6 * (2 * ((N : ℝ) + 1)) * (C_ν * ρ₁ ^ (-(N : ℤ))) +
              48 * (2 * ((N : ℝ) + 1)) * (((N : ℝ) + 1) * (K_η * ρ₁ ^ (-(N : ℤ)))) := by gcongr
        _ ≤ 12 * ((N : ℝ) + 1) ^ 2 * (C_ν * ρ₁ ^ (-(N : ℤ))) +
              96 * ((N : ℝ) + 1) ^ 2 * (K_η * ρ₁ ^ (-(N : ℤ))) := by
              nlinarith [show 0 ≤ C_ν * ρ₁ ^ (-(N : ℤ)) by positivity]
        _ = K_e * E := by dsimp [K_e, E]; ring
    have hk_term : ∀ k : Fin (N + 1),
        |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ K_step * E := fun k ↦ by
      rw [chebAlgoApprox_succ, hξ_eq]
      change |chebAlgoStep4 N Am η μ k - chebCoeff FExt k.1| ≤ _
      have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
      have hN1_sq : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, Nat.succ_pos N⟩ := Fin.ext hk0
        rw [hk_eq, chebAlgoStep4_zero]
        have hode0 := cheb_ode_coeff_zero_Ioo hFExt_cont hF'Ext_cont hode_Ioo
        have hξ0 : chebCoeff FExt 0 = Am⁻¹ * (θ 0 - (1 / 4 : ℝ) * (ν 0 + ν 1)) := by
          rw [eq_inv_mul_iff_mul_eq₀ hAm_pos.ne']; dsimp [ν, θ] at hode0 ⊢; linarith
        have hdiff0 : Am⁻¹ * (η ⟨0, Nat.succ_pos N⟩ - (1 / 4 : ℝ) * (μ 0 + μ 1)) -
            Am⁻¹ * (θ 0 - (1 / 4 : ℝ) * (ν 0 + ν 1)) =
            Am⁻¹ * ((η ⟨0, Nat.succ_pos N⟩ - θ 0) - (1 / 4 : ℝ) * ((μ 0 - ν 0) + (μ 1 - ν 1))) := by
          ring
        rw [hξ0, hdiff0, abs_mul, abs_of_pos (inv_pos.mpr hAm_pos)]
        have habs0 : |(η ⟨0, Nat.succ_pos N⟩ - θ 0) - (1 / 4 : ℝ) * ((μ 0 - ν 0) + (μ 1 - ν 1))| ≤
            K_η * ρ₁ ^ (-(N : ℤ)) + (1 / 4 : ℝ) * (K_e * E + K_e * E) := by
          have h4 : |(1 / 4 : ℝ) * ((μ 0 - ν 0) + (μ 1 - ν 1))| ≤
              (1 / 4 : ℝ) * (|μ 0 - ν 0| + |μ 1 - ν 1|) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
          have htri : |(η ⟨0, Nat.succ_pos N⟩ - θ 0) - (1 / 4 : ℝ) * ((μ 0 - ν 0) + (μ 1 - ν 1))| ≤
              |η ⟨0, Nat.succ_pos N⟩ - θ 0| + (1 / 4 : ℝ) * (|μ 0 - ν 0| + |μ 1 - ν 1|) :=
            (abs_sub _ _).trans (add_le_add_right h4 _)
          have hη0 := hη_bound ⟨0, Nat.succ_pos N⟩
          have he0 := he_bound 0 (Nat.zero_le _); have he1 := he_bound 1 (by omega)
          linarith
        calc Am⁻¹ * |(η ⟨0, Nat.succ_pos N⟩ - θ 0) - (1 / 4 : ℝ) * ((μ 0 - ν 0) + (μ 1 - ν 1))|
            ≤ Am⁻¹ * (K_η * ρ₁ ^ (-(N : ℤ)) + (1 / 4 : ℝ) * (K_e * E + K_e * E)) :=
                mul_le_mul_of_nonneg_left habs0 (inv_nonneg.mpr hAm_pos.le)
          _ ≤ (Am⁻¹ * (K_η + (1 / 2) * K_e)) * E := by
                dsimp [E]; nlinarith [show 0 ≤ Am⁻¹ * (K_η * ρ₁ ^ (-(N : ℤ))) by positivity]
          _ ≤ K_step * E := mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp [E]; positivity)
      · have hk1 : 1 ≤ k.1 := Nat.one_le_iff_ne_zero.mpr hk0
        rw [chebAlgoStep4_of_pos N Am η μ k hk1,
          chebCoeff_antideriv_rel hFExt_cont hFExt_deriv hF'Ext_cont hk1]
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h8k_ge1 : (1 : ℝ) ≤ 8 * (k : ℝ) := by linarith
        rw [show (μ (k.1 - 1) - μ (k.1 + 1)) / (8 * (k : ℝ)) -
            (ν (k.1 - 1) - ν (k.1 + 1)) / (8 * (k : ℝ)) =
            ((μ (k.1 - 1) - ν (k.1 - 1)) - (μ (k.1 + 1) - ν (k.1 + 1))) / (8 * (k : ℝ)) by ring,
          abs_div, abs_of_pos (zero_lt_one.trans_le h8k_ge1)]
        calc |(μ (k.1 - 1) - ν (k.1 - 1)) - (μ (k.1 + 1) - ν (k.1 + 1))| / (8 * (k : ℝ))
            ≤ (|μ (k.1 - 1) - ν (k.1 - 1)| + |μ (k.1 + 1) - ν (k.1 + 1)|) / 1 :=
                div_le_div₀ (by positivity) (abs_sub _ _) zero_lt_one h8k_ge1
          _ ≤ K_e * E + K_e * E := by
                rw [div_one]; exact add_le_add (he_bound (k.1 - 1) (by omega))
                  (he_bound (k.1 + 1) (by omega))
          _ = (2 * K_e) * E := by ring
          _ ≤ K_step * E := mul_le_mul_of_nonneg_right (le_max_right _ _) (by dsimp [E]; positivity)
    calc ∑ k : Fin (N + 1), |chebAlgoApprox a b N k - chebBetaCoeff a b k.1|
        ≤ ∑ _k : Fin (N + 1), K_step * E := Finset.sum_le_sum fun k _ ↦ hk_term k
      _ = K_step * (((N : ℝ) + 1) ^ 3 * (ρ / ρ₁) ^ N) * ρ ^ (-(N : ℤ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]; dsimp [E]
            rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv (a := ρ), mul_pow,
              show K_step * (((N : ℝ) + 1) ^ 3 * (ρ ^ N * (ρ₁⁻¹) ^ N)) * (ρ ^ N)⁻¹ =
                K_step * ((N : ℝ) + 1) ^ 3 * (ρ₁⁻¹) ^ N * (ρ ^ N * (ρ ^ N)⁻¹) by ring,
              mul_inv_cancel₀ (pow_pos (zero_lt_one.trans hρ.1) N).ne', mul_one]; ring
      _ ≤ (K_step * B) * ρ ^ (-(N : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB N) hK_step_pos.le)
              (zpow_nonneg (zero_lt_one.trans hρ.1).le _)

/-- **Theorem 2** (`\label{thm_Chebyshev_bound}`, Equation `\label{eqn_xi_n_k_bound}`):
for any $n \ge 0$, $a_i > 0$, and $b_i > 0$, the Chebyshev expansion algorithm produces
approximations $\hat{\xi}_k^{(n)} = \mathrm{chebAlgoApprox}\ a\ b\ N\ k$ satisfying
$$|\hat{\xi}_k^{(n)} - \xi_k^{(n)}| < C \cdot 3^{-8N/5}$$
uniformly in $0 \le k \le N$ for all $N \ge 1$. -/
theorem thm_Chebyshev_bound {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ k : Fin (N + 1),
      |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| < C * (3 : ℝ) ^ (-(8 * (N : ℝ) / 5)) := by
  have h58_lt : (5.8 : ℝ) < 3 + Real.sqrt 8 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2.8 : ℝ) ^ 2 < 8)]
  obtain ⟨C, hC_pos, hC⟩ := chebAlgoApprox_decay_bound ha hb ⟨by norm_num, h58_lt⟩
  refine ⟨C, hC_pos, fun N hN1 k ↦ ?_⟩
  have hle : |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ C * (5.8 : ℝ) ^ (-(N : ℤ)) :=
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans (hC N hN1)
  have hpow_lt : (5.8 : ℝ) ^ (-(N : ℤ)) < (3 : ℝ) ^ (-(8 * (N : ℝ) / 5)) := by
    rw [zpow_neg, zpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    refine inv_strictAnti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
    have h5_lt : ((3 : ℝ) ^ (8 * (N : ℝ) / 5)) ^ (5 : ℕ) < ((5.8 : ℝ) ^ N) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (8 * (N : ℝ) / 5)) 5,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (8 * (N : ℝ) / 5) * (5 : ℕ) = ((8 * N : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul (3 : ℝ) 8 N, ← pow_mul (5.8 : ℝ) N 5, mul_comm N 5,
        pow_mul (5.8 : ℝ) 5 N]
      exact pow_lt_pow_left₀ (by norm_num : (3 : ℝ) ^ 8 < (5.8 : ℝ) ^ 5) (by positivity)
        (by omega : N ≠ 0)
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : 5 ≠ 0)).mp h5_lt
  exact hle.trans_lt (mul_lt_mul_of_pos_left hpow_lt hC_pos)

/-- Improved exponential convergence bound (Section 4.2, Remark following Theorem
`thm_Chebyshev_bound`, with corrected upper endpoint $3 + \sqrt{8}$): for every
$\rho \in (0, 3 + \sqrt{8})$,
$\max_{0 \le k \le N} |\hat{\xi}_k^{(n)} - \xi_k^{(n)}| = O(\rho^{-N})$. -/
theorem thm_Chebyshev_bound_of_lt {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (3 + Real.sqrt 8)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ k : Fin (N + 1),
      |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ C * ρ ^ (-(N : ℤ)) := by
  by_cases hρ1 : ρ ≤ 1
  · have h2_lt : (2 : ℝ) < 3 + Real.sqrt 8 := by linarith [Real.sqrt_nonneg 8]
    obtain ⟨C, hC_pos, hC⟩ := chebAlgoApprox_decay_bound ha hb ⟨by norm_num, h2_lt⟩
    refine ⟨C, hC_pos, fun N hN1 k ↦ ?_⟩
    have hle : |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ C * (2 : ℝ) ^ (-(N : ℤ)) :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans (hC N hN1)
    have hpow_le : (2 : ℝ) ^ (-(N : ℤ)) ≤ ρ ^ (-(N : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hρ.1 N) (pow_le_pow_left₀ hρ.1.le (hρ1.trans (by norm_num)) N)
    exact hle.trans (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
  · push Not at hρ1
    obtain ⟨C, hC_pos, hC⟩ := chebAlgoApprox_decay_bound ha hb ⟨hρ1, hρ.2⟩
    refine ⟨C, hC_pos, fun N hN1 k ↦ ?_⟩
    exact (Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans (hC N hN1)

end Papers.arxiv_2305_00846
