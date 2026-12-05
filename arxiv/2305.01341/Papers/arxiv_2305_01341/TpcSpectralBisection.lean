module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.TpcOptimization
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Resolvent Power Functions and Bisection Dual Multiplier Search

Unitary eigenvalue-decomposition (EVD) rational power functions $f_l(\lambda_l)$ and
$f_{k_l^u}(\lambda_{k_l^u})$ for the closed-form regularized transmit precoders, strict
decreasing monotonicity, asymptotic decay, explicit closed-form bisection multiplier upper bounds,
unique positive dual root existence, Karush-Kuhn-Tucker (KKT) optimal precoder construction, and
midpoint bisection convergence with $\log_2((\lambda_u - \lambda_l)/\varepsilon_{bi})$ iteration
complexity.

## Main declarations

* `Papers.arxiv_2305_01341.bsPowerOfDual`, `Papers.arxiv_2305_01341.ulPowerOfDual`,
  `Papers.arxiv_2305_01341.dlSpectralZ`, `Papers.arxiv_2305_01341.ulSpectralZ`,
  `Papers.arxiv_2305_01341.bsPowerSpectral`, `Papers.arxiv_2305_01341.ulPowerSpectral`,
  `Papers.arxiv_2305_01341.bsPowerOfDual_eq_spectral`,
  `Papers.arxiv_2305_01341.ulPowerOfDual_eq_spectral`,
  `Papers.arxiv_2305_01341.isFeasiblePrecoder_optPrecoderOfDual_iff`: unitary EVD power
  functions $f_l(\lambda_l)$ and $f_{k_l^u}(\lambda_{k_l^u})$, rational spectral identities,
  and dual feasibility equivalence.
* `Papers.arxiv_2305_01341.bsPowerOfDual_antitone`,
  `Papers.arxiv_2305_01341.ulPowerOfDual_antitone`,
  `Papers.arxiv_2305_01341.bsPowerOfDual_continuousOn_and_tendsto`,
  `Papers.arxiv_2305_01341.ulPowerOfDual_continuousOn_and_tendsto`: monotonicity, continuity on
  $(0, \infty)$, and asymptotic decay to zero.
* `Papers.arxiv_2305_01341.dual_root_bs_le_sqrt`,
  `Papers.arxiv_2305_01341.dual_root_ul_le_sqrt`,
  `Papers.arxiv_2305_01341.exists_unique_dual_root_bs`,
  `Papers.arxiv_2305_01341.exists_unique_dual_root_ul`,
  `Papers.arxiv_2305_01341.exists_kkt_optimal_precoder`,
  `Papers.arxiv_2305_01341.exists_kkt_positive_dual_or_psd_saturated`,
  `Papers.arxiv_2305_01341.exists_kkt_optimal_precoder_of_active_or_posDef`,
  `Papers.arxiv_2305_01341.exists_kkt_optimal_precoder_of_strictly_active`,
  `Papers.arxiv_2305_01341.exists_eps_optimal_optPrecoderOfDual_of_psd`: closed-form
  bisection upper bounds, unique positive dual multiplier attainment, PSD/active KKT dichotomy,
  and KKT/epsilon-optimal precoder synthesis.
* `Papers.arxiv_2305_01341.dualBisectStep`, `Papers.arxiv_2305_01341.dualBisectIterates`,
  `Papers.arxiv_2305_01341.dualBisectIterates_contains_root`,
  `Papers.arxiv_2305_01341.dualBisectIterates_width_le_of_logb_le`,
  `Papers.arxiv_2305_01341.bsDualBisect_converges`,
  `Papers.arxiv_2305_01341.ulDualBisect_converges`,
  `Papers.arxiv_2305_01341.bsDualBisect_converges_from_zero`,
  `Papers.arxiv_2305_01341.ulDualBisect_converges_from_zero`: explicit bisection search
  iterates, root enclosure invariants, convergence from $\lambda_l = 0$ and $\lambda_l > 0$,
  and $\log_2$ iteration count guarantee.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`):

* Section III (`TWC.tex`, lines 462–483, equations (29)–(32)): `bsPowerOfDual`, `ulPowerOfDual`,
  `dlSpectralZ`, `ulSpectralZ`,
  `bsPowerSpectral`, `ulPowerSpectral`, `exists_unique_dual_root_bs`,
  `exists_unique_dual_root_ul`, `exists_kkt_optimal_precoder`,
  `exists_kkt_positive_dual_or_psd_saturated`, `dualBisectIterates`,
  `bsDualBisect_converges_from_zero`, `ulDualBisect_converges_from_zero`.
* Section IV-D (`TWC.tex`, line 714): `dualBisectIterates_width_le_of_logb_le`,
  `bsDualBisect_converges`, `ulDualBisect_converges`, `bsDualBisect_converges_from_zero`,
  `ulDualBisect_converges_from_zero`.

## Formalization notes

* `TWC.tex`, line 462 informally calls $\{\mathbf{A}_l, \mathbf{A}_{k_l^u}\}$ "complex
  symmetric matrices" and $\tilde{\mathbf{Q}}$ an "orthogonal matrix" satisfying
  $\tilde{\mathbf{Q}}\tilde{\mathbf{Q}}^H = \tilde{\mathbf{Q}}^H\tilde{\mathbf{Q}} = \mathbf{I}$.
  In equations (24)–(25) (`dlQuadMatrix`, `ulQuadMatrix`), these matrices are Hermitian
  positive-semidefinite (`dlQuadMatrix_posSemidef`, `ulQuadMatrix_posSemidef`) and diagonalized
  by unitary matrices (`Matrix.IsHermitian.eigenvectorUnitary`), yielding
  `bsPowerOfDual_eq_spectral` and `ulPowerOfDual_eq_spectral`.
* `TWC.tex`, line 716 prints $\lambda_u - \lambda_u$ inside $\log_2((\lambda_u - \lambda_u) /
  \varepsilon_{bi})$ in the overall CCM and SCA complexity bounds, a typographical slip for
  $\lambda_u - \lambda_l$ as written on `TWC.tex`, line 714 and formalized in
  `dualBisectIterates_width_le_of_logb_le`.
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Spectral Resolvent and Rational Power-Function Preliminaries -/

section SpectralResolventCore

private lemma posSemidef_sum_univ' {α m : Type*} [Fintype α]
    (f : α → Matrix m m ℂ) (hf : ∀ a, (f a).PosSemidef) : (∑ a : α, f a).PosSemidef :=
  Finset.sum_induction f (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb)
    Matrix.PosSemidef.zero fun a _ ↦ hf a

private lemma posDef_add_smul_one_posDef {m : Type*} [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosDef :=
  hA.add_posSemidef (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam))

private lemma re_diag_nonneg_of_posSemidef {m : Type*} [Finite m]
    {P : Matrix m m ℂ} (hP : P.PosSemidef) (i : m) : 0 ≤ Complex.re (P i i) := by
  classical
  cases nonempty_fintype m
  have hq := hP.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ P *ᵥ Pi.single i (1 : ℂ) = P i i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq] at hq
  exact (Complex.nonneg_iff.mp hq).1

private lemma eig_add_pos_of_add_smul_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {lam : ℝ}
    (hM : (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosDef) (i : m) :
    0 < hA.eigenvalues i + lam := by
  let v : m → ℂ := hA.eigenvectorBasis i
  have hnorm : star v ⬝ᵥ v = 1 := by
    have hn : inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]; norm_num
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hn
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, star_zero, zero_dotProduct] at hnorm; exact zero_ne_one hnorm
  have hAv : A *ᵥ v = ((hA.eigenvalues i : ℝ) : ℂ) • v := by
    simpa [v, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have hdot : star v ⬝ᵥ (A + (lam : ℂ) • (1 : Matrix m m ℂ)) *ᵥ v =
      ((hA.eigenvalues i + lam : ℝ) : ℂ) := by
    rw [Matrix.add_mulVec, hAv, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul,
      Complex.ofReal_add, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hpos := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hv_ne)).1
  rw [hdot, Complex.ofReal_re] at hpos
  exact hpos

private lemma re_trace_resolvent_sq_mul_eq_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (C : Matrix m m ℂ) {lam : ℝ}
    (hM : (A + (lam : ℂ) • (1 : Matrix m m ℂ)).PosDef) :
    let Q : Matrix m m ℂ := hA.eigenvectorUnitary
    let Z : Matrix m m ℂ := Qᴴ * C * Q
    Complex.re (((A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹)ᴴ *
        (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * C).trace =
      ∑ i : m, Complex.re (Z i i) / (hA.eigenvalues i + lam) ^ 2 := by
  intro Q Z
  let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ ((hA.eigenvalues i + lam : ℝ) : ℂ)
  let Dinv : Matrix m m ℂ := Matrix.diagonal fun i ↦ (((hA.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)
  let Dsq : Matrix m m ℂ := Matrix.diagonal fun i ↦ ((((hA.eigenvalues i + lam) ^ 2)⁻¹ : ℝ) : ℂ)
  have hQQH : Q * Qᴴ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hQHQ : Qᴴ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = Q * Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) * Qᴴ := by
    simpa [Q, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply,
      Matrix.mul_assoc] using hA.spectral_theorem
  have hlam1 : (lam : ℂ) • (1 : Matrix m m ℂ) =
      Q * Matrix.diagonal (fun _ : m ↦ (lam : ℂ)) * Qᴴ := by
    have hd : Matrix.diagonal (fun _ : m ↦ (lam : ℂ)) = (lam : ℂ) • (1 : Matrix m m ℂ) := by
      ext r c; by_cases h : r = c <;> simp [h]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQH]
  have hd_sum : Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) +
      Matrix.diagonal (fun _ : m ↦ (lam : ℂ)) = D := by
    ext r c; by_cases h : r = c <;> simp [D, h, Complex.ofReal_add]
  have hM_eq : A + (lam : ℂ) • (1 : Matrix m m ℂ) = Q * D * Qᴴ :=
    (congrArg₂ (· + ·) hspec hlam1).trans (by rw [← Matrix.add_mul, ← Matrix.mul_add, hd_sum])
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : m ↦ ((hA.eigenvalues i + lam : ℝ) : ℂ) *
        (((hA.eigenvalues i + lam)⁻¹ : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (eig_add_pos_of_add_smul_posDef hA hM i).ne',
        Complex.ofReal_one]
    rw [h1, Matrix.diagonal_one]
  have hprod : (A + (lam : ℂ) • (1 : Matrix m m ℂ)) * (Q * Dinv * Qᴴ) = 1 := by
    calc
      (A + (lam : ℂ) • (1 : Matrix m m ℂ)) * (Q * Dinv * Qᴴ)
          = Q * D * (Qᴴ * Q) * Dinv * Qᴴ := by rw [hM_eq]; simp only [Matrix.mul_assoc]
      _ = Q * (D * Dinv) * Qᴴ := by rw [hQHQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hQQH]
  have hdet : IsUnit (A + (lam : ℂ) • (1 : Matrix m m ℂ)).det :=
    isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hR_spec : (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ = Q * Dinv * Qᴴ := by
    have hinv := congrArg (fun X ↦ (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * X) hprod
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
      Matrix.mul_one] using hinv.symm
  have hDsq : Dinv * Dinv = Dsq := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [← Complex.ofReal_mul]; congr 1; rw [← inv_pow, sq]
  have hR2 : (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ *
      (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ = Q * Dsq * Qᴴ := by
    calc
      (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * (A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹
          = Q * Dinv * (Qᴴ * Q) * Dinv * Qᴴ := by rw [hR_spec]; simp only [Matrix.mul_assoc]
      _ = Q * Dsq * Qᴴ := by rw [hQHQ, Matrix.mul_one, ← hDsq]; simp only [Matrix.mul_assoc]
  have htr : (Q * Dsq * Qᴴ * C).trace = (Dsq * Z).trace := by
    calc
      (Q * Dsq * Qᴴ * C).trace = (Q * (Dsq * Qᴴ * C)).trace := by simp only [Matrix.mul_assoc]
      _ = (Dsq * Qᴴ * C * Q).trace := Matrix.trace_mul_comm Q (Dsq * Qᴴ * C)
      _ = (Dsq * Z).trace := by simp only [Z, Matrix.mul_assoc]
  rw [hM.inv.isHermitian.eq, hR2, htr]
  simp only [Dsq, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]

private noncomputable def spectralRationalFn {m : Type*} [Fintype m] (z eig : m → ℝ)
    (lam : ℝ) : ℝ := ∑ i : m, z i / (eig i + lam) ^ 2

private lemma tendsto_sum_finset {α X : Type*} (s : Finset α) {f : α → X → ℝ} {l : Filter X}
    {y : α → ℝ} (hf : ∀ a ∈ s, Filter.Tendsto (f a) l (nhds (y a))) :
    Filter.Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (nhds (∑ a ∈ s, y a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma spectralRationalFn_antitoneOn {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i) :
    AntitoneOn (spectralRationalFn z eig) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hx_pos : 0 < eig i + x := by linarith [heig i]
  exact div_le_div_of_nonneg_left (hz i) (sq_pos_of_pos hx_pos)
    (pow_le_pow_left₀ hx_pos.le (by linarith) 2)

private lemma spectralRationalFn_strictAntiOn_of_pos {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) {s : Set ℝ}
    (hpos : ∀ x ∈ s, ∀ i, 0 < eig i + x) (hsum : 0 < ∑ i : m, z i) :
    StrictAntiOn (spectralRationalFn z eig) s := by
  intro x hx y _ hxy
  have hex : ∃ i₀ : m, 0 < z i₀ := by
    by_contra! hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i]
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hx_pos : 0 < eig i + x := hpos x hx i
    exact div_le_div_of_nonneg_left (hz i) (sq_pos_of_pos hx_pos)
      (pow_le_pow_left₀ hx_pos.le (by linarith) 2)
  · have hx_pos : 0 < eig i₀ + x := hpos x hx i₀
    exact div_lt_div_of_pos_left hi₀ (sq_pos_of_pos hx_pos)
      (pow_lt_pow_left₀ (by linarith) hx_pos.le (by decide))

private lemma spectralRationalFn_strictAntiOn {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i) (hsum : 0 < ∑ i : m, z i) :
    StrictAntiOn (spectralRationalFn z eig) (Set.Ioi 0) :=
  spectralRationalFn_strictAntiOn_of_pos hz
    (fun _ hx i ↦ add_pos_of_nonneg_of_pos (heig i) (Set.mem_Ioi.mp hx)) hsum

private lemma spectralRationalFn_strictAntiOn_nonneg {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 < eig i) (hsum : 0 < ∑ i : m, z i) :
    StrictAntiOn (spectralRationalFn z eig) (Set.Ici 0) :=
  spectralRationalFn_strictAntiOn_of_pos hz
    (fun _ hx i ↦ add_pos_of_pos_of_nonneg (heig i) (Set.mem_Ici.mp hx)) hsum

private lemma spectralRationalFn_continuousOn {m : Type*} [Fintype m]
    {z eig : m → ℝ} (heig : ∀ i, 0 ≤ eig i) :
    ContinuousOn (spectralRationalFn z eig) (Set.Ioi 0) := by
  intro lam hlam
  refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
  have hden : ContinuousOn (fun t : ℝ ↦ (eig i + t) ^ 2) (Set.Ioi 0) :=
    ((continuous_const.add continuous_id).pow 2).continuousOn
  refine (continuousOn_const.div hden fun t ht ↦ ?_) lam hlam
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  exact pow_ne_zero 2 (by linarith [heig i])

private lemma spectralRationalFn_continuousOn_nonneg {m : Type*} [Fintype m]
    {z eig : m → ℝ} (heig : ∀ i, 0 < eig i) :
    ContinuousOn (spectralRationalFn z eig) (Set.Ici 0) := by
  intro lam hlam
  refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
  have hden : ContinuousOn (fun t : ℝ ↦ (eig i + t) ^ 2) (Set.Ici 0) :=
    ((continuous_const.add continuous_id).pow 2).continuousOn
  refine (continuousOn_const.div hden fun t ht ↦ ?_) lam hlam
  exact pow_ne_zero 2 (add_pos_of_pos_of_nonneg (heig i) (Set.mem_Ici.mp ht)).ne'

private lemma spectralRationalFn_le_sum_div_sq {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i) {lam : ℝ} (hlam : 0 < lam) :
    spectralRationalFn z eig lam ≤ (∑ i : m, z i) / lam ^ 2 := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (hz i) (sq_pos_of_pos hlam)
    (pow_le_pow_left₀ hlam.le (by linarith [heig i]) 2)

private lemma spectralRationalFn_tendsto_atTop {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i) :
    Filter.Tendsto (spectralRationalFn z eig) Filter.atTop (nhds 0) := by
  have hmaj : Filter.Tendsto (fun lam : ℝ ↦ (∑ i : m, z i) / lam ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by decide))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Filter.Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun i _ ↦ div_nonneg (hz i) (sq_nonneg _)) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact spectralRationalFn_le_sum_div_sq hz heig hlam

private lemma spectralRationalFn_root_le_sqrt {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i)
    {P lam : ℝ} (hP : 0 < P) (hlam : 0 < lam) (hle : P ≤ spectralRationalFn z eig lam) :
    lam ≤ Real.sqrt ((∑ i : m, z i) / P) := by
  have h1 := hle.trans (spectralRationalFn_le_sum_div_sq hz heig hlam)
  have h2 : P * lam ^ 2 ≤ ∑ i : m, z i := (le_div_iff₀ (sq_pos_of_pos hlam)).mp h1
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hP).mpr (by linarith))

private lemma exists_unique_spectralRationalFn_root {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) (heig : ∀ i, 0 ≤ eig i)
    {P : ℝ} (hP : 0 < P) (hex : ∃ lam₀ > 0, P < spectralRationalFn z eig lam₀) :
    ∃! lam : ℝ, 0 < lam ∧ spectralRationalFn z eig lam = P := by
  obtain ⟨lam₀, hlam₀_pos, hP_lt⟩ := hex
  let S : ℝ := ∑ i : m, z i
  have hS_pos : 0 < S :=
    (mul_pos hP (sq_pos_of_pos hlam₀_pos)).trans ((lt_div_iff₀ (sq_pos_of_pos hlam₀_pos)).mp
      (hP_lt.trans_le (spectralRationalFn_le_sum_div_sq hz heig hlam₀_pos)))
  let u : ℝ := Real.sqrt (S / P)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hS_pos hP)
  have hgu_le : spectralRationalFn z eig u ≤ P := by
    refine (spectralRationalFn_le_sum_div_sq hz heig hu_pos).trans_eq ?_
    rw [Real.sq_sqrt (div_nonneg hS_pos.le hP.le), div_div_eq_mul_div,
      mul_div_cancel_left₀ P hS_pos.ne']
  have hlam₀_le_u : lam₀ ≤ u := spectralRationalFn_root_le_sqrt hz heig hP hlam₀_pos hP_lt.le
  have hcont : ContinuousOn (spectralRationalFn z eig) (Set.Icc lam₀ u) :=
    (spectralRationalFn_continuousOn heig).mono fun x hx ↦
      Set.mem_Ioi.mpr (hlam₀_pos.trans_le hx.1)
  obtain ⟨lam, hmem, hflam⟩ := intermediate_value_Icc' hlam₀_le_u hcont ⟨hgu_le, hP_lt.le⟩
  have hlam_pos : 0 < lam := hlam₀_pos.trans_le hmem.1
  have hstrict := spectralRationalFn_strictAntiOn hz heig hS_pos
  exact ⟨lam, ⟨hlam_pos, hflam⟩, fun y ⟨hy_pos, hfy⟩ ↦
    hstrict.injOn (Set.mem_Ioi.mpr hy_pos) (Set.mem_Ioi.mpr hlam_pos) (hfy.trans hflam.symm)⟩

private lemma exists_gt_Ioi_of_pos_at_zero {m : Type*} [Fintype m]
    {z eig : m → ℝ} (heig : ∀ i, 0 < eig i) {P : ℝ}
    (h0 : P < spectralRationalFn z eig 0) :
    ∃ lam₀ > 0, P < spectralRationalFn z eig lam₀ := by
  have hcont : ContinuousAt (spectralRationalFn z eig) 0 :=
    tendsto_sum_finset Finset.univ fun i _ ↦
      continuousAt_const.div (((continuous_const.add continuous_id).pow 2).continuousAt)
        (pow_ne_zero 2 (by linarith [heig i]))
  let ε : ℝ := (spectralRationalFn z eig 0 - P) / 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε (by dsimp [ε]; linarith)
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hd : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
  have hf1 := (abs_lt.mp (by simpa [Real.dist_eq] using hδ hd)).1
  dsimp only [ε] at hf1; linarith

private lemma spectralRationalFn_z_eq_zero_of_eig_zero {m : Type*} [Fintype m]
    {z eig : m → ℝ} (hz : ∀ i, 0 ≤ z i) {P : ℝ} (hP : 0 < P)
    (hsat : ∀ lam > 0, spectralRationalFn z eig lam ≤ P) {i : m} (heig0 : eig i = 0) :
    z i = 0 := by
  by_contra hne
  have hzi : 0 < z i := lt_of_le_of_ne (hz i) (Ne.symm hne)
  let lam : ℝ := Real.sqrt (z i / (2 * P))
  have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos hzi (by linarith))
  have hterm : z i / (eig i + lam) ^ 2 ≤ spectralRationalFn z eig lam :=
    Finset.single_le_sum (f := fun j ↦ z j / (eig j + lam) ^ 2)
      (fun j _ ↦ div_nonneg (hz j) (sq_nonneg _)) (Finset.mem_univ i)
  have hsq : (eig i + lam) ^ 2 = z i / (2 * P) := by
    rw [heig0, zero_add, Real.sq_sqrt (div_nonneg hzi.le (by linarith))]
  have hval : z i / (eig i + lam) ^ 2 = 2 * P := by
    rw [hsq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hzi.ne']
  linarith [hsat lam hlam]

end SpectralResolventCore

/-! ### 2. EVD Power Functions, Monotonicity, and Bisection Dual Root Uniqueness -/

section SpectralPowerAndBisection

variable {d : NetworkDimensions}

/-- Base station transmit power function $f_l(\lambda_l) = \sum_{k=1}^{K_l^d}
\mathrm{Tr}(\mathbf{F}_{k_l^d}^H(\lambda_l) \mathbf{F}_{k_l^d}(\lambda_l))$. -/
noncomputable def bsPowerOfDual (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (lam : ℝ) : ℝ :=
  ∑ k : Fin (d.dlUsers l),
    Complex.re ((optDlTpc ch p φ U W l k lam)ᴴ * optDlTpc ch p φ U W l k lam).trace

theorem bsPowerOfDual_def (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (lam : ℝ) :
    bsPowerOfDual ch p φ U W l lam =
      ∑ k : Fin (d.dlUsers l),
        Complex.re ((optDlTpc ch p φ U W l k lam)ᴴ * optDlTpc ch p φ U W l k lam).trace := by rfl

/-- Uplink user transmit power function $f_{k_l^u}(\lambda_{k_l^u}) =
\mathrm{Tr}(\mathbf{F}_{k_l^u}^H(\lambda_{k_l^u}) \mathbf{F}_{k_l^u}(\lambda_{k_l^u}))$. -/
noncomputable def ulPowerOfDual (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) : ℝ :=
  Complex.re ((optUlTpc ch φ U W l k lam)ᴴ * optUlTpc ch φ U W l k lam).trace

theorem ulPowerOfDual_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) :
    ulPowerOfDual ch φ U W l k lam =
      Complex.re ((optUlTpc ch φ U W l k lam)ᴴ * optUlTpc ch φ U W l k lam).trace := by rfl

/-- Primal feasibility of `optPrecoderOfDual` in terms of `bsPowerOfDual` and `ulPowerOfDual`. -/
theorem isFeasiblePrecoder_optPrecoderOfDual_iff
    (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d)
    (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ) :
    IsFeasiblePrecoder p (optPrecoderOfDual ch p φ U W lamDl lamUl) ↔
      (∀ l k, ulPowerOfDual ch φ U W l k (lamUl l k) ≤ p.userPowerBudget) ∧
        (∀ l, bsPowerOfDual ch p φ U W l (lamDl l) ≤ p.bsPowerBudget) := by
  rw [isFeasiblePrecoder_iff]
  refine and_congr (forall_congr' fun l ↦ forall_congr' fun k ↦ ?_) (forall_congr' fun l ↦ ?_)
  · rw [optPrecoderOfDual_ulTpc, ulPowerOfDual_def, Matrix.trace_mul_comm]
  · rw [bsPowerOfDual_def, show (∑ k : Fin (d.dlUsers l),
        Complex.re ((optPrecoderOfDual ch p φ U W lamDl lamUl).dlTpc l k *
          ((optPrecoderOfDual ch p φ U W lamDl lamUl).dlTpc l k)ᴴ).trace) =
      ∑ k : Fin (d.dlUsers l),
        Complex.re ((optDlTpc ch p φ U W l k (lamDl l))ᴴ *
          optDlTpc ch p φ U W l k (lamDl l)).trace from
      Finset.sum_congr rfl fun k _ ↦ by rw [optPrecoderOfDual_dlTpc, Matrix.trace_mul_comm]]

/-- Spectral numerator matrix $\mathbf{Z}_l$ in the unitary EVD of $\mathbf{A}_l$. -/
noncomputable def dlSpectralZ (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
  let Q : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
    (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvectorUnitary
  ∑ k : Fin (d.dlUsers l),
    Qᴴ * (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
      (W.dlWeight l k)ᴴ * U.dlDec l k * effChanDlBs ch φ l k l * Q

theorem dlSpectralZ_def (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    dlSpectralZ ch hp φ U hW l =
      let Q : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
        (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvectorUnitary
      ∑ k : Fin (d.dlUsers l),
        Qᴴ * (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
          (W.dlWeight l k)ᴴ * U.dlDec l k * effChanDlBs ch φ l k l * Q := by rfl

/-- Spectral numerator matrix $\mathbf{Z}_{k_l^u}$ in the unitary EVD of
$\mathbf{A}_{k_l^u}$. -/
noncomputable def ulSpectralZ (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
  let Q : Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
    (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvectorUnitary
  Qᴴ * (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
    (W.ulWeight l k)ᴴ * U.ulDec l k * effChanBsUl ch φ l l k * Q

theorem ulSpectralZ_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ulSpectralZ ch φ U hW l k =
      let Q : Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
        (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvectorUnitary
      Qᴴ * (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
        (W.ulWeight l k)ᴴ * U.ulDec l k * effChanBsUl ch φ l l k * Q := by rfl

/-- Rational spectral representation $\sum_{i=1}^{M_B^t} [\mathbf{Z}_l]_{i, i} /
([\mathbf{\Lambda}_l]_{i, i} + \lambda_l)^2$ of the BS transmit power function. -/
noncomputable def bsPowerSpectral (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) (lam : ℝ) : ℝ :=
  ∑ i : Fin d.bsTxAntennas,
    Complex.re (dlSpectralZ ch hp φ U hW l i i) /
      ((dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvalues i + lam) ^ 2

theorem bsPowerSpectral_def (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) (lam : ℝ) :
    bsPowerSpectral ch hp φ U hW l lam =
      ∑ i : Fin d.bsTxAntennas,
        Complex.re (dlSpectralZ ch hp φ U hW l i i) /
          ((dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvalues i + lam) ^ 2 := by rfl

/-- Rational spectral representation $\sum_{i=1}^{M_U^t} [\mathbf{Z}_{k_l^u}]_{i, i} /
([\mathbf{\Lambda}_{k_l^u}]_{i, i} + \lambda_{k_l^u})^2$ of the UL transmit power function. -/
noncomputable def ulPowerSpectral (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) : ℝ :=
  ∑ i : Fin d.userTxAntennas,
    Complex.re (ulSpectralZ ch φ U hW l k i i) /
      ((ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvalues i + lam) ^ 2

theorem ulPowerSpectral_def (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) (lam : ℝ) :
    ulPowerSpectral ch φ U hW l k lam =
      ∑ i : Fin d.userTxAntennas,
        Complex.re (ulSpectralZ ch φ U hW l k i i) /
          ((ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvalues i + lam) ^ 2 := by rfl

theorem dlSpectralZ_posSemidef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    (dlSpectralZ ch hp φ U hW l).PosSemidef := by
  rw [dlSpectralZ_def]; dsimp only
  refine posSemidef_sum_univ' _ fun k ↦ ?_
  let X := (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k
  let Q : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
    (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvectorUnitary
  have heq : Qᴴ * (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k *
      (W.dlWeight l k)ᴴ * U.dlDec l k * effChanDlBs ch φ l k l * Q = (Qᴴ * X) * (Qᴴ * X)ᴴ := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose (Qᴴ * X)

theorem ulSpectralZ_posSemidef (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    (ulSpectralZ ch φ U hW l k).PosSemidef := by
  rw [ulSpectralZ_def]; dsimp only
  let X := (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k
  let Q : Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
    (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvectorUnitary
  have heq : Qᴴ * (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k *
      (W.ulWeight l k)ᴴ * U.ulDec l k * effChanBsUl ch φ l l k * Q = (Qᴴ * X) * (Qᴴ * X)ᴴ := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [heq]; exact Matrix.posSemidef_self_mul_conjTranspose (Qᴴ * X)

/-- Exact EVD spectral identity for the BS transmit power function whenever
`dlQuadMatrix + lam • 1` is positive definite. -/
theorem bsPowerOfDual_eq_spectral_of_posDef (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) {lam : ℝ}
    (hM : (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1).PosDef) :
    bsPowerOfDual ch p φ U W l lam = bsPowerSpectral ch hp φ U hW l lam := by
  rw [bsPowerOfDual_def, bsPowerSpectral_def]
  let B := fun k : Fin (d.dlUsers l) ↦
    (effChanDlBs ch φ l k l)ᴴ * (U.dlDec l k)ᴴ * W.dlWeight l k
  let C : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ := ∑ k, B k * (B k)ᴴ
  let R := (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1)⁻¹
  let Q : Matrix (Fin d.bsTxAntennas) (Fin d.bsTxAntennas) ℂ :=
    (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvectorUnitary
  have hsum : (∑ k, Complex.re ((optDlTpc ch p φ U W l k lam)ᴴ *
      optDlTpc ch p φ U W l k lam).trace) = Complex.re (Rᴴ * R * C).trace := by
    have hpt : ∀ k, ((optDlTpc ch p φ U W l k lam)ᴴ * optDlTpc ch p φ U W l k lam).trace =
        (Rᴴ * R * (B k * (B k)ᴴ)).trace := fun k ↦ by
      have hopt : optDlTpc ch p φ U W l k lam = R * B k := by
        rw [optDlTpc_def]; simp only [R, B, Matrix.mul_assoc]
      rw [hopt, Matrix.conjTranspose_mul, Matrix.mul_assoc ((B k)ᴴ) Rᴴ (R * B k),
        Matrix.trace_mul_comm ((B k)ᴴ) (Rᴴ * (R * B k))]
      simp only [Matrix.mul_assoc]
    simp only [hpt, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, C]
  have hZ : Qᴴ * C * Q = dlSpectralZ ch hp φ U hW l := by
    rw [dlSpectralZ_def]; dsimp only [Q, C, B]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hsum]
  have hspec := re_trace_resolvent_sq_mul_eq_spectral
    (dlQuadMatrix_posSemidef ch hp φ U hW l).1 C hM
  dsimp only at hspec; rwa [hZ] at hspec

/-- Exact EVD spectral identity for the BS transmit power function for every $\lambda > 0$. -/
theorem bsPowerOfDual_eq_spectral (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    {lam : ℝ} (hlam : 0 < lam) :
    bsPowerOfDual ch p φ U W l lam = bsPowerSpectral ch hp φ U hW l lam :=
  bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
    (dlQuadMatrix_add_smul_posDef ch hp φ U hW l hlam)

/-- Exact EVD spectral identity for the UL transmit power function whenever
`ulQuadMatrix + lam • 1` is positive definite. -/
theorem ulPowerOfDual_eq_spectral_of_posDef (ch : NetworkChannels d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) {lam : ℝ}
    (hM : (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1).PosDef) :
    ulPowerOfDual ch φ U W l k lam = ulPowerSpectral ch φ U hW l k lam := by
  rw [ulPowerOfDual_def, ulPowerSpectral_def]
  let B := (effChanBsUl ch φ l l k)ᴴ * (U.ulDec l k)ᴴ * W.ulWeight l k
  let C : Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ := B * Bᴴ
  let R := (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1)⁻¹
  let Q : Matrix (Fin d.userTxAntennas) (Fin d.userTxAntennas) ℂ :=
    (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvectorUnitary
  have htr : ((optUlTpc ch φ U W l k lam)ᴴ * optUlTpc ch φ U W l k lam).trace =
      (Rᴴ * R * C).trace := by
    have hopt : optUlTpc ch φ U W l k lam = R * B := by
      rw [optUlTpc_def]; simp only [R, B, Matrix.mul_assoc]
    rw [hopt, Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ Rᴴ (R * B),
      Matrix.trace_mul_comm Bᴴ (Rᴴ * (R * B))]
    simp only [C, Matrix.mul_assoc]
  have hZ : Qᴴ * C * Q = ulSpectralZ ch φ U hW l k := by
    rw [ulSpectralZ_def]; dsimp only [Q, C, B]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [htr]
  have hspec := re_trace_resolvent_sq_mul_eq_spectral
    (ulQuadMatrix_posSemidef ch φ U hW l k).1 C hM
  dsimp only at hspec; rwa [hZ] at hspec

/-- Exact EVD spectral identity for the UL transmit power function for every $\lambda > 0$. -/
theorem ulPowerOfDual_eq_spectral (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) {lam : ℝ} (hlam : 0 < lam) :
    ulPowerOfDual ch φ U W l k lam = ulPowerSpectral ch φ U hW l k lam :=
  ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
    (ulQuadMatrix_add_smul_posDef ch φ U hW l k hlam)

/-- Non-increasing monotonicity of `bsPowerOfDual` on $(0, \infty)$. -/
theorem bsPowerOfDual_antitone (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    AntitoneOn (bsPowerOfDual ch p φ U W l) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hx,
    bsPowerOfDual_eq_spectral ch hp φ U hW l hy, bsPowerSpectral_def, bsPowerSpectral_def]
  exact spectralRationalFn_antitoneOn
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg hx hy hxy

/-- Strict decreasing monotonicity of `bsPowerOfDual` on $(0, \infty)$ when
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_l) > 0$. -/
theorem bsPowerOfDual_strictAnti (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    (hZ : 0 < Complex.re (dlSpectralZ ch hp φ U hW l).trace) :
    StrictAntiOn (bsPowerOfDual ch p φ U W l) (Set.Ioi 0) := by
  rw [Matrix.trace, Complex.re_sum] at hZ
  intro x hx y hy hxy
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hx,
    bsPowerOfDual_eq_spectral ch hp φ U hW l hy, bsPowerSpectral_def, bsPowerSpectral_def]
  exact spectralRationalFn_strictAntiOn
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg hZ hx hy hxy

/-- Strict decreasing monotonicity of `bsPowerOfDual` on $[0, \infty)$ when $\mathbf{A}_l \succ 0$
and $\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_l) > 0$. -/
theorem bsPowerOfDual_strictAnti_nonneg (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    (hDlPd : (dlQuadMatrix ch p φ U W l).PosDef)
    (hZ : 0 < Complex.re (dlSpectralZ ch hp φ U hW l).trace) :
    StrictAntiOn (bsPowerOfDual ch p φ U W l) (Set.Ici 0) := by
  rw [Matrix.trace, Complex.re_sum] at hZ
  have hA_psd := dlQuadMatrix_posSemidef ch hp φ U hW l
  have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
    rw [Subsingleton.elim hA_psd.1 hDlPd.1]; exact hDlPd.eigenvalues_pos i
  intro x hx y hy hxy
  rw [bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
      (posDef_add_smul_one_posDef hDlPd (Set.mem_Ici.mp hx)),
    bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
      (posDef_add_smul_one_posDef hDlPd (Set.mem_Ici.mp hy)),
    bsPowerSpectral_def, bsPowerSpectral_def]
  exact spectralRationalFn_strictAntiOn_nonneg
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    heig_pos hZ hx hy hxy

/-- Continuity of `bsPowerOfDual` on $(0, \infty)$ and asymptotic decay to $0$ as
$\lambda \to \infty$. -/
theorem bsPowerOfDual_continuousOn_and_tendsto (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells) :
    ContinuousOn (bsPowerOfDual ch p φ U W l) (Set.Ioi 0) ∧
      Filter.Tendsto (bsPowerOfDual ch p φ U W l) Filter.atTop (nhds 0) := by
  let z := fun i : Fin d.bsTxAntennas ↦ Complex.re (dlSpectralZ ch hp φ U hW l i i)
  let eig := (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvalues
  have heq : Set.EqOn (spectralRationalFn z eig) (bsPowerOfDual ch p φ U W l) (Set.Ioi 0) :=
    fun lam hlam ↦ (bsPowerOfDual_eq_spectral ch hp φ U hW l hlam).symm
  refine ⟨(spectralRationalFn_continuousOn
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg).congr heq.symm, ?_⟩
  refine (spectralRationalFn_tendsto_atTop
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact heq hlam

/-- Non-increasing monotonicity of `ulPowerOfDual` on $(0, \infty)$. -/
theorem ulPowerOfDual_antitone (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    AntitoneOn (ulPowerOfDual ch φ U W l k) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hx,
    ulPowerOfDual_eq_spectral ch φ U hW l k hy, ulPowerSpectral_def, ulPowerSpectral_def]
  exact spectralRationalFn_antitoneOn
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg hx hy hxy

/-- Strict decreasing monotonicity of `ulPowerOfDual` on $(0, \infty)$ when
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_{k_l^u}) > 0$. -/
theorem ulPowerOfDual_strictAnti (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hZ : 0 < Complex.re (ulSpectralZ ch φ U hW l k).trace) :
    StrictAntiOn (ulPowerOfDual ch φ U W l k) (Set.Ioi 0) := by
  rw [Matrix.trace, Complex.re_sum] at hZ
  intro x hx y hy hxy
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hx,
    ulPowerOfDual_eq_spectral ch φ U hW l k hy, ulPowerSpectral_def, ulPowerSpectral_def]
  exact spectralRationalFn_strictAntiOn
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg hZ hx hy hxy

/-- Strict decreasing monotonicity of `ulPowerOfDual` on $[0, \infty)$ when
$\mathbf{A}_{k_l^u} \succ 0$ and $\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_{k_l^u}) > 0$. -/
theorem ulPowerOfDual_strictAnti_nonneg (ch : NetworkChannels d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hUlPd : (ulQuadMatrix ch φ U W l k).PosDef)
    (hZ : 0 < Complex.re (ulSpectralZ ch φ U hW l k).trace) :
    StrictAntiOn (ulPowerOfDual ch φ U W l k) (Set.Ici 0) := by
  rw [Matrix.trace, Complex.re_sum] at hZ
  have hA_psd := ulQuadMatrix_posSemidef ch φ U hW l k
  have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
    rw [Subsingleton.elim hA_psd.1 hUlPd.1]; exact hUlPd.eigenvalues_pos i
  intro x hx y hy hxy
  rw [ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
      (posDef_add_smul_one_posDef hUlPd (Set.mem_Ici.mp hx)),
    ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
      (posDef_add_smul_one_posDef hUlPd (Set.mem_Ici.mp hy)),
    ulPowerSpectral_def, ulPowerSpectral_def]
  exact spectralRationalFn_strictAntiOn_nonneg
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    heig_pos hZ hx hy hxy

/-- Continuity of `ulPowerOfDual` on $(0, \infty)$ and asymptotic decay to $0$ as
$\lambda \to \infty$. -/
theorem ulPowerOfDual_continuousOn_and_tendsto (ch : NetworkChannels d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) :
    ContinuousOn (ulPowerOfDual ch φ U W l k) (Set.Ioi 0) ∧
      Filter.Tendsto (ulPowerOfDual ch φ U W l k) Filter.atTop (nhds 0) := by
  let z := fun i : Fin d.userTxAntennas ↦ Complex.re (ulSpectralZ ch φ U hW l k i i)
  let eig := (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvalues
  have heq : Set.EqOn (spectralRationalFn z eig) (ulPowerOfDual ch φ U W l k) (Set.Ioi 0) :=
    fun lam hlam ↦ (ulPowerOfDual_eq_spectral ch φ U hW l k hlam).symm
  refine ⟨(spectralRationalFn_continuousOn
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg).congr heq.symm, ?_⟩
  refine (spectralRationalFn_tendsto_atTop
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact heq hlam

/-- Explicit closed-form upper bound $\lambda_l \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_l) /
P_B}$ on any positive BS dual multiplier meeting or exceeding the BS power budget. -/
theorem dual_root_bs_le_sqrt (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    {lam : ℝ} (hlam : 0 < lam) (hle : p.bsPowerBudget ≤ bsPowerOfDual ch p φ U W l lam) :
    lam ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget) := by
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hlam, bsPowerSpectral_def] at hle
  rw [Matrix.trace, Complex.re_sum]
  exact spectralRationalFn_root_le_sqrt
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg hp.bsPowerBudget_pos hlam hle

/-- Explicit closed-form upper bound $\lambda_{k_l^u} \le
\sqrt{\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}_{k_l^u}) / P_U}$ on any positive UL dual multiplier
meeting or exceeding the user power budget. -/
theorem dual_root_ul_le_sqrt (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    {lam : ℝ} (hlam : 0 < lam) (hle : p.userPowerBudget ≤ ulPowerOfDual ch φ U W l k lam) :
    lam ≤ Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget) := by
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hlam, ulPowerSpectral_def] at hle
  rw [Matrix.trace, Complex.re_sum]
  exact spectralRationalFn_root_le_sqrt
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg hp.userPowerBudget_pos hlam hle

/-- Existence and uniqueness of a positive BS dual multiplier solving $f_l(\lambda_l) = P_B$
whenever $f_l$ exceeds $P_B$ on $(0, \infty)$. -/
theorem exists_unique_dual_root_bs (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    (hex : ∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀) :
    ∃! lam : ℝ, 0 < lam ∧ bsPowerOfDual ch p φ U W l lam = p.bsPowerBudget := by
  obtain ⟨lam₀, hlam₀, hgt⟩ := hex
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hlam₀, bsPowerSpectral_def] at hgt
  obtain ⟨lam, ⟨hpos, heq⟩, huniq⟩ := exists_unique_spectralRationalFn_root
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg
    hp.bsPowerBudget_pos ⟨lam₀, hlam₀, hgt⟩
  refine ⟨lam, ⟨hpos, ?_⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ huniq y ⟨hy_pos, ?_⟩⟩
  · rwa [bsPowerOfDual_eq_spectral ch hp φ U hW l hpos, bsPowerSpectral_def]
  · rwa [bsPowerOfDual_eq_spectral ch hp φ U hW l hy_pos, bsPowerSpectral_def] at hy_eq

/-- Existence and uniqueness of a positive UL dual multiplier solving
$f_{k_l^u}(\lambda_{k_l^u}) = P_U$ whenever $f_{k_l^u}$ exceeds $P_U$ on $(0, \infty)$. -/
theorem exists_unique_dual_root_ul (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hex : ∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀) :
    ∃! lam : ℝ, 0 < lam ∧ ulPowerOfDual ch φ U W l k lam = p.userPowerBudget := by
  obtain ⟨lam₀, hlam₀, hgt⟩ := hex
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hlam₀, ulPowerSpectral_def] at hgt
  obtain ⟨lam, ⟨hpos, heq⟩, huniq⟩ := exists_unique_spectralRationalFn_root
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg
    hp.userPowerBudget_pos ⟨lam₀, hlam₀, hgt⟩
  refine ⟨lam, ⟨hpos, ?_⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ huniq y ⟨hy_pos, ?_⟩⟩
  · rwa [ulPowerOfDual_eq_spectral ch φ U hW l k hpos, ulPowerSpectral_def]
  · rwa [ulPowerOfDual_eq_spectral ch φ U hW l k hy_pos, ulPowerSpectral_def] at hy_eq

/-- General KKT / spectral power dichotomy without assuming `dlQuadMatrix.PosDef` or
`ulQuadMatrix.PosDef`: for each BS $l$ (respectively UL user $(l, k)$), either $f_l$
(respectively $f_{k_l^u}$) exceeds the power budget at some $\lambda_0 > 0$ — yielding a unique
positive dual multiplier $\lambda > 0$ solving $f(\lambda) = P$ with
$\lambda \le \sqrt{\mathrm{Re}\,\mathrm{Tr}(\mathbf{Z}) / P}$ and unconditionally
positive-definite regularized matrix $\mathbf{A} + \lambda \mathbf{I}$ — or $f(\lambda) \le P$
for all $\lambda > 0$ (saturated / rank-deficient zero-dual limit). -/
theorem exists_kkt_positive_dual_or_psd_saturated (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    (∀ l : Fin d.numCells,
      ((∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀) ∧
        (∃! lam : ℝ, 0 < lam ∧ bsPowerOfDual ch p φ U W l lam = p.bsPowerBudget ∧
          lam ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget) ∧
          (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1).PosDef)) ∨
      (∀ lam > 0, bsPowerOfDual ch p φ U W l lam ≤ p.bsPowerBudget)) ∧
    (∀ l (k : Fin (d.ulUsers l)),
      ((∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀) ∧
        (∃! lam : ℝ, 0 < lam ∧ ulPowerOfDual ch φ U W l k lam = p.userPowerBudget ∧
          lam ≤ Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget) ∧
          (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1).PosDef)) ∨
      (∀ lam > 0, ulPowerOfDual ch φ U W l k lam ≤ p.userPowerBudget)) := by
  refine ⟨fun l ↦ ?_, fun l k ↦ ?_⟩
  · by_cases hex : ∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀
    · left
      refine ⟨hex, ?_⟩
      obtain ⟨lam, ⟨hpos, heq⟩, huniq⟩ := exists_unique_dual_root_bs ch hp φ U hW l hex
      refine ⟨lam, ⟨hpos, heq, dual_root_bs_le_sqrt ch hp φ U hW l hpos heq.ge,
        dlQuadMatrix_add_smul_posDef ch hp φ U hW l hpos⟩, ?_⟩
      rintro y ⟨hy_pos, hy_eq, _, _⟩
      exact huniq y ⟨hy_pos, hy_eq⟩
    · right
      push Not at hex
      exact hex
  · by_cases hex : ∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀
    · left
      refine ⟨hex, ?_⟩
      obtain ⟨lam, ⟨hpos, heq⟩, huniq⟩ := exists_unique_dual_root_ul ch hp φ U hW l k hex
      refine ⟨lam, ⟨hpos, heq, dual_root_ul_le_sqrt ch hp φ U hW l k hpos heq.ge,
        ulQuadMatrix_add_smul_posDef ch φ U hW l k hpos⟩, ?_⟩
      rintro y ⟨hy_pos, hy_eq, _, _⟩
      exact huniq y ⟨hy_pos, hy_eq⟩
    · right
      push Not at hex
      exact hex

/-- In the saturated BS regime `∀ lam > 0, bsPowerOfDual ... lam ≤ p.bsPowerBudget`, every
null mode of the PSD matrix $\mathbf{A}_l$ also has vanishing spectral numerator
$\mathrm{Re}\,[\mathbf{Z}_l]_{i,i} = 0$ (consistent with the zero-dual limit). -/
theorem re_dlSpectralZ_eq_zero_of_saturated (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells)
    (hsat : ∀ lam > 0, bsPowerOfDual ch p φ U W l lam ≤ p.bsPowerBudget)
    {i : Fin d.bsTxAntennas}
    (heig0 : (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvalues i = 0) :
    Complex.re (dlSpectralZ ch hp φ U hW l i i) = 0 := by
  refine spectralRationalFn_z_eq_zero_of_eig_zero
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l))
    hp.bsPowerBudget_pos (fun lam hlam ↦ ?_) heig0
  change bsPowerSpectral ch hp φ U hW l lam ≤ p.bsPowerBudget
  rw [← bsPowerOfDual_eq_spectral ch hp φ U hW l hlam]
  exact hsat lam hlam

/-- In the saturated UL regime `∀ lam > 0, ulPowerOfDual ... lam ≤ p.userPowerBudget`, every
null mode of $\mathbf{A}_{k_l^u}$ also has vanishing spectral numerator
$\mathrm{Re}\,[\mathbf{Z}_{k_l^u}]_{i,i} = 0$. -/
theorem re_ulSpectralZ_eq_zero_of_saturated (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hsat : ∀ lam > 0, ulPowerOfDual ch φ U W l k lam ≤ p.userPowerBudget)
    {i : Fin d.userTxAntennas}
    (heig0 : (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvalues i = 0) :
    Complex.re (ulSpectralZ ch φ U hW l k i i) = 0 := by
  refine spectralRationalFn_z_eq_zero_of_eig_zero
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k))
    hp.userPowerBudget_pos (fun lam hlam ↦ ?_) heig0
  change ulPowerSpectral ch φ U hW l k lam ≤ p.userPowerBudget
  rw [← ulPowerOfDual_eq_spectral ch φ U hW l k hlam]
  exact hsat lam hlam

/-- KKT-optimal dual multipliers and `optPrecoderOfDual` without global `PosDef` assumptions:
each BS (resp. UL user) only needs EITHER a positive-definite quadratic matrix OR strict activity
(`∃ lam₀ > 0, P < f(lam₀)`). -/
theorem exists_kkt_optimal_precoder_of_active_or_posDef (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDl : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef ∨
      ∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀)
    (hUl : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef ∨
      ∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀) :
    ∃ (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ),
      (∀ l, 0 ≤ lamDl l ∧
        lamDl l ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)) ∧
      (∀ l k, 0 ≤ lamUl l k ∧
        lamUl l k ≤
          Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)) ∧
      IsOptimalTpc ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤
          wmmseObjective ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W := by
  have h_dl_choice : ∀ l : Fin d.numCells, ∃ lam : ℝ,
      0 ≤ lam ∧
      lam ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget) ∧
      (dlQuadMatrix ch p φ U W l + (lam : ℂ) • 1).PosDef ∧
      bsPowerOfDual ch p φ U W l lam ≤ p.bsPowerBudget ∧
      lam * (bsPowerOfDual ch p φ U W l lam - p.bsPowerBudget) = 0 := by
    intro l
    by_cases hex : ∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀
    · obtain ⟨lam, ⟨hpos, heq⟩, _⟩ := exists_unique_dual_root_bs ch hp φ U hW l hex
      exact ⟨lam, hpos.le, dual_root_bs_le_sqrt ch hp φ U hW l hpos heq.ge,
        dlQuadMatrix_add_smul_posDef ch hp φ U hW l hpos, heq.le,
        by rw [heq, sub_self, mul_zero]⟩
    · have hDlPd := (hDl l).resolve_right hex
      have h0_le : bsPowerOfDual ch p φ U W l 0 ≤ p.bsPowerBudget := by
        by_contra hgt
        push Not at hgt
        have hA_psd := dlQuadMatrix_posSemidef ch hp φ U hW l
        have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
          rw [Subsingleton.elim hA_psd.1 hDlPd.1]; exact hDlPd.eigenvalues_pos i
        rw [bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
            (posDef_add_smul_one_posDef hDlPd le_rfl), bsPowerSpectral_def] at hgt
        obtain ⟨lam₀, hlam₀_pos, hgt₀⟩ := exists_gt_Ioi_of_pos_at_zero heig_pos hgt
        change p.bsPowerBudget < bsPowerSpectral ch hp φ U hW l lam₀ at hgt₀
        rw [← bsPowerOfDual_eq_spectral ch hp φ U hW l hlam₀_pos] at hgt₀
        exact hex ⟨lam₀, hlam₀_pos, hgt₀⟩
      exact ⟨0, le_rfl, Real.sqrt_nonneg _, posDef_add_smul_one_posDef hDlPd le_rfl,
        h0_le, by simp⟩
  have h_ul_choice : ∀ l (k : Fin (d.ulUsers l)), ∃ lam : ℝ,
      0 ≤ lam ∧
      lam ≤ Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget) ∧
      (ulQuadMatrix ch φ U W l k + (lam : ℂ) • 1).PosDef ∧
      ulPowerOfDual ch φ U W l k lam ≤ p.userPowerBudget ∧
      lam * (ulPowerOfDual ch φ U W l k lam - p.userPowerBudget) = 0 := by
    intro l k
    by_cases hex : ∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀
    · obtain ⟨lam, ⟨hpos, heq⟩, _⟩ := exists_unique_dual_root_ul ch hp φ U hW l k hex
      exact ⟨lam, hpos.le, dual_root_ul_le_sqrt ch hp φ U hW l k hpos heq.ge,
        ulQuadMatrix_add_smul_posDef ch φ U hW l k hpos, heq.le,
        by rw [heq, sub_self, mul_zero]⟩
    · have hUlPd := (hUl l k).resolve_right hex
      have h0_le : ulPowerOfDual ch φ U W l k 0 ≤ p.userPowerBudget := by
        by_contra hgt
        push Not at hgt
        have hA_psd := ulQuadMatrix_posSemidef ch φ U hW l k
        have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
          rw [Subsingleton.elim hA_psd.1 hUlPd.1]; exact hUlPd.eigenvalues_pos i
        rw [ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
            (posDef_add_smul_one_posDef hUlPd le_rfl), ulPowerSpectral_def] at hgt
        obtain ⟨lam₀, hlam₀_pos, hgt₀⟩ := exists_gt_Ioi_of_pos_at_zero heig_pos hgt
        change p.userPowerBudget < ulPowerSpectral ch φ U hW l k lam₀ at hgt₀
        rw [← ulPowerOfDual_eq_spectral ch φ U hW l k hlam₀_pos] at hgt₀
        exact hex ⟨lam₀, hlam₀_pos, hgt₀⟩
      exact ⟨0, le_rfl, Real.sqrt_nonneg _, posDef_add_smul_one_posDef hUlPd le_rfl,
        h0_le, by simp⟩
  choose lamDl hDl_nn hDl_ub hDl_pd hDl_feas hDl_cs using h_dl_choice
  choose lamUl hUl_nn hUl_ub hUl_pd hUl_feas hUl_cs using h_ul_choice
  have hkkt := isOptimalTpc_of_kkt ch p φ U hW hDl_nn hUl_nn hDl_pd hUl_pd
    ((isFeasiblePrecoder_optPrecoderOfDual_iff ch p φ U W lamDl lamUl).mpr ⟨hUl_feas, hDl_feas⟩)
    (fun l ↦ by
      have hs : (∑ k : Fin (d.dlUsers l),
          Complex.re (optDlTpc ch p φ U W l k (lamDl l) *
            (optDlTpc ch p φ U W l k (lamDl l))ᴴ).trace) =
          bsPowerOfDual ch p φ U W l (lamDl l) := by
        rw [bsPowerOfDual_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.trace_mul_comm]
      rw [hs]; exact hDl_cs l)
    (fun l k ↦ by rw [← ulPowerOfDual_def]; exact hUl_cs l k)
  exact ⟨lamDl, lamUl, fun l ↦ ⟨hDl_nn l, hDl_ub l⟩, fun l k ↦ ⟨hUl_nn l k, hUl_ub l k⟩,
    hkkt.1, hkkt.2⟩

/-- Existence of KKT-optimal dual multipliers (bounded by the closed-form bisection upper bounds)
and a globally optimal closed-form precoder `optPrecoderOfDual` when the quadratic TPC matrices are
positive definite. -/
theorem exists_kkt_optimal_precoder (ch : NetworkChannels d) {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef) :
    ∃ (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ),
      (∀ l, 0 ≤ lamDl l ∧
        lamDl l ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)) ∧
      (∀ l k, 0 ≤ lamUl l k ∧
        lamUl l k ≤
          Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)) ∧
      IsOptimalTpc ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤
          wmmseObjective ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W :=
  exists_kkt_optimal_precoder_of_active_or_posDef ch hp φ U hW
    (fun l ↦ Or.inl (hDlPd l)) (fun l k ↦ Or.inl (hUlPd l k))

/-- KKT-optimal strictly positive dual multipliers and `optPrecoderOfDual` in the strictly active
power regime, with no `PosDef` hypotheses on `dlQuadMatrix` or `ulQuadMatrix`. -/
theorem exists_kkt_optimal_precoder_of_strictly_active (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (hDlAct : ∀ l, ∃ lam₀ > 0, p.bsPowerBudget < bsPowerOfDual ch p φ U W l lam₀)
    (hUlAct : ∀ l k, ∃ lam₀ > 0, p.userPowerBudget < ulPowerOfDual ch φ U W l k lam₀) :
    ∃ (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ),
      (∀ l, 0 < lamDl l ∧
        lamDl l ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget) ∧
        bsPowerOfDual ch p φ U W l (lamDl l) = p.bsPowerBudget) ∧
      (∀ l k, 0 < lamUl l k ∧
        lamUl l k ≤
          Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget) ∧
        ulPowerOfDual ch φ U W l k (lamUl l k) = p.userPowerBudget) ∧
      IsOptimalTpc ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W ≤
          wmmseObjective ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W := by
  have h_dl : ∀ l : Fin d.numCells, ∃ lam : ℝ, 0 < lam ∧
      lam ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget) ∧
      bsPowerOfDual ch p φ U W l lam = p.bsPowerBudget := fun l ↦ by
    obtain ⟨lam, ⟨hpos, heq⟩, _⟩ := exists_unique_dual_root_bs ch hp φ U hW l (hDlAct l)
    exact ⟨lam, hpos, dual_root_bs_le_sqrt ch hp φ U hW l hpos heq.ge, heq⟩
  have h_ul : ∀ l (k : Fin (d.ulUsers l)), ∃ lam : ℝ, 0 < lam ∧
      lam ≤ Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget) ∧
      ulPowerOfDual ch φ U W l k lam = p.userPowerBudget := fun l k ↦ by
    obtain ⟨lam, ⟨hpos, heq⟩, _⟩ := exists_unique_dual_root_ul ch hp φ U hW l k (hUlAct l k)
    exact ⟨lam, hpos, dual_root_ul_le_sqrt ch hp φ U hW l k hpos heq.ge, heq⟩
  choose lamDl hDl_pos hDl_ub hDl_eq using h_dl
  choose lamUl hUl_pos hUl_ub hUl_eq using h_ul
  have hkkt := isOptimalTpc_of_kkt ch p φ U hW
    (fun l ↦ (hDl_pos l).le) (fun l k ↦ (hUl_pos l k).le)
    (fun l ↦ dlQuadMatrix_add_smul_posDef ch hp φ U hW l (hDl_pos l))
    (fun l k ↦ ulQuadMatrix_add_smul_posDef ch φ U hW l k (hUl_pos l k))
    ((isFeasiblePrecoder_optPrecoderOfDual_iff ch p φ U W lamDl lamUl).mpr
      ⟨fun l k ↦ (hUl_eq l k).le, fun l ↦ (hDl_eq l).le⟩)
    (fun l ↦ by
      have hs : (∑ k : Fin (d.dlUsers l),
          Complex.re (optDlTpc ch p φ U W l k (lamDl l) *
            (optDlTpc ch p φ U W l k (lamDl l))ᴴ).trace) =
          bsPowerOfDual ch p φ U W l (lamDl l) := by
        rw [bsPowerOfDual_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.trace_mul_comm]
      rw [hs, hDl_eq l, sub_self, mul_zero])
    (fun l k ↦ by rw [← ulPowerOfDual_def, hUl_eq l k, sub_self, mul_zero])
  exact ⟨lamDl, lamUl, fun l ↦ ⟨hDl_pos l, hDl_ub l, hDl_eq l⟩,
    fun l k ↦ ⟨hUl_pos l k, hUl_ub l k, hUl_eq l k⟩, hkkt.1, hkkt.2⟩

private lemma bsPowerOfDual_nonneg_of_pos (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ bsPowerOfDual ch p φ U W l lam := by
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hlam, bsPowerSpectral_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg
    (re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l) i) (sq_nonneg _)

private lemma ulPowerOfDual_nonneg_of_pos (ch : NetworkChannels d)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) (l : Fin d.numCells)
    (k : Fin (d.ulUsers l)) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ ulPowerOfDual ch φ U W l k lam := by
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hlam, ulPowerSpectral_def]
  exact Finset.sum_nonneg fun i _ ↦ div_nonneg
    (re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k) i) (sq_nonneg _)

/-- Unconditional $\varepsilon$-optimality of the regularized closed-form precoder
`optPrecoderOfDual` without any `PosDef` or strict-activity assumptions: using exact positive
roots on active constraints and a small positive multiplier $\delta > 0$ on saturated constraints
yields a feasible `optPrecoderOfDual` within $\varepsilon$ of the global WMMSE supremum. -/
theorem exists_eps_optimal_optPrecoderOfDual_of_psd (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ),
      (∀ l, 0 < lamDl l) ∧ (∀ l k, 0 < lamUl l k) ∧
      IsFeasiblePrecoder p (optPrecoderOfDual ch p φ U W lamDl lamUl) ∧
      ∀ F, IsFeasiblePrecoder p F →
        wmmseObjective ch p F φ U W - ε ≤
          wmmseObjective ch p (optPrecoderOfDual ch p φ U W lamDl lamUl) φ U W := by
  let B_tot : ℝ := (∑ _ : Fin d.numCells, p.bsPowerBudget) +
    ∑ l : Fin d.numCells, ∑ _ : Fin (d.ulUsers l), p.userPowerBudget
  have hB_nn : 0 ≤ B_tot := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ hp.bsPowerBudget_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hp.userPowerBudget_pos.le)
  let δ : ℝ := ε / (B_tot + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδB : δ * B_tot ≤ ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hdichDl, hdichUl⟩ := exists_kkt_positive_dual_or_psd_saturated ch hp φ U hW
  have h_dl : ∀ l : Fin d.numCells, ∃ lam : ℝ, 0 < lam ∧
      bsPowerOfDual ch p φ U W l lam ≤ p.bsPowerBudget ∧
      -(δ * p.bsPowerBudget) ≤ lam * (bsPowerOfDual ch p φ U W l lam - p.bsPowerBudget) := by
    intro l
    rcases hdichDl l with ⟨_, ⟨lam, ⟨hpos, heq, _, _⟩, _⟩⟩ | hsat
    · refine ⟨lam, hpos, heq.le, ?_⟩
      rw [heq, sub_self, mul_zero, neg_nonpos]
      exact mul_nonneg hδ_pos.le hp.bsPowerBudget_pos.le
    · refine ⟨δ, hδ_pos, hsat δ hδ_pos, ?_⟩
      have hnn := bsPowerOfDual_nonneg_of_pos ch hp φ U hW l hδ_pos
      nlinarith
  have h_ul : ∀ l (k : Fin (d.ulUsers l)), ∃ lam : ℝ, 0 < lam ∧
      ulPowerOfDual ch φ U W l k lam ≤ p.userPowerBudget ∧
      -(δ * p.userPowerBudget) ≤ lam * (ulPowerOfDual ch φ U W l k lam - p.userPowerBudget) := by
    intro l k
    rcases hdichUl l k with ⟨_, ⟨lam, ⟨hpos, heq, _, _⟩, _⟩⟩ | hsat
    · refine ⟨lam, hpos, heq.le, ?_⟩
      rw [heq, sub_self, mul_zero, neg_nonpos]
      exact mul_nonneg hδ_pos.le hp.userPowerBudget_pos.le
    · refine ⟨δ, hδ_pos, hsat δ hδ_pos, ?_⟩
      have hnn := ulPowerOfDual_nonneg_of_pos ch φ U hW l k hδ_pos
      nlinarith
  choose lamDl hDl_pos hDl_feas hDl_lb using h_dl
  choose lamUl hUl_pos hUl_feas hUl_lb using h_ul
  let Fstar := optPrecoderOfDual ch p φ U W lamDl lamUl
  have hfeas : IsFeasiblePrecoder p Fstar :=
    (isFeasiblePrecoder_optPrecoderOfDual_iff ch p φ U W lamDl lamUl).mpr ⟨hUl_feas, hDl_feas⟩
  refine ⟨lamDl, lamUl, hDl_pos, hUl_pos, hfeas, fun F hF ↦ ?_⟩
  obtain ⟨hF_ul, hF_dl⟩ := (isFeasiblePrecoder_iff p F).mp hF
  have hL_opt := tpcLagrangian_opt_le ch p F φ U hW
    (fun l ↦ dlQuadMatrix_add_smul_posDef ch hp φ U hW l (hDl_pos l))
    (fun l k ↦ ulQuadMatrix_add_smul_posDef ch φ U hW l k (hUl_pos l k))
  have hL_le : tpcLagrangian ch p F φ U W lamDl lamUl ≤ tpcSubproblemObj ch p F φ U W := by
    rw [tpcLagrangian_def]
    have h1 : (∑ l, ∑ k, lamUl l k *
        (Complex.re ((F.ulTpc l k)ᴴ * F.ulTpc l k).trace - p.userPowerBudget)) ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦ Finset.sum_nonpos fun k _ ↦ by
        rw [Matrix.trace_mul_comm (F.ulTpc l k)ᴴ (F.ulTpc l k)]
        exact mul_nonpos_of_nonneg_of_nonpos (hUl_pos l k).le (sub_nonpos.mpr (hF_ul l k))
    have h2 : (∑ l, lamDl l *
        ((∑ k, Complex.re (F.dlTpc l k * (F.dlTpc l k)ᴴ).trace) - p.bsPowerBudget)) ≤ 0 :=
      Finset.sum_nonpos fun l _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hDl_pos l).le (sub_nonpos.mpr (hF_dl l))
    linarith
  have hL_star : tpcSubproblemObj ch p Fstar φ U W - δ * B_tot ≤
      tpcLagrangian ch p Fstar φ U W lamDl lamUl := by
    rw [tpcLagrangian_def]
    have h1 : -(δ * ∑ l : Fin d.numCells, ∑ _ : Fin (d.ulUsers l), p.userPowerBudget) ≤
        ∑ l, ∑ k, lamUl l k *
          (Complex.re ((Fstar.ulTpc l k)ᴴ * Fstar.ulTpc l k).trace - p.userPowerBudget) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [Fstar, optPrecoderOfDual_ulTpc, ← ulPowerOfDual_def] using hUl_lb l k
    have h2 : -(δ * ∑ _ : Fin d.numCells, p.bsPowerBudget) ≤
        ∑ l, lamDl l *
          ((∑ k, Complex.re (Fstar.dlTpc l k * (Fstar.dlTpc l k)ᴴ).trace) - p.bsPowerBudget) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hs : (∑ k : Fin (d.dlUsers l),
          Complex.re (Fstar.dlTpc l k * (Fstar.dlTpc l k)ᴴ).trace) =
          bsPowerOfDual ch p φ U W l (lamDl l) := by
        rw [bsPowerOfDual_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [optPrecoderOfDual_dlTpc, Matrix.trace_mul_comm]
      rw [hs]; exact hDl_lb l
    dsimp only [B_tot]; linarith
  have hobj_sub : tpcSubproblemObj ch p Fstar φ U W - ε ≤ tpcSubproblemObj ch p F φ U W := by
    dsimp only [Fstar] at hL_star ⊢; linarith
  rw [wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj ch p F φ U hW,
    wmmseObjective_eq_tpcConstTerm_sub_tpcSubproblemObj ch p Fstar φ U hW]
  dsimp only [Fstar] at hobj_sub; linarith

end SpectralPowerAndBisection

/-! ### 3. Bisection Search Algorithm and Iteration Complexity -/

section BisectionAlgorithmAndComplexity

/-- Single midpoint bisection update on an interval `[a, b]` for solving `f λ = P` where `f`
is non-increasing. -/
noncomputable def dualBisectStep (f : ℝ → ℝ) (P : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if P ≤ f mid then (mid, ab.2) else (ab.1, mid)

theorem dualBisectStep_def (f : ℝ → ℝ) (P : ℝ) (ab : ℝ × ℝ) :
    dualBisectStep f P ab =
      let mid := (ab.1 + ab.2) / 2
      if P ≤ f mid then (mid, ab.2) else (ab.1, mid) := by rfl

/-- Sequence of bisection intervals `[aₙ, bₙ]` generated from initial bracket `[a₀, b₀]`. -/
noncomputable def dualBisectIterates (f : ℝ → ℝ) (P a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | n + 1 => dualBisectStep f P (dualBisectIterates f P a₀ b₀ n)

@[simp, grind =]
theorem dualBisectIterates_zero (f : ℝ → ℝ) (P a₀ b₀ : ℝ) :
    dualBisectIterates f P a₀ b₀ 0 = (a₀, b₀) := by rfl

@[simp, grind =]
theorem dualBisectIterates_succ (f : ℝ → ℝ) (P a₀ b₀ : ℝ) (n : ℕ) :
    dualBisectIterates f P a₀ b₀ (n + 1) =
      dualBisectStep f P (dualBisectIterates f P a₀ b₀ n) := by rfl

/-- Bracketing invariant: `dualBisectIterates` preserves nesting within `[a₀, b₀]` and
`f aₙ ≥ P ≥ f bₙ`. -/
theorem dualBisectIterates_bracket {f : ℝ → ℝ} {P a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (hfa : P ≤ f a₀) (hfb : f b₀ ≤ P) (n : ℕ) :
    let ab := dualBisectIterates f P a₀ b₀ n
    ab.1 ≤ ab.2 ∧ a₀ ≤ ab.1 ∧ ab.2 ≤ b₀ ∧ P ≤ f ab.1 ∧ f ab.2 ≤ P := by
  induction n with
  | zero => exact ⟨hab, le_rfl, le_rfl, hfa, hfb⟩
  | succ k ih =>
      rcases ih with ⟨hk_le, hk_a, hk_b, hfk_a, hfk_b⟩
      rw [dualBisectIterates_succ, dualBisectStep_def]
      dsimp only
      split_ifs with hmid
      · exact ⟨by linarith, by linarith, hk_b, hmid, hfk_b⟩
      · exact ⟨by linarith, hk_a, by linarith, hfk_a, le_of_lt (not_le.mp hmid)⟩

/-- Exact exponential halving of the bisection bracket width: `bₙ - aₙ = (b₀ - a₀) / 2 ^ n`. -/
theorem dualBisectIterates_width (f : ℝ → ℝ) (P a₀ b₀ : ℝ) (n : ℕ) :
    (dualBisectIterates f P a₀ b₀ n).2 - (dualBisectIterates f P a₀ b₀ n).1 =
      (b₀ - a₀) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [dualBisectIterates_succ, dualBisectStep_def]
      dsimp only
      split_ifs <;>
        · rw [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 by ring, ← div_div, ← ih]
          ring

/-- Whenever `f` is strictly antitone on `[a₀, b₀]`, any root `lamStar ∈ [a₀, b₀]` satisfying
`f lamStar = P` remains inside `[aₙ, bₙ]`, and the midpoint approximates `lamStar` within
`(b₀ - a₀) / 2 ^ (n + 1)`. -/
theorem dualBisectIterates_contains_root {f : ℝ → ℝ} {P a₀ b₀ lamStar : ℝ}
    (hab : a₀ ≤ b₀) (hfa : P ≤ f a₀) (hfb : f b₀ ≤ P)
    (hanti : StrictAntiOn f (Set.Icc a₀ b₀))
    (hmem : lamStar ∈ Set.Icc a₀ b₀) (hroot : f lamStar = P) (n : ℕ) :
    let ab := dualBisectIterates f P a₀ b₀ n
    ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
      |(ab.1 + ab.2) / 2 - lamStar| ≤ (b₀ - a₀) / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨hle, ha0, hb0, hfa_n, hfb_n⟩ := dualBisectIterates_bracket hab hfa hfb n
  have ha_mem : (dualBisectIterates f P a₀ b₀ n).1 ∈ Set.Icc a₀ b₀ := ⟨ha0, hle.trans hb0⟩
  have hb_mem : (dualBisectIterates f P a₀ b₀ n).2 ∈ Set.Icc a₀ b₀ := ⟨ha0.trans hle, hb0⟩
  have h1 : (dualBisectIterates f P a₀ b₀ n).1 ≤ lamStar := by
    by_contra hlt
    have hlt' : lamStar < (dualBisectIterates f P a₀ b₀ n).1 := not_le.mp hlt
    linarith [hanti hmem ha_mem hlt', hfa_n, hroot]
  have h2 : lamStar ≤ (dualBisectIterates f P a₀ b₀ n).2 := by
    by_contra hlt
    have hlt' : (dualBisectIterates f P a₀ b₀ n).2 < lamStar := not_le.mp hlt
    linarith [hanti hb_mem hmem hlt', hfb_n, hroot]
  have hw := dualBisectIterates_width f P a₀ b₀ n
  refine ⟨h1, h2, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    · rw [show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 by ring, ← div_div, ← hw]
      linarith

/-- Iteration count guarantee (`TWC.tex`, line 714): after `n ≥ log₂((b₀ - a₀) / ε)` bisection
steps, the bracket width satisfies `bₙ - aₙ ≤ ε` (note that `TWC.tex`, line 716 prints
`λ_u - λ_u` as a typographical slip for `λ_u - λ_l`). -/
theorem dualBisectIterates_width_le_of_logb_le (f : ℝ → ℝ) (P a₀ b₀ : ℝ)
    (hab : a₀ ≤ b₀) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (hn : Real.logb 2 ((b₀ - a₀) / ε) ≤ (n : ℝ)) :
    (dualBisectIterates f P a₀ b₀ n).2 - (dualBisectIterates f P a₀ b₀ n).1 ≤ ε := by
  rw [dualBisectIterates_width]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [hε.le]
  · have hpos : 0 < (b₀ - a₀) / ε := div_pos (sub_pos.mpr hlt) hε
    have hrpow : (b₀ - a₀) / ε ≤ (2 : ℝ) ^ (n : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hn
    rw [Real.rpow_natCast] at hrpow
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
      (((div_le_iff₀ hε).mp hrpow).trans_eq (mul_comm _ ε))

private lemma bsPowerOfDual_sqrt_le {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (hZ : 0 < Complex.re (dlSpectralZ ch hp φ U hW l).trace) :
    bsPowerOfDual ch p φ U W l
      (Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)) ≤
      p.bsPowerBudget := by
  let lamUp := Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)
  have hup_pos : 0 < lamUp := Real.sqrt_pos.mpr (div_pos hZ hp.bsPowerBudget_pos)
  rw [bsPowerOfDual_eq_spectral ch hp φ U hW l hup_pos, bsPowerSpectral_def]
  have heig := (dlQuadMatrix_posSemidef ch hp φ U hW l).eigenvalues_nonneg
  have hdiag := re_diag_nonneg_of_posSemidef (dlSpectralZ_posSemidef ch hp φ U hW l)
  have hsum_le : spectralRationalFn (fun i ↦ Complex.re (dlSpectralZ ch hp φ U hW l i i))
      (dlQuadMatrix_posSemidef ch hp φ U hW l).1.eigenvalues lamUp ≤
      (∑ i, Complex.re (dlSpectralZ ch hp φ U hW l i i)) / lamUp ^ 2 :=
    spectralRationalFn_le_sum_div_sq hdiag heig hup_pos
  have hsq : lamUp ^ 2 = Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget :=
    Real.sq_sqrt (div_nonneg hZ.le hp.bsPowerBudget_pos.le)
  rw [show (∑ i, Complex.re (dlSpectralZ ch hp φ U hW l i i)) =
      Complex.re (dlSpectralZ ch hp φ U hW l).trace from by rw [Matrix.trace, Complex.re_sum]; rfl,
    hsq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hZ.ne'] at hsum_le
  exact hsum_le

private lemma ulPowerOfDual_sqrt_le {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hZ : 0 < Complex.re (ulSpectralZ ch φ U hW l k).trace) :
    ulPowerOfDual ch φ U W l k
      (Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)) ≤
      p.userPowerBudget := by
  let lamUp := Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)
  have hup_pos : 0 < lamUp := Real.sqrt_pos.mpr (div_pos hZ hp.userPowerBudget_pos)
  rw [ulPowerOfDual_eq_spectral ch φ U hW l k hup_pos, ulPowerSpectral_def]
  have heig := (ulQuadMatrix_posSemidef ch φ U hW l k).eigenvalues_nonneg
  have hdiag := re_diag_nonneg_of_posSemidef (ulSpectralZ_posSemidef ch φ U hW l k)
  have hsum_le : spectralRationalFn (fun i ↦ Complex.re (ulSpectralZ ch φ U hW l k i i))
      (ulQuadMatrix_posSemidef ch φ U hW l k).1.eigenvalues lamUp ≤
      (∑ i, Complex.re (ulSpectralZ ch φ U hW l k i i)) / lamUp ^ 2 :=
    spectralRationalFn_le_sum_div_sq hdiag heig hup_pos
  have hsq : lamUp ^ 2 = Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget :=
    Real.sq_sqrt (div_nonneg hZ.le hp.userPowerBudget_pos.le)
  rw [show (∑ i, Complex.re (ulSpectralZ ch φ U hW l k i i)) =
      Complex.re (ulSpectralZ ch φ U hW l k).trace from by rw [Matrix.trace, Complex.re_sum]; rfl,
    hsq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hZ.ne'] at hsum_le
  exact hsum_le

private lemma dualBisect_converges_of_Icc {f : ℝ → ℝ} {P a₀ b₀ : ℝ}
    (hab : a₀ ≤ b₀) (hfa : P ≤ f a₀) (hfb : f b₀ ≤ P)
    (hanti : StrictAntiOn f (Set.Icc a₀ b₀)) (hcont : ContinuousOn f (Set.Icc a₀ b₀)) :
    ∃! lamStar : ℝ, lamStar ∈ Set.Icc a₀ b₀ ∧ f lamStar = P ∧
      ∀ n : ℕ, let ab := dualBisectIterates f P a₀ b₀ n;
        ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
          |(ab.1 + ab.2) / 2 - lamStar| ≤ (b₀ - a₀) / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨lamStar, hmem, hroot⟩ := intermediate_value_Icc' hab hcont ⟨hfb, hfa⟩
  refine ⟨lamStar, ⟨hmem, hroot, fun n ↦
    dualBisectIterates_contains_root hab hfa hfb hanti hmem hroot n⟩, ?_⟩
  rintro y ⟨hy_mem, hy_eq, _⟩
  rcases lt_trichotomy y lamStar with hlt | rfl | hgt
  · linarith [hanti hy_mem hmem hlt]
  · rfl
  · linarith [hanti hmem hy_mem hgt]

private lemma trace_re_pos_of_spectral_at_zero {m : Type*} [Fintype m]
    {Z : Matrix m m ℂ} (hZ_psd : Z.PosSemidef) {eig : m → ℝ} {P : ℝ} (hP : 0 < P)
    (h0 : P ≤ spectralRationalFn (fun i ↦ Complex.re (Z i i)) eig 0) :
    0 < Complex.re Z.trace := by
  have hdiag := re_diag_nonneg_of_posSemidef hZ_psd
  have htr_nn : 0 ≤ Complex.re Z.trace := by
    rw [Matrix.trace, Complex.re_sum]; exact Finset.sum_nonneg fun i _ ↦ hdiag i
  refine lt_of_le_of_ne htr_nn fun hzero ↦ ?_
  have hsum0 : (∑ i : m, Complex.re (Z i i)) = 0 := by
    rw [Matrix.trace, Complex.re_sum] at hzero; exact hzero.symm
  have hzi0 : ∀ i, Complex.re (Z i i) = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiag j).mp hsum0 i (Finset.mem_univ i)
  have h0' : spectralRationalFn (fun i ↦ Complex.re (Z i i)) eig 0 = 0 := by
    simp [spectralRationalFn, hzi0]
  linarith

/-- Bisection convergence on `[λ_l, λ_u]` (`0 < λ_l`) for the BS dual multiplier equation
`bsPowerOfDual ... λ = P_B` (`TWC.tex`, lines 482, 714). -/
theorem bsDualBisect_converges {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) {lamLow : ℝ} (hlow_pos : 0 < lamLow)
    (hlow_ge : p.bsPowerBudget ≤ bsPowerOfDual ch p φ U W l lamLow)
    (hZ : 0 < Complex.re (dlSpectralZ ch hp φ U hW l).trace) :
    let lamUp := Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)
    ∃! lamStar : ℝ, lamStar ∈ Set.Icc lamLow lamUp ∧
      bsPowerOfDual ch p φ U W l lamStar = p.bsPowerBudget ∧
      ∀ n : ℕ,
        let ab :=
          dualBisectIterates (bsPowerOfDual ch p φ U W l) p.bsPowerBudget lamLow lamUp n;
        ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
          |(ab.1 + ab.2) / 2 - lamStar| ≤ (lamUp - lamLow) / (2 : ℝ) ^ (n + 1) := by
  intro lamUp
  have hIoi : Set.Icc lamLow lamUp ⊆ Set.Ioi 0 := fun _ hx ↦
    Set.mem_Ioi.mpr (lt_of_lt_of_le hlow_pos hx.1)
  exact dualBisect_converges_of_Icc (dual_root_bs_le_sqrt ch hp φ U hW l hlow_pos hlow_ge)
    hlow_ge (bsPowerOfDual_sqrt_le ch hp φ U hW l hZ)
    ((bsPowerOfDual_strictAnti ch hp φ U hW l hZ).mono hIoi)
    ((bsPowerOfDual_continuousOn_and_tendsto ch hp φ U hW l).1.mono hIoi)

/-- Bisection convergence on `[λ_l, λ_u]` (`0 < λ_l`) for the UL dual multiplier equation
`ulPowerOfDual ... λ = P_U` (`TWC.tex`, lines 482, 714). -/
theorem ulDualBisect_converges {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l)) {lamLow : ℝ} (hlow_pos : 0 < lamLow)
    (hlow_ge : p.userPowerBudget ≤ ulPowerOfDual ch φ U W l k lamLow)
    (hZ : 0 < Complex.re (ulSpectralZ ch φ U hW l k).trace) :
    let lamUp := Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)
    ∃! lamStar : ℝ, lamStar ∈ Set.Icc lamLow lamUp ∧
      ulPowerOfDual ch φ U W l k lamStar = p.userPowerBudget ∧
      ∀ n : ℕ,
        let ab :=
          dualBisectIterates (ulPowerOfDual ch φ U W l k) p.userPowerBudget lamLow lamUp n;
        ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
          |(ab.1 + ab.2) / 2 - lamStar| ≤ (lamUp - lamLow) / (2 : ℝ) ^ (n + 1) := by
  intro lamUp
  have hIoi : Set.Icc lamLow lamUp ⊆ Set.Ioi 0 := fun _ hx ↦
    Set.mem_Ioi.mpr (lt_of_lt_of_le hlow_pos hx.1)
  exact dualBisect_converges_of_Icc (dual_root_ul_le_sqrt ch hp φ U hW l k hlow_pos hlow_ge)
    hlow_ge (ulPowerOfDual_sqrt_le ch hp φ U hW l k hZ)
    ((ulPowerOfDual_strictAnti ch φ U hW l k hZ).mono hIoi)
    ((ulPowerOfDual_continuousOn_and_tendsto ch φ U hW l k).1.mono hIoi)

/-- Bisection convergence starting from `λ_l = 0` (`[0, λ_u]`) for the BS dual multiplier
equation `bsPowerOfDual ... λ = P_B` when `dlQuadMatrix` is positive definite and
`P_B ≤ bsPowerOfDual ... 0` (`TWC.tex`, lines 482, 714). -/
theorem bsDualBisect_converges_from_zero {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (hDlPd : (dlQuadMatrix ch p φ U W l).PosDef)
    (hzero_ge : p.bsPowerBudget ≤ bsPowerOfDual ch p φ U W l 0) :
    let lamUp := Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)
    ∃! lamStar : ℝ, lamStar ∈ Set.Icc 0 lamUp ∧
      bsPowerOfDual ch p φ U W l lamStar = p.bsPowerBudget ∧
      ∀ n : ℕ,
        let ab :=
          dualBisectIterates (bsPowerOfDual ch p φ U W l) p.bsPowerBudget 0 lamUp n;
        ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
          |(ab.1 + ab.2) / 2 - lamStar| ≤ lamUp / (2 : ℝ) ^ (n + 1) := by
  intro lamUp
  have hA_psd := dlQuadMatrix_posSemidef ch hp φ U hW l
  have h0_spec : p.bsPowerBudget ≤ bsPowerSpectral ch hp φ U hW l 0 := by
    rwa [← bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
      (posDef_add_smul_one_posDef hDlPd le_rfl)]
  have hZ : 0 < Complex.re (dlSpectralZ ch hp φ U hW l).trace :=
    trace_re_pos_of_spectral_at_zero (dlSpectralZ_posSemidef ch hp φ U hW l)
      hp.bsPowerBudget_pos h0_spec
  have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
    rw [Subsingleton.elim hA_psd.1 hDlPd.1]; exact hDlPd.eigenvalues_pos i
  have heq : Set.EqOn (spectralRationalFn
      (fun i ↦ Complex.re (dlSpectralZ ch hp φ U hW l i i)) hA_psd.1.eigenvalues)
      (bsPowerOfDual ch p φ U W l) (Set.Icc 0 lamUp) := fun x hx ↦
    (bsPowerOfDual_eq_spectral_of_posDef ch hp φ U hW l
      (posDef_add_smul_one_posDef hDlPd hx.1)).symm
  have hcont : ContinuousOn (bsPowerOfDual ch p φ U W l) (Set.Icc 0 lamUp) :=
    ((spectralRationalFn_continuousOn_nonneg heig_pos).mono
      (fun _ hx ↦ Set.mem_Ici.mpr hx.1 : Set.Icc 0 lamUp ⊆ Set.Ici 0)).congr heq.symm
  simpa only [sub_zero] using dualBisect_converges_of_Icc (Real.sqrt_nonneg _) hzero_ge
    (bsPowerOfDual_sqrt_le ch hp φ U hW l hZ)
    ((bsPowerOfDual_strictAnti_nonneg ch hp φ U hW l hDlPd hZ).mono
      (fun _ hx ↦ Set.mem_Ici.mpr hx.1 : Set.Icc 0 lamUp ⊆ Set.Ici 0))
    hcont

/-- Bisection convergence starting from `λ_l = 0` (`[0, λ_u]`) for the UL dual multiplier
equation `ulPowerOfDual ... λ = P_U` when `ulQuadMatrix` is positive definite and
`P_U ≤ ulPowerOfDual ... 0` (`TWC.tex`, lines 482, 714). -/
theorem ulDualBisect_converges_from_zero {d : NetworkDimensions} (ch : NetworkChannels d)
    {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    (l : Fin d.numCells) (k : Fin (d.ulUsers l))
    (hUlPd : (ulQuadMatrix ch φ U W l k).PosDef)
    (hzero_ge : p.userPowerBudget ≤ ulPowerOfDual ch φ U W l k 0) :
    let lamUp := Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)
    ∃! lamStar : ℝ, lamStar ∈ Set.Icc 0 lamUp ∧
      ulPowerOfDual ch φ U W l k lamStar = p.userPowerBudget ∧
      ∀ n : ℕ,
        let ab :=
          dualBisectIterates (ulPowerOfDual ch φ U W l k) p.userPowerBudget 0 lamUp n;
        ab.1 ≤ lamStar ∧ lamStar ≤ ab.2 ∧
          |(ab.1 + ab.2) / 2 - lamStar| ≤ lamUp / (2 : ℝ) ^ (n + 1) := by
  intro lamUp
  have hA_psd := ulQuadMatrix_posSemidef ch φ U hW l k
  have h0_spec : p.userPowerBudget ≤ ulPowerSpectral ch φ U hW l k 0 := by
    rwa [← ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
      (posDef_add_smul_one_posDef hUlPd le_rfl)]
  have hZ : 0 < Complex.re (ulSpectralZ ch φ U hW l k).trace :=
    trace_re_pos_of_spectral_at_zero (ulSpectralZ_posSemidef ch φ U hW l k)
      hp.userPowerBudget_pos h0_spec
  have heig_pos : ∀ i, 0 < hA_psd.1.eigenvalues i := fun i ↦ by
    rw [Subsingleton.elim hA_psd.1 hUlPd.1]; exact hUlPd.eigenvalues_pos i
  have heq : Set.EqOn (spectralRationalFn
      (fun i ↦ Complex.re (ulSpectralZ ch φ U hW l k i i)) hA_psd.1.eigenvalues)
      (ulPowerOfDual ch φ U W l k) (Set.Icc 0 lamUp) := fun x hx ↦
    (ulPowerOfDual_eq_spectral_of_posDef ch φ U hW l k
      (posDef_add_smul_one_posDef hUlPd hx.1)).symm
  have hcont : ContinuousOn (ulPowerOfDual ch φ U W l k) (Set.Icc 0 lamUp) :=
    ((spectralRationalFn_continuousOn_nonneg heig_pos).mono
      (fun _ hx ↦ Set.mem_Ici.mpr hx.1 : Set.Icc 0 lamUp ⊆ Set.Ici 0)).congr heq.symm
  simpa only [sub_zero] using dualBisect_converges_of_Icc (Real.sqrt_nonneg _) hzero_ge
    (ulPowerOfDual_sqrt_le ch hp φ U hW l k hZ)
    ((ulPowerOfDual_strictAnti_nonneg ch φ U hW l k hUlPd hZ).mono
      (fun _ hx ↦ Set.mem_Ici.mpr hx.1 : Set.Icc 0 lamUp ⊆ Set.Ici 0))
    hcont

end BisectionAlgorithmAndComplexity

end Papers.arxiv_2305_01341
