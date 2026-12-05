module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Splitting-type variational problems with asymmetrical growth conditions", arXiv:2301.01072,
   https://arxiv.org/abs/2301.01072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01072.WeightedLemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# General Starting Differential Inequality (Proposition 4.1)

Section 4 (`Proposition 4.1`) of Bildhauer & Fuchs (`arXiv:2301.01072v1`):
integration-by-parts starting estimate bounding
$\int_V f_i(\partial_i u) \Gamma^{1+\gamma}(|\partial_i u|) \eta^{2k}\,dx$ by first- and
second-order mixed terms without requiring minimality.

## Main declarations

* `Papers.arxiv_2301_01072.starting_inequality`: Proposition 4.1.

## Source correspondence

* `asymmetrical_splitting.tex` (`arXiv:2301.01072v1`):
  - Section 4 (`Proposition \label{proof prop 1}`, `(\ref{proof 1})`–`(\ref{proof 6})`):
    `starting_inequality`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2301_01072

section Proposition41

private lemma continuous_piLp_apply {n : ℕ} (j : Fin n) :
    Continuous (fun Z : EuclideanSpace ℝ (Fin n) ↦ Z j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).continuous

private lemma abs_le_norm_piLp {n : ℕ} (Z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |Z j| ≤ ‖Z‖ := by
  have h : ‖Z j‖ ≤ ‖Z‖ := PiLp.norm_apply_le Z j
  rwa [Real.norm_eq_abs] at h

private lemma exists_contDiff_with_bounded_deriv_eq_on_Icc {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ G' : ℝ → ℝ, ∃ N : ℝ≥0, ContDiff ℝ 1 G' ∧ (∀ t, ‖deriv G' t‖₊ ≤ N) ∧
      (∀ t ∈ Icc (-M) M, G' t = G t) ∧ (∀ t ∈ Icc (-M) M, deriv G' t = deriv G t) := by
  obtain ⟨k, hk, hk_id, hk_supp, _⟩ :=
    TauCeti.exists_contDiff_cutoff_id (r := M + 1) (R := M + 2) (by linarith) (by linarith)
  let G' : ℝ → ℝ := G ∘ k
  have hG'_c2 : ContDiff ℝ 2 G' := hG.comp (hk.of_le (by simp))
  have hG'_c1 : ContDiff ℝ 1 G' := hG'_c2.of_le (by simp)
  have hderiv_cont : Continuous (deriv G') := hG'_c1.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(M + 2)) (b := M + 2)).exists_bound_of_continuousOn
    hderiv_cont.continuousOn
  let N : ℝ := max B 0
  have hN0 : 0 ≤ N := le_max_right _ _
  refine ⟨G', ⟨N, hN0⟩, hG'_c1, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change ‖deriv G' t‖ ≤ N
    by_cases htI : t ∈ Icc (-(M + 2)) (M + 2)
    · exact (hB t htI).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or, not_le, not_le] at htI
      have hlt : M + 2 < |t| := by
        rcases htI with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hev : G' =ᶠ[𝓝 t] fun _ ↦ G 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with s hs
        simp [G', hk_supp s hs.le]
      simp [hev.deriv_eq, hN0]
  · have habs : |t| ≤ M + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    simp [G', hk_id t habs]
  · have hev : G' =ᶠ[𝓝 t] G := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(M + 1) < t)
        (by linarith [ht.2] : t < M + 1)] with s hs
      have habs : |s| ≤ M + 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      simp [G', hk_id s habs]
    exact hev.deriv_eq

/-- **Proposition 4.1: Starting inequality.**
Suppose $f_i : \mathbb{R} \to [0, \infty)$ is of class $C^2$ with at most polynomial growth,
$\overline{V} \subseteq D$ with $|V| < \infty$, $\eta \in C_c^\infty(V)$ satisfies
$0 \le \eta \le 1$ and $\|\nabla \eta\| \le c_\eta / r$, $\gamma \in \mathbb{R}$, and
$M_0 \ge 0$. Then there exist $k_0 \in \mathbb{N}$ and, for every $k \ge k_0$, a constant $C > 0$
depending only on $f_i, \gamma, k, c_\eta, r, |V|, M_0$ such that for every
$u \in L^\infty(D) \cap W^{1,\infty}_{\mathrm{loc}}(D) \cap W^{2,2}_{\mathrm{loc}}(D)$
with $\|u\|_{L^\infty(D)} \le M_0$,
$$\int_V f_i(\partial_i u) \Gamma^{1+\gamma}(|\partial_i u|) \eta^{2k}\,dx \le
C \Bigg[1 + \int_V |\partial_i \partial_i u| \Gamma^\gamma(|\partial_i u|) f_i(\partial_i u)
\eta^{2k}\,dx + \int_V |\partial_i \partial_i u| |f_i'(\partial_i u)|
\Gamma^{1/2+\gamma}(|\partial_i u|) \eta^{2k}\,dx\Bigg].$$ -/
theorem starting_inequality {n : ℕ}
    {fi : ℝ → ℝ} (hfi0 : ∀ t, 0 ≤ fi t) (hfi_c2 : ContDiff ℝ 2 fi)
    (hfi_poly : ∃ s > 0, ∃ c > 0, ∃ T ≥ (1 : ℝ), ∀ t : ℝ, T ≤ |t| → fi t ≤ c * |t| ^ s)
    {D V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVD : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ D)
    (hV_fin : volume (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (i : Fin n)
    (η : 𝓓(V, ℝ)) (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    {cη r : ℝ} (hcη : 0 ≤ cη) (hr : 0 < r)
    (hgradη : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ cη / r)
    (γ : ℝ) {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∃ C > (0 : ℝ),
      ∀ {u : W1p volume D 1} (_hreg : IsRegularSobolevFun D u)
        (_hu_linf : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          |W1p.value u x| ≤ M0)
        {u22 : Wkp volume V 2 2}
        (_hu22 : Wkp.value 2 u22 =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
          W1p.value u)
        {di : W1p volume V 2}
        (_hdi : HasWeakLineDerivOn volume V (Wkp.value 2 u22) (W1p.value di)
          (EuclideanSpace.single i 1)),
        (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
            (η x) ^ (2 * k)) ≤
        C * (1 +
          (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
              fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
          (∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
            |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
              gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let Vs : Set E := V
  have hV_sub_D : V ≤ D := subset_closure.trans hVD
  -- Step 1: Apply Lemma 4.2 to `φ(t) = fi(t) * Γ(|t|)^γ` and `ψ(t) = fi(t) * Γ(|t|)^(1 + γ)`.
  obtain ⟨s, hs, c_p, hc_p, T_p, hT_p, hpoly⟩ := hfi_poly
  obtain ⟨Cf, hCf, hfi_gam⟩ :=
    exists_le_mul_gammaWeight_rpow_of_poly (s := (s : ℝ)) (c := c_p) (T := T_p)
      hfi0 hfi_c2.continuous (Nat.cast_pos.mpr hs) hc_p (by linarith : 0 < T_p)
      (fun t ht ↦ (hpoly t ht).trans_eq (by rw [Real.rpow_natCast]))
  let φ : ℝ → ℝ := fun t ↦ fi t * gammaWeight |t| ^ γ
  let ψ : ℝ → ℝ := fun t ↦ fi t * gammaWeight |t| ^ (1 + γ)
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t ↦ mul_nonneg (hfi0 t) (gammaWeight_rpow_pos _ _).le
  let τ : ℝ := (s : ℝ) / 2 + max (1 + γ) 0
  have hτ : 0 < τ := add_pos_of_pos_of_nonneg (half_pos (Nat.cast_pos.mpr hs)) (le_max_right _ _)
  obtain ⟨ρ, hρ, C42, hC42, hlem42⟩ := poly_weight_rpow_bound_real (φ := φ) hψ0 hCf hτ
    (fun t ↦ by
      dsimp [ψ]
      calc
        fi t * gammaWeight |t| ^ (1 + γ)
          ≤ (Cf * gammaWeight |t| ^ ((s : ℝ) / 2)) * gammaWeight |t| ^ max (1 + γ) 0 :=
              mul_le_mul (hfi_gam t) (gammaWeight_rpow_le_gammaWeight_rpow (le_max_left _ _) _)
                (gammaWeight_rpow_pos _ _).le
                (mul_nonneg hCf.le (gammaWeight_rpow_pos _ _).le)
        _ = Cf * gammaWeight |t| ^ τ := by
              rw [mul_assoc, ← Real.rpow_add (gammaWeight_pos |t|)])
    zero_lt_one zero_lt_one (fun t ↦ by
      dsimp [φ, ψ]
      have heq : gammaWeight |t| ^ γ = gammaWeight |t| ^ (-1 : ℝ) * gammaWeight |t| ^ (1 + γ) := by
        rw [← Real.rpow_add (gammaWeight_pos |t|)]
        congr 1; ring
      rw [heq]; ring_nf; exact le_rfl)
  let ρs : ℝ := ρ / (ρ - 1)
  let k0 : ℕ := max 2 (Nat.ceil ρs + 1)
  -- Step 2: Auxiliary `C²` test function `H(t) = t * fi(t) * Γ(t)^γ` and its derivative bound.
  let H : ℝ → ℝ := fun t ↦ t * fi t * gammaWeight t ^ γ
  have hH_c2 : ContDiff ℝ 2 H :=
    (contDiff_id.mul hfi_c2).mul
      ((contDiff_gammaWeight (m := 2)).rpow_const_of_ne fun t ↦ (gammaWeight_pos t).ne')
  have hH_deriv : ∀ t, deriv H t =
      fi t * gammaWeight |t| ^ γ + t * deriv fi t * gammaWeight |t| ^ γ +
        2 * γ * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1) := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * fi s) (1 * fi t + t * deriv fi t) t :=
      (hasDerivAt_id t).mul (hfi_c2.differentiable (by decide) t).hasDerivAt
    have hd2 : HasDerivAt H
        ((1 * fi t + t * deriv fi t) * gammaWeight t ^ γ +
          (t * fi t) * (2 * γ * t * gammaWeight t ^ (γ - 1))) t :=
      hd1.mul (hasDerivAt_gammaWeight_rpow γ t)
    rw [hd2.deriv, gammaWeight_abs]
    ring
  have hH_deriv_bound : ∀ t, |deriv H t| ≤
      (1 + 2 * |γ|) * fi t * gammaWeight |t| ^ γ +
        |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) := fun t ↦ by
    rw [hH_deriv]
    have ht_abs : |t| ≤ gammaWeight |t| ^ ((1 : ℝ) / 2) := by
      rw [gammaWeight_abs]; exact abs_le_rpow_half_gammaWeight t
    have ht_sq : t ^ 2 ≤ gammaWeight |t| := by
      rw [gammaWeight_abs]; exact sq_le_gammaWeight t
    have hterm1 : |fi t * gammaWeight |t| ^ γ| = fi t * gammaWeight |t| ^ γ :=
      abs_of_nonneg (mul_nonneg (hfi0 t) (gammaWeight_rpow_pos _ _).le)
    have hterm2 : |t * deriv fi t * gammaWeight |t| ^ γ| ≤
        |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
      calc
        |t| * |deriv fi t| * gammaWeight |t| ^ γ
          ≤ gammaWeight |t| ^ ((1 : ℝ) / 2) * |deriv fi t| * gammaWeight |t| ^ γ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _))
                (gammaWeight_rpow_pos _ _).le
        _ = |deriv fi t| * (gammaWeight |t| ^ ((1 : ℝ) / 2) * gammaWeight |t| ^ γ) := by ring
        _ = |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) := by
              rw [← Real.rpow_add (gammaWeight_pos |t|)]
    have hterm3 : |2 * γ * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1)| ≤
        2 * |γ| * fi t * gammaWeight |t| ^ γ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg (sq_nonneg t),
        abs_of_nonneg (hfi0 t), abs_of_nonneg (gammaWeight_rpow_pos _ _).le]
      calc
        2 * |γ| * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1)
          ≤ 2 * |γ| * gammaWeight |t| * fi t * gammaWeight |t| ^ (γ - 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ht_sq (by positivity)) (hfi0 t))
                (gammaWeight_rpow_pos _ _).le
        _ = 2 * |γ| * fi t * (gammaWeight |t| ^ (1 : ℝ) * gammaWeight |t| ^ (γ - 1)) := by
              rw [Real.rpow_one]; ring
        _ = 2 * |γ| * fi t * gammaWeight |t| ^ γ := by
              rw [← Real.rpow_add (gammaWeight_pos |t|)]
              congr 2; ring
    calc
      |fi t * gammaWeight |t| ^ γ + t * deriv fi t * gammaWeight |t| ^ γ +
          2 * γ * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1)|
        ≤ |fi t * gammaWeight |t| ^ γ + t * deriv fi t * gammaWeight |t| ^ γ| +
            |2 * γ * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1)| :=
            abs_add_le _ _
      _ ≤ |fi t * gammaWeight |t| ^ γ| + |t * deriv fi t * gammaWeight |t| ^ γ| +
            |2 * γ * t ^ 2 * fi t * gammaWeight |t| ^ (γ - 1)| :=
            add_le_add_left
              (abs_add_le (fi t * gammaWeight |t| ^ γ) (t * deriv fi t * gammaWeight |t| ^ γ)) _
      _ ≤ fi t * gammaWeight |t| ^ γ + |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) +
            2 * |γ| * fi t * gammaWeight |t| ^ γ := by
            rw [hterm1]
            exact add_le_add (add_le_add_right hterm2 _) hterm3
      _ = (1 + 2 * |γ|) * fi t * gammaWeight |t| ^ γ +
            |deriv fi t| * gammaWeight |t| ^ ((1 : ℝ) / 2 + γ) := by ring
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hfi_cont : Continuous fi := hfi_c2.continuous
  have hdfi_cont : Continuous (deriv fi) :=
    ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hfi_c2).2.2.continuous
  -- Step 3: Fix `k ≥ k0` and define the uniform constant `C` independent of `u`.
  refine ⟨k0, fun k hk ↦ ?_⟩
  have hk_ge2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_gt_ceil : Nat.ceil ρs < k :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans hk)
  have hρs_le_km1 : ρs ≤ (k : ℝ) - 1 := by
    have hceil_le : (Nat.ceil ρs : ℝ) ≤ (k : ℝ) - 1 := by
      have : Nat.ceil ρs ≤ k - 1 := Nat.le_sub_one_of_lt hk_gt_ceil
      have := Nat.cast_le (α := ℝ).mpr this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact (Nat.le_ceil ρs).trans hceil_le
  let ηpow : 𝓓(V, ℝ) :=
    ⟨fun x ↦ (η x) ^ (2 * k), (η.contDiff.pow (2 * k)),
      HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport fun x hx ↦ by
        rw [Function.mem_support] at hx
        exact subset_tsupport _ fun h0 ↦ hx (by simp [h0, show 2 * k ≠ 0 by omega]),
      (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦ by
        simp [h0, show 2 * k ≠ 0 by omega] at hx)
        (isClosed_tsupport (η : E → ℝ))).trans η.tsupport_subset⟩
  have hηpow_eval : ∀ y, ηpow y = (η y) ^ (2 * k) := fun _ ↦ rfl
  have hd_ηpow : ∀ x, gradient (ηpow : E → ℝ) x =
      (2 * (k : ℝ) * (η x) ^ (2 * k - 1)) • gradient (η : E → ℝ) x := fun x ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k))
        (((2 * k : ℕ) : ℝ) * (η x) ^ (2 * k - 1)) (η x) :=
      hasDerivAt_pow (2 * k) (η x)
    have hd2 : fderiv ℝ (fun y ↦ (η y) ^ (2 * k)) x =
        (((2 * k : ℕ) : ℝ) * (η x) ^ (2 * k - 1)) • fderiv ℝ (η : E → ℝ) x :=
      (hd1.comp_hasFDerivAt x (η.contDiff.differentiable (by decide) x).hasFDerivAt).fderiv
    refine (InnerProductSpace.toDual ℝ E).injective ?_
    ext w
    have hcoe : (ηpow : E → ℝ) = fun y ↦ (η y) ^ (2 * k) := rfl
    simp only [toDual_gradient, hcoe, hd2, map_smul, smul_apply, smul_eq_mul]
    push_cast
    ring
  let B : ℝ := M0 * (2 * (k : ℝ)) * (cη / r)
  let K : ℝ := B ^ 2 + 1
  let C_const : ℝ := (1 / 4 : ℝ) ^ (-(1 / (ρ - 1))) * K ^ ρs + K * C42
  let C : ℝ := max (2 * max (C_const * volume.real Vs) (max (M0 * (1 + 2 * |γ|)) M0)) 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have hC1 : 2 * (C_const * volume.real Vs) ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two).trans (le_max_left _ _)
  have hC2 : 2 * (M0 * (1 + 2 * |γ|)) ≤ C :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) zero_le_two).trans
      (le_max_left _ _)
  have hC3 : 2 * M0 ≤ C :=
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) zero_le_two).trans
      (le_max_left _ _)
  refine ⟨C, hC_pos, fun {u} hreg hu_linf {u22} hu22 {di} hdi ↦ ?_⟩
  -- Step 4: Uniform local bounds on `u` and `∇u` on `V`, and truncated test function `H'`.
  obtain ⟨Mu, hMu_nn, hgrad_u_bound⟩ := hreg.exists_grad_bound_of_closure_subset hVD
  have hu_bound : ∀ᵐ x ∂volume.restrict Vs, |W1p.value u x| ≤ M0 :=
    hu_linf.filter_mono (ae_mono (Measure.restrict_mono hV_sub_D le_rfl))
  have hdi_val_eq : (W1p.value di : E → ℝ) =ᵐ[volume.restrict Vs] fun x ↦ W1p.gradient u x i := by
    have hweak_u : HasWeakLineDerivOn volume V (Wkp.value 2 u22)
        (fun x ↦ W1p.gradient u x i) (EuclideanSpace.single i 1) := by
      have hw1 := ((W1p.hasWeakFDerivOn (W1p.restrictL hV_sub_D u)).congr_ae
        ((W1p.value_restrictL_ae hV_sub_D u).trans hu22.symm)).hasWeakLineDerivOn
        (EuclideanSpace.single i 1)
      refine hw1.congr_ae_deriv ?_
      filter_upwards [W1p.gradient_restrictL_ae (mu := volume) (p := 1) hV_sub_D u] with x hx
      rw [innerSL_apply_apply, hx, EuclideanSpace.inner_single_right]
      simp
    exact hdi.ae_eq hweak_u
  have hdi_bound : ∀ᵐ x ∂volume.restrict Vs, W1p.value di x ∈ Icc (-Mu) Mu := by
    filter_upwards [hdi_val_eq, hgrad_u_bound] with x h1 h2
    rw [h1, mem_Icc, ← abs_le]
    exact (abs_le_norm_piLp (W1p.gradient u x) i).trans h2
  obtain ⟨H', _, hH'_c1, hH'_lip, hH'_eq, hH'_deriv⟩ :=
    exists_contDiff_with_bounded_deriv_eq_on_Icc hH_c2 hMu_nn
  let u2 : W1p volume V 2 := Wkp.lowerOrder 1 u22
  have hu2_val : (W1p.value u2 : E → ℝ) =ᵐ[volume.restrict Vs] W1p.value u := by
    rw [Wkp.value_lowerOrder_one u22]
    exact hu22
  have hu2_grad : (W1p.gradient u2 : E → E) =ᵐ[volume.restrict Vs] W1p.gradient u := by
    have hweak : HasWeakFDerivOn volume V (W1p.value u2)
        (fun x ↦ innerSL ℝ (W1p.gradient u x)) :=
      ((W1p.hasWeakFDerivOn (W1p.restrictL hV_sub_D u)).congr_ae
        ((W1p.value_restrictL_ae hV_sub_D u).trans hu2_val.symm)).congr_ae_deriv (by
          filter_upwards [W1p.gradient_restrictL_ae (mu := volume) (p := 1) hV_sub_D u] with y hy
          rw [hy])
    have hae := (W1p.hasWeakFDerivOn u2).ae_eq hweak
    filter_upwards [hae] with x hx
    exact (InnerProductSpace.toDual ℝ E).injective (by
      ext y
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
        congrArg (fun l : E →L[ℝ] ℝ ↦ l y) hx)
  obtain ⟨Mfi, hMfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hfi_cont.continuousOn
  obtain ⟨Mdfi, hMdfi⟩ := (isCompact_Icc (a := -Mu) (b := Mu)).exists_bound_of_continuousOn
    hdfi_cont.continuousOn
  let Mfi0 : ℝ := max Mfi 0
  let Mdfi0 : ℝ := max Mdfi 0
  -- Construct `ψ_test = η^(2k) * H'(di) ∈ W^{1,2}_0(V)`.
  let ψ_test : W1p volume V 2 := W1p.testFunctionSMulComp h2_ne_top ηpow hH'_c1 hH'_lip di
  have hψ_mem : ψ_test ∈ w1p0Submodule volume V 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact h2_ne_top η.hasCompactSupport η.tsupport_subset ?_
    filter_upwards [W1p.value_testFunctionSMulComp_ae h2_ne_top ηpow hH'_c1 hH'_lip di]
      with x hx hxK
    have hηx : (η : E → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxK).self_of_nhds
    rw [hx, hηpow_eval, hηx]
    simp [show 2 * k ≠ 0 by omega]
  have hibp := setIntegral_gradient_mul_eq_neg_of_mem_w1p0 u2 i hψ_mem
  have hlhs_ibp : (∫ x in Vs, W1p.gradient u2 x i * W1p.value ψ_test x) =
      ∫ x in Vs, (W1p.gradient u x i) ^ 2 * fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k) := by
    refine integral_congr_ae ?_
    filter_upwards [hu2_grad, W1p.value_testFunctionSMulComp_ae h2_ne_top ηpow hH'_c1 hH'_lip di,
      hdi_bound, hdi_val_eq] with x hgu hval hxb hxv
    rw [hgu, hval, hηpow_eval, hH'_eq _ hxb, hxv]
    dsimp [H]
    rw [gammaWeight_abs]
    ring
  have hrhs_ibp : (∫ x in Vs, W1p.value u2 x * W1p.gradient ψ_test x i) =
      ∫ x in Vs, W1p.value u x *
        ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
          H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
            gradient (η : E → ℝ) x i)) := by
    refine integral_congr_ae ?_
    filter_upwards [hu2_val, W1p.gradient_testFunctionSMulComp_ae h2_ne_top ηpow hH'_c1 hH'_lip di,
      hdi_bound, hdi_val_eq] with x hvu hgx hxb hxv
    rw [hvu, hgx, hd_ηpow x, hηpow_eval, hH'_eq _ hxb, hH'_deriv _ hxb, hxv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hlhs_ibp, hrhs_ibp] at hibp
  -- Integrability of the LHS, middle, and RHS integrands on `Vs`.
  let G_gam : ℝ → ℝ := fun p ↦ gammaWeight Mu ^ max p 0
  have hgam_le : ∀ p : ℝ, ∀ x, |W1p.gradient u x i| ≤ Mu →
      gammaWeight |W1p.gradient u x i| ^ p ≤ G_gam p := fun p x hux ↦ by
    have h1 := gammaWeight_rpow_le_gammaWeight_rpow (le_max_left p 0) |W1p.gradient u x i|
    have h2 : gammaWeight |W1p.gradient u x i| ≤ gammaWeight Mu := by
      rw [gammaWeight_abs, gammaWeight_def, gammaWeight_def]
      nlinarith [sq_abs (W1p.gradient u x i), abs_nonneg (W1p.gradient u x i)]
    exact h1.trans (Real.rpow_le_rpow (gammaWeight_pos _).le h2 (le_max_right p 0))
  have hint_lhs : IntegrableOn
      (fun x ↦ fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
        (η x) ^ (2 * k)) Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
          (η x) ^ (2 * k)) (volume.restrict Vs) := by
      have h1 := hfi_cont.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply i).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ (1 + γ))
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
      exact (h1.mul h2).mul h3
    refine (integrableOn_const (C := Mfi0 * G_gam (1 + γ))
      (hs := hV_fin.ne) (hC := eNorm_ne_top)).mono' hmeas ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
    have hi_mem : W1p.gradient u x i ∈ Icc (-Mu) Mu := abs_le.mp hi_abs
    have hfi_le : fi (W1p.gradient u x i) ≤ Mfi0 :=
      (Real.norm_of_nonneg (hfi0 _)).symm.trans_le ((hMfi _ hi_mem).trans (le_max_left Mfi 0))
    have hη_le1 : (η x) ^ (2 * k) ≤ 1 := pow_le_one₀ (hη0 x) (hη1 x)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hfi0 _)
      (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _))]
    calc
      fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)
        ≤ Mfi0 * G_gam (1 + γ) * 1 :=
            mul_le_mul (mul_le_mul hfi_le (hgam_le (1 + γ) x hi_abs)
              (gammaWeight_rpow_pos _ _).le (le_max_right _ _))
              hη_le1 (pow_nonneg (hη0 x) _)
              (mul_nonneg (le_max_right _ _) (gammaWeight_rpow_pos _ _).le)
      _ = Mfi0 * G_gam (1 + γ) := mul_one _
  have hint_gam : IntegrableOn
      (fun x ↦ fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ γ *
        (η x) ^ (2 * k)) Vs volume := by
    refine hint_lhs.mono' ?_ ?_
    · have h1 := hfi_cont.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply i).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ γ)
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h3 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
      exact (h1.mul h2).mul h3
    · filter_upwards with x
      have hnn : 0 ≤ fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ γ *
          (η x) ^ (2 * k) :=
        mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
      rw [Real.norm_of_nonneg hnn]
      have hgam_mono : gammaWeight |W1p.gradient u x i| ^ γ ≤
          gammaWeight |W1p.gradient u x i| ^ (1 + γ) :=
        gammaWeight_rpow_le_gammaWeight_rpow (by linarith) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgam_mono (hfi0 _)) (pow_nonneg (hη0 x) _)
  have hdi_int : IntegrableOn (fun x ↦ |W1p.gradient di x i|) Vs volume := by
    have : Fact (volume Vs < ⊤) := ⟨hV_fin⟩
    have hmem1 : MemLp (W1p.gradient di) 1 (volume.restrict Vs) :=
      (Lp.memLp (W1p.gradient di)).mono_exponent one_le_two
    refine hmem1.norm.integrable_norm_rpow one_ne_zero (by norm_num) |>.mono'
      (((continuous_piLp_apply i).norm.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      ENNReal.toReal_one, Real.rpow_one]
    exact abs_le_norm_piLp (W1p.gradient di x) i
  have hint_I1 : IntegrableOn
      (fun x ↦ |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
        fi (W1p.gradient u x i) * (η x) ^ (2 * k)) Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
          fi (W1p.gradient u x i) * (η x) ^ (2 * k)) (volume.restrict Vs) := by
      have h1 : AEStronglyMeasurable (fun x ↦ |W1p.gradient di x i|) (volume.restrict Vs) :=
        ((continuous_piLp_apply i).norm.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ γ)
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h3 := hfi_cont.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply i).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h4 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
      exact ((h1.mul h2).mul h3).mul h4
    refine (hdi_int.const_mul (G_gam γ * Mfi0)).mono' hmeas ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
    have hi_mem : W1p.gradient u x i ∈ Icc (-Mu) Mu := abs_le.mp hi_abs
    have hfi_le : fi (W1p.gradient u x i) ≤ Mfi0 :=
      (Real.norm_of_nonneg (hfi0 _)).symm.trans_le ((hMfi _ hi_mem).trans (le_max_left Mfi 0))
    have hnn : 0 ≤ |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
        fi (W1p.gradient u x i) * (η x) ^ (2 * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (gammaWeight_rpow_pos _ _).le)
        (hfi0 _)) (pow_nonneg (hη0 x) _)
    have hG_nn : 0 ≤ G_gam γ := (gammaWeight_rpow_pos _ _).le
    have hMfi0_nn : 0 ≤ Mfi0 := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    calc
      |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
          fi (W1p.gradient u x i) * (η x) ^ (2 * k)
        ≤ |W1p.gradient di x i| * G_gam γ * Mfi0 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hgam_le γ x hi_abs) (abs_nonneg _))
              hfi_le (hfi0 _) (mul_nonneg (abs_nonneg _) hG_nn))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) hG_nn) hMfi0_nn)
      _ = G_gam γ * Mfi0 * |W1p.gradient di x i| := by ring
  have hint_I2 : IntegrableOn
      (fun x ↦ |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) Vs volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k))
        (volume.restrict Vs) := by
      have h1 : AEStronglyMeasurable (fun x ↦ |W1p.gradient di x i|) (volume.restrict Vs) :=
        ((continuous_piLp_apply i).norm.measurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable).aestronglyMeasurable
      have h2 := hdfi_cont.norm.aestronglyMeasurable.comp_aemeasurable
        ((continuous_piLp_apply i).measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
            (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h3 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ))
          (volume.restrict Vs) :=
        (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
          fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
      have h4 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
        (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
      exact ((h1.mul h2).mul h3).mul h4
    refine (hdi_int.const_mul (Mdfi0 * G_gam ((1 : ℝ) / 2 + γ))).mono' hmeas ?_
    filter_upwards [hgrad_u_bound] with x hux
    have hi_abs : |W1p.gradient u x i| ≤ Mu := (abs_le_norm_piLp (W1p.gradient u x) i).trans hux
    have hi_mem : W1p.gradient u x i ∈ Icc (-Mu) Mu := abs_le.mp hi_abs
    have hdfi_le : |deriv fi (W1p.gradient u x i)| ≤ Mdfi0 :=
      (Real.norm_eq_abs _).symm.trans_le ((hMdfi _ hi_mem).trans (le_max_left Mdfi 0))
    have hnn : 0 ≤ |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k) :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
    have hG_nn : 0 ≤ G_gam ((1 : ℝ) / 2 + γ) := (gammaWeight_rpow_pos _ _).le
    have hMdfi0_nn : 0 ≤ Mdfi0 := le_max_right _ _
    rw [Real.norm_of_nonneg hnn]
    calc
      |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)
        ≤ |W1p.gradient di x i| * Mdfi0 * G_gam ((1 : ℝ) / 2 + γ) * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdfi_le (abs_nonneg _))
              (hgam_le _ x hi_abs) (gammaWeight_rpow_pos _ _).le
              (mul_nonneg (abs_nonneg _) hMdfi0_nn))
              (pow_le_one₀ (hη0 x) (hη1 x)) (pow_nonneg (hη0 x) _)
              (mul_nonneg (mul_nonneg (abs_nonneg _) hMdfi0_nn) hG_nn)
      _ = Mdfi0 * G_gam ((1 : ℝ) / 2 + γ) * |W1p.gradient di x i| := by ring
  -- Step 5: Bound `|ibp_rhs| + gam_term` a.e. via `starting_inequality_pointwise` and integrate.
  let rhs_pt : E → ℝ := fun x ↦
    (1 / 2 : ℝ) * (fi (W1p.gradient u x i) *
      gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) +
    (M0 * (1 + 2 * |γ|)) * (|W1p.gradient di x i| *
      gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
    M0 * (|W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
      gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) +
    C_const
  have hint_rhs : IntegrableOn rhs_pt Vs volume :=
    (((hint_lhs.const_mul (1 / 2 : ℝ)).add
      (hint_I1.const_mul (M0 * (1 + 2 * |γ|)))).add
      (hint_I2.const_mul M0)).add
      (integrableOn_const (C := C_const) (hs := hV_fin.ne) (hC := eNorm_ne_top))
  have hbound_ae : ∀ᵐ x ∂volume.restrict Vs,
      |W1p.value u x *
        ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
          H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
            gradient (η : E → ℝ) x i))| +
      fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k) ≤
        rhs_pt x := by
    filter_upwards [hu_bound] with x hux
    have hgη_le : |gradient (η : E → ℝ) x i| ≤ cη / r :=
      (abs_le_norm_piLp (gradient (η : E → ℝ) x) i).trans (hgradη x)
    exact starting_inequality_pointwise hfi0 hρ hC42.le hM0 hcη hr hk_ge2 hρs_le_km1
      hlem42 hH_deriv_bound hux (hη0 x) (hη1 x) hgη_le
  have hint_abs_mono := integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ add_nonneg (abs_nonneg _)
      (mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)))
    hint_rhs hbound_ae
  have hint_norm_ibp : IntegrableOn
      (fun x ↦ |W1p.value u x *
        ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
          H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
            gradient (η : E → ℝ) x i))|) Vs volume := by
    refine hint_rhs.mono' ?_ ?_
    · have hmeas_ibp : AEStronglyMeasurable
          (fun x ↦ W1p.value u x *
            ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
              H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
                gradient (η : E → ℝ) x i))) (volume.restrict Vs) := by
        have h1 := ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure
          (Measure.restrict_mono hV_sub_D le_rfl))
        have h2 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
          (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
        have hdH_cont : Continuous (deriv H) :=
          ((contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hH_c2).2.2.continuous
        have h3 := hdH_cont.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h4 := (continuous_piLp_apply i).aestronglyMeasurable.comp_aemeasurable
          (Lp.aestronglyMeasurable (W1p.gradient di)).aemeasurable
        have h5 := hH_c2.continuous.aestronglyMeasurable.comp_aemeasurable
          ((continuous_piLp_apply i).measurable.comp_aemeasurable
            ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
              (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
        have h6 : AEStronglyMeasurable
            (fun x ↦ 2 * (k : ℝ) * (η x) ^ (2 * k - 1) * gradient (η : E → ℝ) x i)
            (volume.restrict Vs) := by
          have hgradη_cont : Continuous (gradient (η : E → ℝ)) := by
            have hfderiv_cont : Continuous (fderiv ℝ (η : E → ℝ)) :=
              ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp
                (η.contDiff.of_le (by decide))).2.2.continuous
            exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hfderiv_cont
          exact ((continuous_const.mul (η.contDiff.pow (2 * k - 1)).continuous).mul
            ((continuous_piLp_apply i).comp hgradη_cont)).aestronglyMeasurable
        exact h1.mul (((h2.mul h3).mul h4).add (h5.mul h6))
      simpa only [Real.norm_eq_abs] using hmeas_ibp.norm
    · filter_upwards [hbound_ae] with x hbx
      rw [Real.norm_eq_abs, abs_abs]
      have hgam_nn : 0 ≤ fi (W1p.gradient u x i) *
          gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k) :=
        mul_nonneg (mul_nonneg (hfi0 _) (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
      have hle1 : |W1p.value u x *
          ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
            H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
              gradient (η : E → ℝ) x i))| ≤ rhs_pt x := by
        linarith [show |W1p.value u x *
            ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
              H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
                gradient (η : E → ℝ) x i))| +
          fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k) ≤
            rhs_pt x from hbx]
      exact hle1
  rw [integral_add hint_norm_ibp hint_gam] at hint_abs_mono
  have hnorm_le : -(∫ x in Vs, W1p.value u x *
        ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
          H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
            gradient (η : E → ℝ) x i))) ≤
      ∫ x in Vs, |W1p.value u x *
        ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
          H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
            gradient (η : E → ℝ) x i))| := by
    calc
      -(∫ x in Vs, W1p.value u x *
          ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
            H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
              gradient (η : E → ℝ) x i)))
        ≤ ‖∫ x in Vs, W1p.value u x *
            ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
              H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
                gradient (η : E → ℝ) x i))‖ :=
          (neg_le_abs _).trans (by rw [Real.norm_eq_abs])
      _ ≤ ∫ x in Vs, ‖W1p.value u x *
            ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
              H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
                gradient (η : E → ℝ) x i))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in Vs, |W1p.value u x *
            ((η x) ^ (2 * k) * deriv H (W1p.gradient u x i) * W1p.gradient di x i +
              H (W1p.gradient u x i) * (2 * (k : ℝ) * (η x) ^ (2 * k - 1) *
                gradient (η : E → ℝ) x i))| := by
          simp_rw [Real.norm_eq_abs]
  have hlhs_decomp : (∫ x in Vs,
        fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) =
      (∫ x in Vs, (W1p.gradient u x i) ^ 2 * fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k)) +
      (∫ x in Vs, fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ γ *
        (η x) ^ (2 * k)) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_) |>.trans
      (integral_add (hint_lhs.mono'
        (by
          have h1 : AEStronglyMeasurable (fun x ↦ (W1p.gradient u x i) ^ 2) (volume.restrict Vs) :=
            (((continuous_piLp_apply i).pow 2).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable).aestronglyMeasurable
          have h2 := hfi_cont.aestronglyMeasurable.comp_aemeasurable
            ((continuous_piLp_apply i).measurable.comp_aemeasurable
              ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
          have h3 : AEStronglyMeasurable (fun x ↦ gammaWeight |W1p.gradient u x i| ^ γ)
              (volume.restrict Vs) :=
            (((contDiff_gammaWeight (m := 0)).continuous.comp continuous_abs).rpow_const
              fun s ↦ Or.inl (gammaWeight_pos |s|).ne').aestronglyMeasurable.comp_aemeasurable
              ((continuous_piLp_apply i).measurable.comp_aemeasurable
                ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure
                  (Measure.restrict_mono hV_sub_D le_rfl)).aemeasurable)
          have h4 : AEStronglyMeasurable (fun x ↦ (η x) ^ (2 * k)) (volume.restrict Vs) :=
            (η.contDiff.pow (2 * k)).continuous.aestronglyMeasurable
          exact ((h1.mul h2).mul h3).mul h4)
        (Eventually.of_forall fun x ↦ by
          have hnn : 0 ≤ (W1p.gradient u x i) ^ 2 * fi (W1p.gradient u x i) *
              gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k) :=
            mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hfi0 _))
              (gammaWeight_rpow_pos _ _).le) (pow_nonneg (hη0 x) _)
          rw [Real.norm_of_nonneg hnn]
          have hsq_le : (W1p.gradient u x i) ^ 2 * gammaWeight |W1p.gradient u x i| ^ γ ≤
              gammaWeight |W1p.gradient u x i| ^ (1 + γ) := by
            calc
              (W1p.gradient u x i) ^ 2 * gammaWeight |W1p.gradient u x i| ^ γ
                ≤ gammaWeight |W1p.gradient u x i| ^ (1 : ℝ) *
                    gammaWeight |W1p.gradient u x i| ^ γ := by
                    rw [Real.rpow_one, gammaWeight_abs]
                    exact mul_le_mul_of_nonneg_right (sq_le_gammaWeight _)
                      (gammaWeight_rpow_pos _ _).le
              _ = gammaWeight |W1p.gradient u x i| ^ (1 + γ) :=
                    (Real.rpow_add (gammaWeight_pos _) 1 γ).symm
          calc
            (W1p.gradient u x i) ^ 2 * fi (W1p.gradient u x i) *
                gammaWeight |W1p.gradient u x i| ^ γ * (η x) ^ (2 * k)
              = fi (W1p.gradient u x i) *
                  ((W1p.gradient u x i) ^ 2 * gammaWeight |W1p.gradient u x i| ^ γ) *
                  (η x) ^ (2 * k) := by ring
            _ ≤ fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) *
                  (η x) ^ (2 * k) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsq_le (hfi0 _)) (pow_nonneg (hη0 x) _))) hint_gam)
    have hgam1 : gammaWeight |W1p.gradient u x i| ^ (1 + γ) =
        ((W1p.gradient u x i) ^ 2 + 1) * gammaWeight |W1p.gradient u x i| ^ γ := by
      have : gammaWeight |W1p.gradient u x i| = (W1p.gradient u x i) ^ 2 + 1 := by
        rw [gammaWeight_abs, gammaWeight_def]; ring
      calc
        gammaWeight |W1p.gradient u x i| ^ (1 + γ)
          = gammaWeight |W1p.gradient u x i| ^ (1 : ℝ) *
              gammaWeight |W1p.gradient u x i| ^ γ := Real.rpow_add (gammaWeight_pos _) 1 γ
        _ = ((W1p.gradient u x i) ^ 2 + 1) * gammaWeight |W1p.gradient u x i| ^ γ := by
              rw [Real.rpow_one, this]
    rw [hgam1]; ring
  have hrhs_eval : (∫ x in Vs, rhs_pt x) =
      (1 / 2 : ℝ) * (∫ x in Vs, fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) +
      (M0 * (1 + 2 * |γ|)) * (∫ x in Vs, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      M0 * (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) +
      C_const * volume.real Vs := by
    have hstep1 := integral_add
      (((hint_lhs.const_mul (1 / 2 : ℝ)).add (hint_I1.const_mul (M0 * (1 + 2 * |γ|)))).add
        (hint_I2.const_mul M0))
      (integrableOn_const (C := C_const) (hs := hV_fin.ne) (hC := eNorm_ne_top))
    have hstep2 := integral_add
      ((hint_lhs.const_mul (1 / 2 : ℝ)).add (hint_I1.const_mul (M0 * (1 + 2 * |γ|))))
      (hint_I2.const_mul M0)
    have hstep3 := integral_add (hint_lhs.const_mul (1 / 2 : ℝ))
      (hint_I1.const_mul (M0 * (1 + 2 * |γ|)))
    have h_rew : (∫ x in Vs, rhs_pt x) =
        ((∫ x in Vs, (1 / 2 : ℝ) * (fi (W1p.gradient u x i) *
            gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))) +
          (∫ x in Vs, (M0 * (1 + 2 * |γ|)) * (|W1p.gradient di x i| *
            gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)))) +
        (∫ x in Vs, M0 * (|W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k))) +
        (∫ _ in Vs, C_const) := by
      refine hstep1.trans ?_
      refine congrArg₂ (· + ·) (hstep2.trans ?_) rfl
      exact congrArg₂ (· + ·) hstep3 rfl
    rw [h_rew, integral_const_mul, integral_const_mul, integral_const_mul, setIntegral_const,
      smul_eq_mul, mul_comm (volume.real Vs) C_const]
  have hI1_nn : 0 ≤ ∫ x in Vs, |W1p.gradient di x i| *
      gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k) :=
    integral_nonneg fun x ↦ by
      have := hfi0 (W1p.gradient u x i)
      have := (gammaWeight_rpow_pos γ |W1p.gradient u x i|).le
      have := pow_nonneg (hη0 x) (2 * k)
      positivity
  have hI2_nn : 0 ≤ ∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
      gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k) :=
    integral_nonneg fun x ↦ by
      have := (gammaWeight_rpow_pos ((1 : ℝ) / 2 + γ) |W1p.gradient u x i|).le
      have := pow_nonneg (hη0 x) (2 * k)
      positivity
  have hmul_I1 := mul_le_mul_of_nonneg_right hC2 hI1_nn
  have hmul_I2 := mul_le_mul_of_nonneg_right hC3 hI2_nn
  have h_all : (∫ x in Vs,
        fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤
      (1 / 2 : ℝ) * (∫ x in Vs, fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) +
      (M0 * (1 + 2 * |γ|)) * (∫ x in Vs, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      M0 * (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) +
      C_const * volume.real Vs := by
    linarith [hibp, hlhs_decomp, hnorm_le, hint_abs_mono, hrhs_eval]
  have h_doubled : (∫ x in Vs,
        fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤
      2 * (C_const * volume.real Vs) +
      2 * (M0 * (1 + 2 * |γ|)) * (∫ x in Vs, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      2 * M0 * (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) := by
    linarith
  have h_goal_expanded : (∫ x in Vs,
        fi (W1p.gradient u x i) * gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k)) ≤
      C + C * (∫ x in Vs, |W1p.gradient di x i| *
        gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
      C * (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
        gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) := by
    linarith
  calc
    (∫ x in Vs, fi (W1p.gradient u x i) *
        gammaWeight |W1p.gradient u x i| ^ (1 + γ) * (η x) ^ (2 * k))
      ≤ C + C * (∫ x in Vs, |W1p.gradient di x i| *
          gammaWeight |W1p.gradient u x i| ^ γ * fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
        C * (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
          gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k)) :=
          h_goal_expanded
    _ = C * (1 +
          (∫ x in Vs, |W1p.gradient di x i| * gammaWeight |W1p.gradient u x i| ^ γ *
            fi (W1p.gradient u x i) * (η x) ^ (2 * k)) +
          (∫ x in Vs, |W1p.gradient di x i| * |deriv fi (W1p.gradient u x i)| *
            gammaWeight |W1p.gradient u x i| ^ ((1 : ℝ) / 2 + γ) * (η x) ^ (2 * k))) := by
          ring

end Proposition41

end Papers.arxiv_2301_01072
