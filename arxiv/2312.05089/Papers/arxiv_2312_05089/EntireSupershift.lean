module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.AlmostRegularSampling

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Translation-Commuting Supershift for Restrictions of Entire Functions

Formalizes Section 2, Theorem 2.4 and Example 2.5
of F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift with irregular
sampling* (`arXiv:2312.05089`):

1. **Exponential-type convergence implies $({\rm TCSP})_{\mathbb{C}}$ for entire restrictions**:
   `entire_restriction_hasTCSP` (Theorem 2.4), proving via Taylor expansion and Cauchy estimates
   that whenever $z \mapsto \sum_{\nu} C_{H,\nu}(n+1, a) e^{i h_{n+1,\nu} z}$ converges to
   $z \mapsto e^{i a z}$ in $\mathrm{Exp}(\mathbb{C})$ locally uniformly in $a \in \mathbb{R}$,
   the restriction $\psi = F|_{\mathbb{R}}$ of any entire function $F$ satisfies
   $({\rm TCSP})_{\mathbb{C}}$ on $\mathbb{R}$.
2. **Regular and almost regular examples**:
   `entire_restriction_regular_hasTCSP` and `entire_restriction_almostRegular_hasTCSP`
   (Example 2.5).

## Main declarations

* `iteratedDeriv_exp_mul`: iterated derivative of $w \mapsto e^{c w}$.
* `isSuperoscillating_of_tendstoUniformlyInExpC`: locally uniform $\mathrm{Exp}(\mathbb{C})$
  convergence to $e^{i a z}$ implies superoscillation on $\mathbb{R}$.
* `entire_restriction_hasTCSP`: Theorem 2.4.
* `entire_restriction_regular_hasTCSP`, `entire_restriction_almostRegular_hasTCSP`:
  Example 2.5.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2, Theorem 2.4 — `entire_restriction_hasTCSP`.
* Section 2, Example 2.5 — `entire_restriction_regular_hasTCSP`,
  `entire_restriction_almostRegular_hasTCSP`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2312_05089

/-- Iterated complex derivative of $w \mapsto \exp(c w)$. -/
theorem iteratedDeriv_exp_mul (c : ℂ) (κ : ℕ) (z : ℂ) :
    iteratedDeriv κ (fun w : ℂ ↦ Complex.exp (c * w)) z = c ^ κ * Complex.exp (c * z) := by
  induction κ generalizing z with
  | zero => simp
  | succ κ ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun w : ℂ ↦ Complex.exp (c * w)) =
        fun w : ℂ ↦ c * Complex.exp (c * w) := by
      ext w
      have hl : HasDerivAt (fun u : ℂ ↦ c * u) c w := by
        simpa using (hasDerivAt_id w).const_mul c
      simpa [mul_comm] using hl.cexp.deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih]
    ring

/-- Locally uniform convergence in $\mathrm{Exp}(\mathbb{C})$ of an $(\mathbb{R}, H)$-sequence
$T_{H,n+1}[a](z)$ to $e^{i a z}$ implies superoscillation on $U = \mathbb{R}$ with
$g(a) = a$ and $C(a) = 1$. -/
theorem isSuperoscillating_of_tendstoUniformlyInExpC {H : FreqArray}
    {coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ} (hH : IsParamTrigSeq univ H coeff)
    (hexp : ∀ KR : Set ℝ, IsCompact KR →
      TendstoUniformlyInExpC
        (fun n (a : KR) (z : ℂ) ↦
          ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z))
        (fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z))) :
    IsSuperoscillating univ univ H coeff := by
  refine ⟨hH, isOpen_univ, univ_nonempty, fun a ↦ (a : ℂ), fun _ ↦ (1 : ℝ),
    Complex.continuous_ofReal.continuousOn, continuous_const.continuousOn, ?_, ?_, ?_⟩
  · have hV : {a ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(a : ℂ)‖} = {a : ℝ | 1 < |a|} := by
      ext a
      simp [Real.norm_eq_abs]
    rw [hV]
    exact isOpen_lt continuous_const continuous_abs
  · refine ⟨2, mem_univ _, one_ne_zero, ?_⟩
    simp
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_univ.prod isOpen_univ)]
    intro K _ hK
    have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
    have hK₂ : IsCompact ((fun p : ℝ × ℝ ↦ (p.2 : ℂ)) '' K) :=
      hK.image (Complex.continuous_ofReal.comp continuous_snd)
    have hunif := (hexp (Prod.fst '' K) hK₁).2.2 _ hK₂
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro δ hδ
    filter_upwards [hunif δ hδ] with n hn p hp
    have hmem : (⟨p.1, mem_image_of_mem Prod.fst hp⟩, (p.2 : ℂ)) ∈
        (univ : Set (Prod.fst '' K)) ×ˢ ((fun q : ℝ × ℝ ↦ (q.2 : ℂ)) '' K) :=
      ⟨mem_univ _, mem_image_of_mem _ hp⟩
    have hspec := hn _ hmem
    have hsum_eq : genTrigPoly H coeff n p.1 p.2 =
        ∑ ν : Fin (H.deg n + 1),
          coeff n ν p.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * (p.2 : ℂ)) := by
      rw [genTrigPoly_def]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [mul_right_comm Complex.I (p.2 : ℂ) (H.freq n ν : ℂ)]
    simpa only [hsum_eq, Complex.ofReal_one, one_mul] using hspec

/-- If an $(\mathbb{R}, H)$-sequence of generalized trigonometric polynomials satisfies
$T_{H, n+1}[a](z) \to e^{i a z}$ in $\mathrm{Exp}(\mathbb{C})$ locally uniformly in
$a \in \mathbb{R}$, then the restriction $\psi = F|_{\mathbb{R}}$ of any entire function $F$
satisfies $({\rm TCSP})_{\mathbb{C}}$ on $\mathbb{R}$. -/
theorem entire_restriction_hasTCSP {H : FreqArray}
    {coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ} (hH : IsParamTrigSeq univ H coeff)
    (hexp : ∀ KR : Set ℝ, IsCompact KR →
      TendstoUniformlyInExpC
        (fun n (a : KR) (z : ℂ) ↦
          ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z))
        (fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    HasTranslationCommutingSupershiftProperty univ H coeff (fun a : ℝ ↦ F a) := by
  refine ⟨isOpen_univ, ordConnected_univ, subset_univ _,
    (hF.continuous.comp Complex.continuous_ofReal).continuousOn,
    ⟨univ, isSuperoscillating_of_tendstoUniformlyInExpC hH hexp⟩, ?_⟩
  intro K _ hK
  let K₁ : Set ℝ := Prod.fst '' K
  let K₂ : Set ℝ := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  obtain ⟨_, ⟨A, hA, B, hB, hgrowth⟩, hunif⟩ := hexp K₁ hK₁
  obtain ⟨M₂₀, hM₂₀⟩ := isBounded_iff_forall_norm_le.mp hK₂.isBounded
  let M₂ : ℝ := max M₂₀ 1
  have hM₂_ge1 : 1 ≤ M₂ := le_max_right M₂₀ 1
  have ha'_le : ∀ a' ∈ K₂, |a'| ≤ M₂ := fun a' ha' ↦ by
    have h := (hM₂₀ a' ha').trans (le_max_left M₂₀ 1)
    rwa [Real.norm_eq_abs] at h
  let RB : ℝ := 2 * Real.exp B
  have hRB_pos : 0 < RB := by positivity
  obtain ⟨MF₀, hMF₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : ℂ) (M₂ + RB)).image hF.continuous).isBounded
  let MF : ℝ := max MF₀ 1
  have hMF_pos : 0 < MF := lt_of_lt_of_le zero_lt_one (le_max_right MF₀ 1)
  have hF_ball : ∀ w ∈ closedBall (0 : ℂ) (M₂ + RB), ‖F w‖ ≤ MF := fun w hw ↦
    (hMF₀ (F w) ⟨w, hw, rfl⟩).trans (le_max_left MF₀ 1)
  let Φ : ℕ → K₁ → ℂ → ℂ := fun n a z ↦
    ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z)
  let PhiInf : K₁ → ℂ → ℂ := fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)
  have hΦ_diff : ∀ n (a : K₁), Differentiable ℂ (Φ n a) := fun n a ↦
    Differentiable.fun_sum fun ν _ ↦ by fun_prop
  have hPhiInf_diff : ∀ (a : K₁), Differentiable ℂ (PhiInf a) := fun a ↦ by
    dsimp only [PhiInf]
    fun_prop
  have hΦ_deriv : ∀ n (a : K₁) (κ : ℕ),
      iteratedDeriv κ (Φ n a) 0 =
        ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * (Complex.I * (H.freq n ν : ℂ)) ^ κ := by
    intro n a κ
    dsimp [Φ]
    rw [iteratedDeriv_fun_sum]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul]
      simp
    · intro ν _
      fun_prop
  have hPhiInf_deriv : ∀ (a : K₁) (κ : ℕ),
      iteratedDeriv κ (PhiInf a) 0 = (Complex.I * (a.1 : ℂ)) ^ κ := by
    intro a κ
    dsimp [PhiInf]
    rw [iteratedDeriv_exp_mul]
    simp
  have hF_deriv_bound : ∀ a' ∈ K₂, ∀ κ : ℕ,
      ‖iteratedDeriv κ F (a' : ℂ)‖ ≤ (κ ! : ℝ) * MF / RB ^ κ := by
    intro a' ha' κ
    have hsp : ∀ z ∈ sphere (a' : ℂ) RB, ‖F z‖ ≤ MF := by
      intro z hz
      rw [mem_sphere_iff_norm] at hz
      apply hF_ball
      rw [mem_closedBall, dist_zero_right]
      calc
        ‖z‖ = ‖(z - (a' : ℂ)) + (a' : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (a' : ℂ)‖ + ‖(a' : ℂ)‖ := norm_add_le _ _
        _ ≤ RB + M₂ := by
          rw [hz, Complex.norm_real, Real.norm_eq_abs]
          linarith [ha'_le a' ha']
        _ = M₂ + RB := add_comm _ _
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
      hRB_pos hF.diffContOnCl hsp
  have hfac_le_pow : ∀ κ : ℕ, (κ ! : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) ^ κ := by
    intro κ
    exact_mod_cast (Nat.factorial_le_pow κ).trans (Nat.pow_le_pow_left (Nat.le_succ κ) κ)
  have hΦ_deriv_bound : ∀ n (a : K₁) (κ : ℕ),
      ‖iteratedDeriv κ (Φ n a) 0‖ ≤ (A * Real.exp B) * (Real.exp B) ^ κ := by
    intro n a κ
    let rκ : ℝ := ((κ + 1 : ℕ) : ℝ)
    have hrκ_pos : 0 < rκ := by positivity
    have hsp : ∀ z ∈ sphere (0 : ℂ) rκ, ‖Φ n a z‖ ≤ (A * Real.exp B) * (Real.exp B) ^ κ := by
      intro z hz
      rw [mem_sphere_iff_norm, sub_zero] at hz
      calc
        ‖Φ n a z‖ ≤ A * Real.exp (B * ‖z‖) := hgrowth n a z
        _ = A * Real.exp (B * (1 + (κ : ℝ))) := by
              rw [hz]
              dsimp [rκ]
              push_cast
              ring_nf
        _ = (A * Real.exp B) * (Real.exp B) ^ κ := by
              rw [mul_add, mul_one, Real.exp_add, mul_comm B (κ : ℝ), Real.exp_nat_mul]
              ring
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
      hrκ_pos (hΦ_diff n a).diffContOnCl hsp
    calc
      ‖iteratedDeriv κ (Φ n a) 0‖
          ≤ (κ ! : ℝ) * ((A * Real.exp B) * (Real.exp B) ^ κ) / rκ ^ κ := hcauchy
      _ = ((κ ! : ℝ) / rκ ^ κ) * ((A * Real.exp B) * (Real.exp B) ^ κ) := by ring
      _ ≤ 1 * ((A * Real.exp B) * (Real.exp B) ^ κ) := by
          gcongr
          rw [div_le_one (by positivity)]
          exact hfac_le_pow κ
      _ = (A * Real.exp B) * (Real.exp B) ^ κ := one_mul _
  have hPhiInf_deriv_bound : ∀ (a : K₁) (κ : ℕ),
      ‖iteratedDeriv κ (PhiInf a) 0‖ ≤ (A * Real.exp B) * (Real.exp B) ^ κ := by
    intro a κ
    let rκ : ℝ := ((κ + 1 : ℕ) : ℝ)
    have hrκ_pos : 0 < rκ := by positivity
    have hsp : ∀ z ∈ sphere (0 : ℂ) rκ,
        ‖PhiInf a z‖ ≤ (A * Real.exp B) * (Real.exp B) ^ κ := by
      intro z hz
      have hz_mem : z ∈ sphere (0 : ℂ) rκ := hz
      rw [mem_sphere_iff_norm, sub_zero] at hz
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (hunif (sphere (0 : ℂ) rκ) (isCompact_sphere 0 rκ)) δ hδ
      obtain ⟨n, hn⟩ := hu.exists
      have hdist := hn (a, z) ⟨mem_univ a, hz_mem⟩
      rw [dist_eq_norm] at hdist
      have hg : ‖Φ n a z‖ ≤ (A * Real.exp B) * (Real.exp B) ^ κ := by
        calc
          ‖Φ n a z‖ ≤ A * Real.exp (B * ‖z‖) := hgrowth n a z
          _ = A * Real.exp (B * (1 + (κ : ℝ))) := by
                rw [hz]
                dsimp [rκ]
                push_cast
                ring_nf
          _ = (A * Real.exp B) * (Real.exp B) ^ κ := by
                rw [mul_add, mul_one, Real.exp_add, mul_comm B (κ : ℝ), Real.exp_nat_mul]
                ring
      calc
        ‖PhiInf a z‖ ≤ ‖Φ n a z‖ + ‖PhiInf a z - Φ n a z‖ := by
          simpa [sub_eq_add_neg] using norm_add_le (Φ n a z) (PhiInf a z - Φ n a z)
        _ ≤ (A * Real.exp B) * (Real.exp B) ^ κ + δ := add_le_add hg hdist.le
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
      hrκ_pos (hPhiInf_diff a).diffContOnCl hsp
    calc
      ‖iteratedDeriv κ (PhiInf a) 0‖
          ≤ (κ ! : ℝ) * ((A * Real.exp B) * (Real.exp B) ^ κ) / rκ ^ κ := hcauchy
      _ = ((κ ! : ℝ) / rκ ^ κ) * ((A * Real.exp B) * (Real.exp B) ^ κ) := by ring
      _ ≤ 1 * ((A * Real.exp B) * (Real.exp B) ^ κ) := by
          gcongr
          rw [div_le_one (by positivity)]
          exact hfac_le_pow κ
      _ = (A * Real.exp B) * (Real.exp B) ^ κ := one_mul _
  let C₀ : ℝ := MF * (A * Real.exp B)
  have hC₀_pos : 0 < C₀ := mul_pos hMF_pos (mul_pos hA (Real.exp_pos B))
  have hterm_n_bound : ∀ n (a : K₁) {a' : ℝ} (ha' : a' ∈ K₂) (κ : ℕ),
      ‖(κ ! : ℂ)⁻¹ * iteratedDeriv κ F (a' : ℂ) * (Complex.I ^ κ)⁻¹ *
        iteratedDeriv κ (Φ n a) 0‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ := by
    intro n a a' ha' κ
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_I, one_pow, inv_one, mul_one]
    have h1 := hF_deriv_bound a' ha' κ
    have h2 := hΦ_deriv_bound n a κ
    have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
    have hexp_ne : Real.exp B ≠ 0 := Real.exp_ne_zero B
    calc
      (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (a' : ℂ)‖ * ‖iteratedDeriv κ (Φ n a) 0‖
          ≤ ((κ ! : ℝ)⁻¹ * ((κ ! : ℝ) * MF / RB ^ κ)) *
              ((A * Real.exp B) * (Real.exp B) ^ κ) := by gcongr
      _ = C₀ * (1 / 2 : ℝ) ^ κ := by
          dsimp [C₀, RB]
          rw [mul_pow, one_div, inv_pow]
          field_simp [ne_of_gt hfac_pos, hexp_ne]
  have hterm_inf_bound : ∀ (a : K₁) {a' : ℝ} (ha' : a' ∈ K₂) (κ : ℕ),
      ‖(κ ! : ℂ)⁻¹ * iteratedDeriv κ F (a' : ℂ) * (Complex.I ^ κ)⁻¹ *
        iteratedDeriv κ (PhiInf a) 0‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ := by
    intro a a' ha' κ
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_I, one_pow, inv_one, mul_one]
    have h1 := hF_deriv_bound a' ha' κ
    have h2 := hPhiInf_deriv_bound a κ
    have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
    have hexp_ne : Real.exp B ≠ 0 := Real.exp_ne_zero B
    calc
      (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (a' : ℂ)‖ * ‖iteratedDeriv κ (PhiInf a) 0‖
          ≤ ((κ ! : ℝ)⁻¹ * ((κ ! : ℝ) * MF / RB ^ κ)) *
              ((A * Real.exp B) * (Real.exp B) ^ κ) := by gcongr
      _ = C₀ * (1 / 2 : ℝ) ^ κ := by
          dsimp [C₀, RB]
          rw [mul_pow, one_div, inv_pow]
          field_simp [ne_of_gt hfac_pos, hexp_ne]
  have htaylor_summable : ∀ (a' : ℂ) (w : ℂ),
      Summable (fun κ : ℕ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * w ^ κ) := by
    intro a' w
    let r : ℝ≥0 := ⟨‖w‖ + 1, by positivity⟩
    have hr : (0 : ℝ≥0) < r := by
      change (0 : ℝ) < ‖w‖ + 1
      positivity
    obtain ⟨M_w, hM_w⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_sphere a' r).image hF.continuous).isBounded
    let Mw : ℝ := max M_w 1
    have hMw_nn : 0 ≤ Mw := zero_le_one.trans (le_max_right M_w 1)
    have hsp : ∀ z ∈ sphere a' r, ‖F z‖ ≤ Mw := fun z hz ↦
      (hM_w (F z) ⟨z, hz, rfl⟩).trans (le_max_left M_w 1)
    refine Summable.of_norm_bounded (g := fun κ : ℕ ↦ Mw * (‖w‖ / (r : ℝ)) ^ κ) ?_ ?_
    · refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left Mw
      change ‖w‖ / (‖w‖ + 1) < 1
      rw [div_lt_one (by positivity)]
      linarith
    · intro κ
      have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ hr hF.diffContOnCl hsp
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
      calc
        (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F a'‖ * ‖w‖ ^ κ
            ≤ (κ ! : ℝ)⁻¹ * ((κ ! : ℝ) * Mw / (r : ℝ) ^ κ) * ‖w‖ ^ κ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hfac_pos.le))
                (pow_nonneg (norm_nonneg w) κ)
        _ = Mw * (‖w‖ / (r : ℝ)) ^ κ := by
            rw [div_pow]
            field_simp [ne_of_gt hfac_pos]
  have hsum_n : ∀ n (a : K₁) (a' : ℂ),
      (∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * F (a' + (H.freq n ν : ℂ))) =
        ∑' κ : ℕ, (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * (Complex.I ^ κ)⁻¹ *
          iteratedDeriv κ (Φ n a) 0 := by
    intro n a a'
    have hterm_hasSum : ∀ ν : Fin (H.deg n + 1),
        HasSum (fun κ : ℕ ↦
          coeff n ν a.1 * ((κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * (H.freq n ν : ℂ) ^ κ))
          (coeff n ν a.1 * F (a' + (H.freq n ν : ℂ))) := by
      intro ν
      have ht := (htaylor_summable a' (H.freq n ν : ℂ)).hasSum
      have heq := Complex.taylorSeries_eq_of_entire' hF (c := a') (z := a' + (H.freq n ν : ℂ))
      rw [add_sub_cancel_left] at heq
      rw [heq] at ht
      exact ht.mul_left (coeff n ν a.1)
    have htot := hasSum_sum fun ν (_ : ν ∈ Finset.univ) ↦ hterm_hasSum ν
    rw [← htot.tsum_eq]
    refine tsum_congr fun κ ↦ ?_
    rw [hΦ_deriv n a κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hI_pow_ne : Complex.I ^ κ ≠ 0 := pow_ne_zero κ Complex.I_ne_zero
    rw [mul_pow]
    field_simp [hI_pow_ne]
  have hsum_inf : ∀ (a : K₁) (a' : ℂ),
      F ((a.1 : ℂ) + a') =
        ∑' κ : ℕ, (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * (Complex.I ^ κ)⁻¹ *
          iteratedDeriv κ (PhiInf a) 0 := by
    intro a a'
    have heq := Complex.taylorSeries_eq_of_entire' hF (c := a') (z := a' + (a.1 : ℂ))
    rw [add_sub_cancel_left, add_comm] at heq
    rw [← heq]
    refine tsum_congr fun κ ↦ ?_
    rw [hPhiInf_deriv a κ, mul_pow]
    have hI_pow_ne : Complex.I ^ κ ≠ 0 := pow_ne_zero κ Complex.I_ne_zero
    field_simp [hI_pow_ne]
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hgeom : Tendsto (fun N₀ : ℕ ↦ 4 * C₀ * (1 / 2 : ℝ) ^ N₀) atTop (nhds 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * C₀))
  obtain ⟨N₀, hN₀⟩ := Eventually.exists ((tendsto_order.mp hgeom).2 (δ / 2) (half_pos hδ))
  have hunif_sphere := Metric.tendstoUniformlyOn_iff.mp
    (hunif (sphere (0 : ℂ) 1) (isCompact_sphere 0 1))
  let denom : ℝ := (N₀ + 1 : ℝ) * ((N₀ ! : ℝ) * (MF + 1))
  have hdenom_pos : 0 < denom := by positivity
  filter_upwards [hunif_sphere (δ / (2 * denom)) (by positivity)] with n hn p hp
  rw [dist_eq_norm]
  simp_rw [smul_eq_mul]
  let a : K₁ := ⟨p.1, mem_image_of_mem Prod.fst hp⟩
  have ha' : p.2 ∈ K₂ := mem_image_of_mem Prod.snd hp
  have hcoerc : (∑ ν : Fin (H.deg n + 1), coeff n ν p.1 * F ((p.2 + H.freq n ν : ℝ) : ℂ)) =
      ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * F ((p.2 : ℂ) + (H.freq n ν : ℂ)) := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Complex.ofReal_add]
  rw [Complex.ofReal_add, hcoerc, hsum_n n a (p.2 : ℂ), hsum_inf a (p.2 : ℂ)]
  let gn : ℕ → ℂ := fun κ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
    iteratedDeriv κ (Φ n a) 0
  let ginf : ℕ → ℂ := fun κ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
    iteratedDeriv κ (PhiInf a) 0
  have hsumm_n : Summable gn := Summable.of_norm_bounded
    ((summable_geometric_two).mul_left C₀) (hterm_n_bound n a ha')
  have hsumm_inf : Summable ginf := Summable.of_norm_bounded
    ((summable_geometric_two).mul_left C₀) (hterm_inf_bound a ha')
  rw [← hsumm_n.sum_add_tsum_nat_add N₀, ← hsumm_inf.sum_add_tsum_nat_add N₀]
  have htail_n : ‖∑' m : ℕ, gn (m + N₀)‖ ≤ 2 * C₀ * (1 / 2 : ℝ) ^ N₀ := by
    calc
      ‖∑' m : ℕ, gn (m + N₀)‖ ≤ ∑' m : ℕ, ‖gn (m + N₀)‖ :=
        norm_tsum_le_tsum_norm (hsumm_n.norm.comp_injective (add_left_injective N₀))
      _ ≤ ∑' m : ℕ, (C₀ * (1 / 2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ m := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_)
          (hsumm_n.norm.comp_injective (add_left_injective N₀))
          ((summable_geometric_two).mul_left _)
        calc
          ‖gn (m + N₀)‖ ≤ C₀ * (1 / 2 : ℝ) ^ (m + N₀) := hterm_n_bound n a ha' (m + N₀)
          _ = (C₀ * (1 / 2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ m := by rw [pow_add]; ring
      _ = 2 * C₀ * (1 / 2 : ℝ) ^ N₀ := by
        rw [tsum_mul_left, tsum_geometric_two]
        ring
  have htail_inf : ‖∑' m : ℕ, ginf (m + N₀)‖ ≤ 2 * C₀ * (1 / 2 : ℝ) ^ N₀ := by
    calc
      ‖∑' m : ℕ, ginf (m + N₀)‖ ≤ ∑' m : ℕ, ‖ginf (m + N₀)‖ :=
        norm_tsum_le_tsum_norm (hsumm_inf.norm.comp_injective (add_left_injective N₀))
      _ ≤ ∑' m : ℕ, (C₀ * (1 / 2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ m := by
        refine Summable.tsum_le_tsum (fun m ↦ ?_)
          (hsumm_inf.norm.comp_injective (add_left_injective N₀))
          ((summable_geometric_two).mul_left _)
        calc
          ‖ginf (m + N₀)‖ ≤ C₀ * (1 / 2 : ℝ) ^ (m + N₀) := hterm_inf_bound a ha' (m + N₀)
          _ = (C₀ * (1 / 2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ m := by rw [pow_add]; ring
      _ = 2 * C₀ * (1 / 2 : ℝ) ^ N₀ := by
        rw [tsum_mul_left, tsum_geometric_two]
        ring
  have hhead : ‖∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ‖ < δ / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ κ ∈ Finset.range N₀, (gn κ - ginf κ)‖
          ≤ ∑ κ ∈ Finset.range N₀, ‖gn κ - ginf κ‖ := norm_sum_le _ _
      _ ≤ ∑ _κ ∈ Finset.range N₀, ((N₀ ! : ℝ) * (MF + 1)) * (δ / (2 * denom)) := by
          refine Finset.sum_le_sum fun κ hκ ↦ ?_
          have hκ_le : κ ≤ N₀ := Nat.le_of_lt (Finset.mem_range.mp hκ)
          have hsub_term : gn κ - ginf κ =
              (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
                iteratedDeriv κ (fun z ↦ Φ n a z - PhiInf a z) 0 := by
            dsimp [gn, ginf]
            change (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
                iteratedDeriv κ (Φ n a) 0 -
              (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
                iteratedDeriv κ (PhiInf a) 0 =
              (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (p.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
                iteratedDeriv κ (Φ n a - PhiInf a) 0
            rw [iteratedDeriv_sub ((hΦ_diff n a).contDiff.contDiffAt)
              ((hPhiInf_diff a).contDiff.contDiffAt)]
            ring
          rw [hsub_term, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
            Complex.norm_natCast, Complex.norm_I, one_pow, inv_one, mul_one]
          have hsp_diff : ∀ z ∈ sphere (0 : ℂ) 1, ‖Φ n a z - PhiInf a z‖ ≤ δ / (2 * denom) := by
            intro z hz
            have hspec := hn (a, z) ⟨mem_univ a, hz⟩
            rw [dist_eq_norm, norm_sub_rev] at hspec
            exact hspec.le
          have hcauchy_diff := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
            zero_lt_one ((hΦ_diff n a).sub (hPhiInf_diff a)).diffContOnCl hsp_diff
          have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
          have hF_le : (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (p.2 : ℂ)‖ ≤ MF + 1 := by
            calc
              (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (p.2 : ℂ)‖
                  ≤ (κ ! : ℝ)⁻¹ * ((κ ! : ℝ) * MF / RB ^ κ) := by
                    gcongr
                    exact hF_deriv_bound p.2 ha' κ
              _ = MF / RB ^ κ := by field_simp [ne_of_gt hfac_pos]
              _ ≤ MF / 1 := by
                    gcongr
                    refine one_le_pow₀ ?_
                    dsimp [RB]
                    linarith [Real.one_le_exp hB.le]
              _ ≤ MF + 1 := by linarith
          have hΦ_diff_le :
              ‖iteratedDeriv κ (fun z ↦ Φ n a z - PhiInf a z) 0‖ ≤
                (N₀ ! : ℝ) * (δ / (2 * denom)) := by
            have hfac_le : (κ ! : ℝ) ≤ (N₀ ! : ℝ) :=
              Nat.cast_le.mpr (Nat.factorial_le hκ_le)
            calc
              ‖iteratedDeriv κ (fun z ↦ Φ n a z - PhiInf a z) 0‖
                  ≤ (κ ! : ℝ) * (δ / (2 * denom)) / (1 : ℝ) ^ κ := hcauchy_diff
              _ = (κ ! : ℝ) * (δ / (2 * denom)) := by rw [one_pow, div_one]
              _ ≤ (N₀ ! : ℝ) * (δ / (2 * denom)) := by gcongr
          calc
            (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (p.2 : ℂ)‖ *
                ‖iteratedDeriv κ (fun z ↦ Φ n a z - PhiInf a z) 0‖
                ≤ (MF + 1) * ((N₀ ! : ℝ) * (δ / (2 * denom))) :=
                  mul_le_mul hF_le hΦ_diff_le (norm_nonneg _) (by positivity)
            _ = ((N₀ ! : ℝ) * (MF + 1)) * (δ / (2 * denom)) := by ring
      _ = (N₀ : ℝ) * (((N₀ ! : ℝ) * (MF + 1)) * (δ / (2 * denom))) := by simp
      _ < δ / 2 := by
          dsimp [denom]
          rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
          have hpos_prod : 0 < ((N₀ ! : ℝ) * (MF + 1)) * δ := mul_pos (by positivity) hδ
          have hlt1 : (N₀ : ℝ) * (((N₀ ! : ℝ) * (MF + 1)) * δ) <
              ((N₀ : ℝ) + 1) * (((N₀ ! : ℝ) * (MF + 1)) * δ) := by
            nlinarith
          linarith
  have hsplit_sum :
      ((∑ κ ∈ Finset.range N₀, gn κ) + ∑' m : ℕ, gn (m + N₀)) -
        ((∑ κ ∈ Finset.range N₀, ginf κ) + ∑' m : ℕ, ginf (m + N₀)) =
      (∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ) +
        ((∑' m : ℕ, gn (m + N₀)) - ∑' m : ℕ, ginf (m + N₀)) := by
    ring
  rw [norm_sub_rev, hsplit_sum]
  calc
    ‖(∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ) +
        ((∑' m : ℕ, gn (m + N₀)) - ∑' m : ℕ, ginf (m + N₀))‖
        ≤ ‖∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ‖ +
            (‖∑' m : ℕ, gn (m + N₀)‖ + ‖∑' m : ℕ, ginf (m + N₀)‖) := by
          exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < δ / 2 + (2 * C₀ * (1 / 2 : ℝ) ^ N₀ + 2 * C₀ * (1 / 2 : ℝ) ^ N₀) :=
          add_lt_add_of_lt_of_le hhead (add_le_add htail_n htail_inf)
    _ < δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

/-- Closed-form binomial power identity for regular trigonometric polynomials at complex $z$. -/
private theorem regularTrigPoly_eq_complex_mul_pow (ε : ℕ → ℝ) (n : ℕ) (a : ℝ) (z : ℂ) :
    (∑ ν : Fin (n + 2),
      regularCoeff n ν a * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z)) =
    Complex.exp (-(Complex.I * (ε n : ℂ) * z)) *
      (Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ)) +
        Complex.I * (a : ℂ) *
          Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ))) ^ (n + 1) := by
  set N : ℕ := n + 1
  set w : ℂ := z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hbin := add_pow
    ((((1 - a) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w))
    ((((1 + a) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w)) (n + 1)
  have hbase :
      (((1 - a) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w) +
        (((1 + a) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w) =
      Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w := by
    rw [show -Complex.I * w = (-w) * Complex.I by ring,
      show Complex.I * w = w * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hbase] at hbin
  rw [hbin, Finset.mul_sum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_lt : ν < n + 2 := Finset.mem_range.mp hν
  have hν_le : ν ≤ n + 1 := Nat.le_of_lt_succ hν_lt
  simp only [dite_eq_left, hν_lt, regularCoeff_def, mul_pow, ← Complex.exp_nat_mul]
  have hexp_eq :
      -(Complex.I * (ε n : ℂ) * z) +
        ((ν : ℂ) * (-Complex.I * w) + (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w))) =
      Complex.I * (regularFreq ε n ⟨ν, hν_lt⟩ : ℂ) * z := by
    rw [regularFreq_def, Nat.cast_sub hν_le]
    dsimp [w, N]
    push_cast
    field_simp [hN_ne]
    ring
  calc
    regularCoeff n ⟨ν, hν_lt⟩ a *
        Complex.exp (Complex.I * (regularFreq ε n ⟨ν, hν_lt⟩ : ℂ) * z)
      = ((Nat.choose (n + 1) ν : ℝ) : ℂ) * (((1 + a) / 2 : ℝ) : ℂ) ^ (n + 1 - ν) *
          (((1 - a) / 2 : ℝ) : ℂ) ^ ν *
          (Complex.exp (-(Complex.I * (ε n : ℂ) * z)) *
            (Complex.exp ((ν : ℂ) * (-Complex.I * w)) *
              Complex.exp (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w)))) := by
        rw [regularCoeff_def, ← hexp_eq, Complex.exp_add, Complex.exp_add]
    _ = Complex.exp (-(Complex.I * (ε n : ℂ) * z)) *
          ((((1 - a) / 2 : ℝ) : ℂ) ^ ν * Complex.exp ((ν : ℂ) * (-Complex.I * w)) *
            ((((1 + a) / 2 : ℝ) : ℂ) ^ (n + 1 - ν) *
              Complex.exp (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w))) *
            ((n + 1).choose ν : ℂ)) := by
        push_cast
        ring

/-- Uniform convergence on compact sets in $\mathbb{C}$ for regular superoscillating sequences. -/
private theorem regularTrigPoly_tendstoUniformlyOn {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε)
    {KR : Set ℝ} (hKR : IsCompact KR) {KC : Set ℂ} (hKC : IsCompact KC) :
    TendstoUniformlyOn
      (fun n (q : KR × KC) ↦
        ∑ ν : Fin (n + 2),
          regularCoeff n ν q.1.1 * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * q.2.1))
      (fun q ↦ Complex.exp (Complex.I * (q.1.1 : ℂ) * q.2.1)) atTop (univ ×ˢ univ) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hKR.isBounded
  let Ma : ℝ := max M₀ 1
  have hMa_ge1 : 1 ≤ Ma := le_max_right M₀ 1
  have ha_le : ∀ a : KR, |a.1| ≤ Ma := fun a ↦ by
    have h := (hM₀ a.1 a.2).trans (le_max_left M₀ 1)
    rwa [Real.norm_eq_abs] at h
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hKC.isBounded
  let Mz : ℝ := max M₁ 1
  have hMz_ge1 : 1 ≤ Mz := le_max_right M₁ 1
  have hz_le : ∀ z : KC, ‖z.1‖ ≤ Mz := fun z ↦ (hM₁ z.1 z.2).trans (le_max_left M₁ 1)
  let B : ℝ := Real.exp ((Ma + 1) * Mz)
  let C₂ : ℝ := Real.cosh Mz + Ma * Real.cosh Mz + Ma ^ 2 * Real.exp (Ma * Mz)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have h_eps : ∀ᶠ n in atTop, Real.exp ((Ma + 1) * Mz) * ((Ma + 1) * Mz) * ε n < δ / 2 := by
    have ht := hε.2.const_mul (Real.exp ((Ma + 1) * Mz) * ((Ma + 1) * Mz))
    rw [mul_zero] at ht
    exact (tendsto_order.mp ht).2 (δ / 2) (half_pos hδ)
  have h_inv : ∀ᶠ n in atTop,
      Real.exp Mz * B * C₂ * Mz ^ 2 / ((n + 1 : ℕ) : ℝ) < δ / 2 := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact (tendsto_order.mp (tendsto_const_nhds.div_atTop ht)).2 (δ / 2) (half_pos hδ)
  filter_upwards [h_eps, h_inv] with n hn_eps hn_inv ⟨a, z⟩ _
  rw [dist_eq_norm, norm_sub_rev, regularTrigPoly_eq_complex_mul_pow]
  dsimp only
  have ha := ha_le a
  have hz := hz_le z
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1m_nn : 0 ≤ 1 - ε n := sub_nonneg.mpr (hε.1 n).2.le
  have h1m_le : 1 - ε n ≤ 1 := by linarith [(hε.1 n).1]
  set w : ℂ := z.1 * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)
  have hw_norm : ‖w‖ ≤ Mz / (N : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg h1m_nn]
    gcongr
    calc
      ‖z.1‖ * (1 - ε n) ≤ Mz * 1 := mul_le_mul hz h1m_le h1m_nn (zero_le_one.trans hMz_ge1)
      _ = Mz := mul_one Mz
  have hw_le_Mz : ‖w‖ ≤ Mz := hw_norm.trans (div_le_self (zero_le_one.trans hMz_ge1)
    (by exact_mod_cast Nat.le_add_left 1 n))
  let Bstep : ℝ := Real.exp ((Ma + 1) * Mz / (N : ℝ))
  have hBstep_ge1 : 1 ≤ Bstep := Real.one_le_exp (by positivity)
  have hBstep_pow : Bstep ^ N = B := by
    dsimp [Bstep, B]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hN_pos]
  let u : Fin N → ℂ := fun _ ↦ Complex.cos w + Complex.I * (a.1 : ℂ) * Complex.sin w
  let v : Fin N → ℂ := fun _ ↦ Complex.exp (Complex.I * (a.1 : ℂ) * w)
  have hu_bound : ∀ k : Fin N, ‖u k‖ ≤ Bstep := fun _ ↦ by
    refine (norm_cos_add_I_mul_sin_le_exp a.1 w).trans (Real.exp_le_exp.mpr ?_)
    calc
      (|a.1| + 1) * ‖w‖ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by gcongr
      _ = (Ma + 1) * Mz / (N : ℝ) := by ring
  have hv_bound : ∀ k : Fin N, ‖v k‖ ≤ Bstep := fun _ ↦ by
    dsimp [v]
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc
      (Complex.I * (a.1 : ℂ) * w).re ≤ ‖Complex.I * (a.1 : ℂ) * w‖ := Complex.re_le_norm _
      _ = |a.1| * ‖w‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by
          calc
            |a.1| * ‖w‖ ≤ Ma * (Mz / (N : ℝ)) :=
              mul_le_mul ha hw_norm (norm_nonneg w) (zero_le_one.trans hMa_ge1)
            _ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by gcongr; linarith
      _ = (Ma + 1) * Mz / (N : ℝ) := by ring
  have huv_bound : ∀ k : Fin N, ‖u k - v k‖ ≤ C₂ * (Mz / (N : ℝ)) ^ 2 := fun _ ↦ by
    refine (norm_cos_add_I_mul_sin_sub_exp_le a.1 hw_le_Mz).trans ?_
    have hM₂ : Real.cosh Mz + |a.1| * Real.cosh Mz + |a.1| ^ 2 * Real.exp (|a.1| * Mz) ≤ C₂ := by
      dsimp [C₂]
      gcongr
    exact mul_le_mul hM₂ (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2) (sq_nonneg _) hC₂_nn
  have hprod := norm_prod_fin_sub_prod_fin_le N u v hBstep_ge1 (by positivity)
    hu_bound hv_bound huv_bound
  have hprod_u : (∏ _k : Fin N, u _k) = (u 0) ^ N := by dsimp [u]; simp
  have hprod_v : (∏ _k : Fin N, v _k) =
      Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε n : ℝ) : ℂ)) := by
    simp only [v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1
    dsimp [w]
    field_simp [hN_ne]
  rw [hprod_u, hprod_v, hBstep_pow] at hprod
  have hprod_simpl : (N : ℝ) * B * (C₂ * (Mz / (N : ℝ)) ^ 2) = B * C₂ * Mz ^ 2 / (N : ℝ) := by
    field_simp [ne_of_gt hN_pos]
  rw [hprod_simpl] at hprod
  have hphase_norm : ‖Complex.exp (-(Complex.I * (ε n : ℂ) * z.1))‖ ≤ Real.exp Mz := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(Complex.I * (ε n : ℂ) * z.1)).re = ε n * z.1.im := by simp [Complex.mul_re]
    rw [hre]
    calc
      ε n * z.1.im ≤ ε n * ‖z.1‖ :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm z.1)) (hε.1 n).1
      _ ≤ 1 * Mz := mul_le_mul (hε.1 n).2.le hz (norm_nonneg z.1) zero_le_one
      _ = Mz := one_mul Mz
  let z₁ : ℂ := -(Complex.I * (ε n : ℂ) * z.1) +
    Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε n : ℝ) : ℂ)
  let z₂ : ℂ := Complex.I * (a.1 : ℂ) * z.1
  have hre1 : z₁.re ≤ (Ma + 1) * Mz := by
    calc
      z₁.re ≤ ‖z₁‖ := Complex.re_le_norm _
      _ ≤ ‖-(Complex.I * (ε n : ℂ) * z.1)‖ +
            ‖Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε n : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 * Mz + Ma * Mz * 1 := by
            rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (hε.1 n).1, norm_mul, norm_mul, norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1m_nn]
            gcongr
            exact (hε.1 n).2.le
      _ = (Ma + 1) * Mz := by ring
  have hre2 : z₂.re ≤ (Ma + 1) * Mz := by
    calc
      z₂.re ≤ ‖z₂‖ := Complex.re_le_norm _
      _ = |a.1| * ‖z.1‖ := by
          dsimp [z₂]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (Ma + 1) * Mz := by
          calc
            |a.1| * ‖z.1‖ ≤ Ma * Mz :=
              mul_le_mul ha hz (norm_nonneg z.1) (zero_le_one.trans hMa_ge1)
            _ ≤ (Ma + 1) * Mz := by gcongr; linarith
  have hexp_diff :
      ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ Real.exp ((Ma + 1) * Mz) * ((Ma + 1) * Mz) * ε n := by
    refine (norm_exp_sub_exp_le z₁ z₂).trans ?_
    rw [mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr (max_le hre1 hre2)) ?_ (norm_nonneg _)
      (Real.exp_pos _).le
    have hdiff : z₁ - z₂ =
        -(Complex.I * ((ε n : ℝ) : ℂ) * (((a.1 + 1 : ℝ) : ℂ) * z.1)) := by
      dsimp [z₁, z₂]
      push_cast
      ring
    rw [hdiff, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hε.1 n).1]
    have ha1 : |a.1 + 1| ≤ Ma + 1 :=
      (abs_add_le a.1 1).trans (by rw [abs_one]; linarith)
    calc
      ε n * (|a.1 + 1| * ‖z.1‖)
          ≤ ε n * ((Ma + 1) * Mz) := by
            gcongr
            exact (hε.1 n).1
      _ = ((Ma + 1) * Mz) * ε n := by ring
  have hsplit : Complex.exp (-(Complex.I * (ε n : ℂ) * z.1)) * (u 0) ^ N -
      Complex.exp (Complex.I * (a.1 : ℂ) * z.1) =
      Complex.exp (-(Complex.I * (ε n : ℂ) * z.1)) *
        ((u 0) ^ N - Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε n : ℝ) : ℂ))) +
      (Complex.exp z₁ - Complex.exp z₂) := by
    dsimp [z₁, z₂]
    rw [Complex.exp_add]
    ring
  calc
    ‖Complex.exp (-(Complex.I * (ε n : ℂ) * z.1)) * (u 0) ^ N -
        Complex.exp (Complex.I * (a.1 : ℂ) * z.1)‖
        ≤ ‖Complex.exp (-(Complex.I * (ε n : ℂ) * z.1))‖ *
            ‖(u 0) ^ N - Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε n : ℝ) : ℂ))‖ +
            ‖Complex.exp z₁ - Complex.exp z₂‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ Real.exp Mz * (B * C₂ * Mz ^ 2 / (N : ℝ)) +
          Real.exp ((Ma + 1) * Mz) * ((Ma + 1) * Mz) * ε n := by
          gcongr
    _ = Real.exp Mz * B * C₂ * Mz ^ 2 / (N : ℝ) +
          Real.exp ((Ma + 1) * Mz) * ((Ma + 1) * Mz) * ε n := by ring
    _ < δ / 2 + δ / 2 := add_lt_add hn_inv hn_eps
    _ = δ := add_halves δ

/-- Exponential-type growth bound for regular superoscillating polynomials. -/
private theorem regularTrigPoly_exp_bound {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε)
    {Ma : ℝ} (hMa_ge1 : 1 ≤ Ma) (n : ℕ) {a : ℝ} (ha : |a| ≤ Ma) (z : ℂ) :
    ‖∑ ν : Fin (n + 2),
      regularCoeff n ν a * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z)‖ ≤
    Real.exp ((Ma + 1) * ‖z‖) := by
  rw [regularTrigPoly_eq_complex_mul_pow, norm_mul, norm_pow, Complex.norm_exp]
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1m_nn : 0 ≤ 1 - ε n := sub_nonneg.mpr (hε.1 n).2.le
  have hphase_le : Real.exp (-(Complex.I * (ε n : ℂ) * z)).re ≤ Real.exp (ε n * ‖z‖) := by
    apply Real.exp_le_exp.mpr
    have hre : (-(Complex.I * (ε n : ℂ) * z)).re = ε n * z.im := by simp [Complex.mul_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm z))
      (hε.1 n).1
  have hcos_le :
      ‖Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)) +
        Complex.I * (a : ℂ) *
          Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ))‖ ^ N ≤
      Real.exp ((Ma + 1) * (1 - ε n) * ‖z‖) := by
    calc
      ‖Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)) +
          Complex.I * (a : ℂ) *
            Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ))‖ ^ N
          ≤ (Real.exp ((|a| + 1) * ‖z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)‖)) ^ N :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_cos_add_I_mul_sin_le_exp a _) N
      _ = Real.exp ((|a| + 1) * ‖z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)‖ * (N : ℝ)) := by
            rw [← Real.exp_nat_mul]
            ring_nf
      _ ≤ Real.exp ((Ma + 1) * (1 - ε n) * ‖z‖) := by
            apply Real.exp_le_exp.mpr
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1m_nn,
              Complex.norm_natCast]
            calc
              (|a| + 1) * (‖z‖ * (1 - ε n) / (N : ℝ)) * (N : ℝ)
                  = (|a| + 1) * (1 - ε n) * ‖z‖ := by field_simp [ne_of_gt hN_pos]
              _ ≤ (Ma + 1) * (1 - ε n) * ‖z‖ := by gcongr
  calc
    Real.exp (-(Complex.I * (ε n : ℂ) * z)).re *
        ‖Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)) +
          Complex.I * (a : ℂ) *
            Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ))‖ ^ N
        ≤ Real.exp (ε n * ‖z‖) * Real.exp ((Ma + 1) * (1 - ε n) * ‖z‖) :=
          mul_le_mul hphase_le hcos_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((ε n + (Ma + 1) * (1 - ε n)) * ‖z‖) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp ((Ma + 1) * ‖z‖) := by
          apply Real.exp_le_exp.mpr
          have hcoef : ε n + (Ma + 1) * (1 - ε n) ≤ Ma + 1 := by
            nlinarith [(hε.1 n).1]
          exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg z)

/-- Exponential-type convergence of regular superoscillating sequences
$T_{n+1}^{\boldsymbol{\epsilon}}[a](z) \to e^{i a z}$. -/
theorem regularTrigPoly_tendstoUniformlyInExpC {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε)
    {KR : Set ℝ} (hKR : IsCompact KR) :
    TendstoUniformlyInExpC
      (fun n (a : KR) (z : ℂ) ↦
        ∑ ν : Fin (n + 2),
          regularCoeff n ν a.1 * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z))
      (fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hKR.isBounded
  obtain ⟨Ma, hMa_ge1, ha_le⟩ : ∃ Ma : ℝ, 1 ≤ Ma ∧ ∀ a : KR, |a.1| ≤ Ma :=
    ⟨max M₀ 1, le_max_right M₀ 1, fun a ↦ by
      have h := (hM₀ a.1 a.2).trans (le_max_left M₀ 1)
      rwa [Real.norm_eq_abs] at h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n a
    refine Differentiable.fun_sum fun ν _ ↦ by fun_prop
  · exact ⟨1, zero_lt_one, Ma + 1, by positivity,
      fun n a z ↦ by simpa [one_mul] using regularTrigPoly_exp_bound hε hMa_ge1 n (ha_le a) z⟩
  · intro KC hKC
    have hspec := regularTrigPoly_tendstoUniformlyOn hε hKR hKC
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ
    filter_upwards [hspec δ hδ] with n hn ⟨a, z⟩ hz
    exact hn (a, ⟨z, hz.2⟩) ⟨mem_univ _, mem_univ _⟩

/-- Regular-sampling specialization: the restriction $\psi = F|_{\mathbb{R}}$ of any entire
function $F : \mathbb{C} \to \mathbb{C}$ satisfies $({\rm TCSP})_{\mathbb{C}}$ on
$\mathbb{R}$ with respect to any regular superoscillating sequence
$\{T_{n+1}^{\boldsymbol{\epsilon}}[\lambda]\}$. -/
theorem entire_restriction_regular_hasTCSP {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    HasTranslationCommutingSupershiftProperty univ (regularFreqArray hε.1) regularCoeff
      (fun a : ℝ ↦ F a) := by
  let H := regularFreqArray hε.1
  let coeffReg : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ :=
    fun n ν a ↦ regularCoeff n ⟨ν.1, ν.2⟩ a
  have hmain : HasTranslationCommutingSupershiftProperty univ H coeffReg (fun a : ℝ ↦ F a) := by
    refine entire_restriction_hasTCSP
      ⟨isOpen_univ, fun n ν ↦ (continuous_regularCoeff n ⟨ν.1, ν.2⟩).continuousOn⟩ ?_ hF
    intro KR hKR
    have hsum_eq :
        (fun (n : ℕ) (a : KR) (z : ℂ) ↦
          ∑ ν : Fin (H.deg n + 1),
            coeffReg n ν a.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z)) =
        (fun n a z ↦
          ∑ ν : Fin (n + 2),
            regularCoeff n ν a.1 * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z)) := by
      funext n a z
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
      rfl
    rw [hsum_eq]
    exact regularTrigPoly_tendstoUniformlyInExpC hε hKR
  exact hmain

/-- Expansion of `almostRegularTrigPoly` over the distinct ordered nodes of
`almostRegularFreqArray`. -/
private theorem almostRegularTrigPoly_eq_sum {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) (n : ℕ) (a : ℝ) (z : ℂ) :
    (∑ ν : Fin ((almostRegularFreqArray hΞ).deg n + 1),
      almostRegularCoeff hΞ n ν a *
        Complex.exp (Complex.I * ((almostRegularFreqArray hΞ).freq n ν : ℂ) * z)) =
    almostRegularTrigPoly Ξ n a z := by
  rw [almostRegularTrigPoly_def]
  have hpair : ∀ k : Fin (n + 1),
      ((((1 + a) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ)) +
        (((1 - a) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))) =
      ∑ b ∈ (Finset.univ : Finset Bool),
        if b = true then
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))
        else
          (((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ)) := by
    intro k
    simp [add_comm]
  simp_rw [hpair]
  rw [Finset.prod_univ_sum (t := fun _ : Fin (n + 1) ↦ (Finset.univ : Finset Bool))
    (f := fun (k : Fin (n + 1)) (b : Bool) ↦
      if b = true then
        (((1 - a) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))
      else
        (((1 + a) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ))),
    Fintype.piFinset_univ]
  have hterm : ∀ σ : Fin (n + 1) → Bool,
      (∏ k : Fin (n + 1),
        if σ k = true then
          (((1 - a) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))
        else
          (((1 + a) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ))) =
      (∏ k : Fin (n + 1),
        if σ k then (((1 - a) / 2 : ℝ) : ℂ) else (((1 + a) / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (almostRegularSignedSum Ξ n σ : ℂ) * z) := by
    intro σ
    rw [almostRegularSignedSum_def, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
      Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases σ k
    · simp [mul_comm, mul_assoc]
    · simp [mul_comm, mul_assoc]
  simp_rw [hterm, almostRegularCoeff_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hexists : ∃! ν : Fin ((almostRegularFreqArray hΞ).deg n + 1),
      almostRegularSignedSum Ξ n σ = (almostRegularFreqArray hΞ).freq n ν := by
    have hmem : almostRegularSignedSum Ξ n σ ∈ almostRegularNodeFinset Ξ n :=
      Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    rw [← Finset.mem_sort (r := (· ≥ ·))] at hmem
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    let ν₀ : Fin ((almostRegularFreqArray hΞ).deg n + 1) :=
      ⟨idx, by rw [almostRegularFreqArray_deg, almostRegularNodes_def]; omega⟩
    refine ⟨ν₀, hidx_eq.symm, fun ν hν ↦ ?_⟩
    have hnodup : (almostRegularNodes Ξ n).Nodup :=
      (almostRegularNodeFinset Ξ n).sort_nodup (· ≥ ·)
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp (hν.symm.trans hidx_eq.symm)
  obtain ⟨ν₀, hν₀_eq, hν₀_uniq⟩ := hexists
  rw [Finset.sum_eq_single ν₀]
  · simp [hν₀_eq]
  · intro ν _ hne
    have hne' : almostRegularSignedSum Ξ n σ ≠ (almostRegularFreqArray hΞ).freq n ν :=
      fun h ↦ hne (hν₀_uniq ν h)
    simp [hne']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ ν₀))

/-- Almost-regular-sampling specialization: the restriction $\psi = F|_{\mathbb{R}}$ of any
entire function $F : \mathbb{C} \to \mathbb{C}$ satisfies $({\rm TCSP})_{\mathbb{C}}$ on
$\mathbb{R}$ with respect to any almost regular superoscillating sequence
$\{T_{n+1}^{\boldsymbol{\Xi}}[\lambda]\}$. -/
theorem entire_restriction_almostRegular_hasTCSP {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    HasTranslationCommutingSupershiftProperty univ (almostRegularFreqArray hΞ)
      (almostRegularCoeff hΞ) (fun a : ℝ ↦ F a) := by
  refine entire_restriction_hasTCSP
    (almostRegularTrigPoly_isSuperoscillating hΞ).1 ?_ hF
  intro KR hKR
  obtain ⟨_, ⟨A, hA, B, hB, hgrowth⟩, hunif⟩ := almostRegularTrigPoly_tendstoUniformlyInExpC hKR
  refine ⟨?_, ?_, ?_⟩
  · intro n a
    refine Differentiable.fun_sum fun ν _ ↦ by fun_prop
  · refine ⟨A, hA, B, hB, fun n a z ↦ ?_⟩
    dsimp only
    rw [almostRegularTrigPoly_eq_sum]
    exact hgrowth n ⟨⟨a.1, Ξ⟩, ⟨a.2, hΞ⟩⟩ z
  · intro KC hKC
    have hspec := hunif KC hKC
    rw [Metric.tendstoUniformlyOn_iff] at hspec ⊢
    intro δ hδ
    filter_upwards [hspec δ hδ] with n hn ⟨a, z⟩ haz
    dsimp only
    rw [almostRegularTrigPoly_eq_sum]
    exact hn (⟨⟨a.1, Ξ⟩, ⟨a.2, hΞ⟩⟩, z) ⟨mem_univ _, haz.2⟩

end Papers.arxiv_2312_05089
