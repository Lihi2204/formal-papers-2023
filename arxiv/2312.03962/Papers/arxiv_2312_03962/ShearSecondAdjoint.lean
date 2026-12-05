module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.RiccatiAdjoint

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Papers.arxiv_2312_03962.RadialConcentration

/-!
# Polar–Shear Pullback and Large-Shear Second-Step Adjoint Estimates

Formalizes the smooth polar–shear pullback (`hopfShearAngleLift`, `hopfShearCutoffMul`), generator
intertwining on `(0, ∞) × AddCircle π`, and the second-step Airy–shear integral estimates for the
large-shear and uniform parameter regimes (`arXiv:2312.03962`, Sections 6.3 and 7).

## Main declarations
- `Papers.«arxiv-2312.03962».hopfShearAngleLift`, `Papers.«arxiv-2312.03962».hopfShearCutoffMul`,
  `Papers.«arxiv-2312.03962».isHopfSmooth_hopfShearCutoffMul`,
  `Papers.«arxiv-2312.03962».hopfGenerator_hopfShearCutoffMul_mk_of_cos_ne_zero`.
- `Papers.«arxiv-2312.03962».exists_uniform_bound_integral_rpow_two_thirds_hopfShearPhiPolar_sub`,
  `Papers.«arxiv-2312.03962».tendsto_integral_rpow_two_thirds_hopfShearPhiPolar`,
  `Papers.«arxiv-2312.03962».exists_k_abs_integral_hopfQ_div_sub_airyGamma0_lt`.

## Source correspondence
- `StocHopf_Bax.tex` , Sections 6.3 and 7: Proposition
  `\ref{prop Phi}`
  and Theorem `\ref{thm binf unif}` (proof kernel).

## Formalization notes
None.
-/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff

namespace Papers.arxiv_2312_03962

private lemma mul_div_add_one_lt {K c ε x : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hε : 0 < ε)
    (hx : x ≤ ε / (c * (K + 1))) : K * x < ε / c := by
  have h1 : K * x ≤ K * (ε / (c * (K + 1))) := mul_le_mul_of_nonneg_left hx hK
  have h2 : K * (ε / (c * (K + 1))) = (ε / c) * (K / (K + 1)) := by field_simp
  have h3 : K / (K + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h4 : (ε / c) * (K / (K + 1)) < ε / c := by
    simpa using mul_lt_mul_of_pos_left h3 (div_pos hε hc)
  linarith

/-! ### Part 3: Smooth polar–shear pullback and generator intertwining -/

/-- Well-definedness of `hopfShearAngleLift` under `π`-periodicity of `G_tilde`. -/
theorem hopfShearAngleLift_wellDefined (b σ r : ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) :
    ∀ θ₁ θ₂ : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi) θ₁ θ₂ →
      G_tilde (Complex.arg ⟨hopfScaleA b σ r * Real.cos θ₁, Real.sin θ₁⟩) =
        G_tilde (Complex.arg ⟨hopfScaleA b σ r * Real.cos θ₂, Real.sin θ₂⟩) := by
  intro θ₁ θ₂ hrel; obtain ⟨k, hcos, hsin⟩ := addCircle_pi_rel_cos_sin hrel
  set z₁ : ℂ := ⟨hopfScaleA b σ r * Real.cos θ₁, Real.sin θ₁⟩
  set z₂ : ℂ := ⟨hopfScaleA b σ r * Real.cos θ₂, Real.sin θ₂⟩
  have hz₂ : z₂ = (((-1 : ℝ) ^ k : ℝ) : ℂ) * z₁ := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; dsimp [z₁, z₂]; rw [hcos]; ring
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; dsimp [z₁, z₂]; rw [hsin]; ring
  by_cases hz₁ : z₁ = 0
  · rw [hz₁, show z₂ = 0 by rw [hz₂, hz₁, mul_zero]]
  · have hz₂_ne : z₂ ≠ 0 :=
      hz₂ ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr (zpow_ne_zero k (by norm_num))) hz₁
    have hnrm : ‖z₂‖ = ‖z₁‖ := by
      rw [hz₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_zpow, abs_neg, abs_one,
        one_zpow, one_mul]
    have hsin_diff : Real.sin (Complex.arg z₂ - Complex.arg z₁) = 0 := by
      rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hz₁, Complex.cos_arg hz₂_ne,
        Complex.sin_arg, hnrm]
      have hre : z₂.re = (-1 : ℝ) ^ k * z₁.re := by simp [z₁, z₂, hcos, mul_left_comm]
      have him : z₂.im = (-1 : ℝ) ^ k * z₁.im := by simp [z₁, z₂, hsin]
      rw [hre, him]; ring
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_diff
    rw [show Complex.arg z₂ = Complex.arg z₁ + m * Real.pi by linarith]
    exact (hper.int_mul m (Complex.arg z₁)).symm

/-- Global smooth polar–shear pullback `(r, ψ) ↦ \widetilde{G}(\arg(A(r) \cos ψ + i \sin ψ))`
onto `(0, ∞) × AddCircle π` for a `π`-periodic angular profile `G_tilde`. -/
def hopfShearAngleLift (b σ : ℝ) (G_tilde : ℝ → ℝ) (hper : Function.Periodic G_tilde Real.pi)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  Quotient.liftOn' p.2
    (fun θ ↦ G_tilde (Complex.arg ⟨hopfScaleA b σ p.1.1 * Real.cos θ, Real.sin θ⟩))
    (fun _ _ hrel ↦ hopfShearAngleLift_wellDefined b σ p.1.1 G_tilde hper _ _ hrel)

/-- Definitional expansion of `hopfShearAngleLift`. -/
theorem hopfShearAngleLift_def (b σ : ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearAngleLift b σ G_tilde hper p = Quotient.liftOn' p.2
      (fun θ ↦ G_tilde (Complex.arg ⟨hopfScaleA b σ p.1.1 * Real.cos θ, Real.sin θ⟩))
      (fun _ _ hrel ↦ hopfShearAngleLift_wellDefined b σ p.1.1 G_tilde hper _ _ hrel) := rfl

/-- Evaluation of `hopfShearAngleLift` at `(r, (θ : AddCircle π))`. -/
@[simp, grind =]
theorem hopfShearAngleLift_mk (b σ : ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) (r : Set.Ioi (0 : ℝ)) (θ : ℝ) :
    hopfShearAngleLift b σ G_tilde hper (r, (θ : AddCircle Real.pi)) =
      G_tilde (Complex.arg ⟨hopfScaleA b σ r.1 * Real.cos θ, Real.sin θ⟩) := rfl

/-- Off-pole evaluation `hopfShearAngleLift b σ G_tilde hper (⟨r, hr⟩, θ) = G (tan θ / A(r))` when
`cos θ ≠ 0` and `G_tilde α = G (tan α)` whenever `cos α ≠ 0`. -/
theorem hopfShearAngleLift_mk_of_cos_ne_zero {b σ r θ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (hθ : Real.cos θ ≠ 0) {G G_tilde : ℝ → ℝ}
    (hper : Function.Periodic G_tilde Real.pi)
    (hlink : ∀ α : ℝ, Real.cos α ≠ 0 → G_tilde α = G (Real.tan α)) :
    hopfShearAngleLift b σ G_tilde hper (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      G (Real.tan θ / hopfScaleA b σ r) := by
  rw [hopfShearAngleLift_mk]
  set A := hopfScaleA b σ r
  set z : ℂ := ⟨A * Real.cos θ, Real.sin θ⟩
  have hA : 0 < A := hopfScaleA_pos hb hσ hr
  have hz_re : z.re ≠ 0 := mul_ne_zero hA.ne' hθ
  have hz : z ≠ 0 := fun h ↦ hz_re (by simp [h])
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcos_arg : Real.cos (Complex.arg z) ≠ 0 := by
    rw [Complex.cos_arg hz]; exact div_ne_zero hz_re hnorm_ne
  rw [hlink (Complex.arg z) hcos_arg, Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz,
    Real.tan_eq_sin_div_cos]
  congr 1; dsimp [z]; field_simp [hA.ne', hθ, hnorm_ne]
  rw [mul_div_cancel_right₀ _ hnorm_ne]

/-- Smoothness (`IsHopfSmooth n`) of `hopfShearAngleLift b σ G_tilde hper` whenever `0 < b`,
`0 < σ`, `G_tilde ∈ C^n(ℝ)`, and `G_tilde` is `π`-periodic. -/
theorem isHopfSmooth_hopfShearAngleLift {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    {n : WithTop ℕ∞} {G_tilde : ℝ → ℝ} (hG : ContDiff ℝ n G_tilde)
    (hper : Function.Periodic G_tilde Real.pi) (hn : n ≤ ∞ := by simp) :
    IsHopfSmooth n (hopfShearAngleLift b σ G_tilde hper) := by
  intro q₀ hq₀
  have hr₀ : 0 < q₀.1 := hq₀.1
  set z₀ : ℂ := ⟨hopfScaleA b σ q₀.1 * Real.cos q₀.2, Real.sin q₀.2⟩
  have hz₀_sq : 0 < z₀.re ^ 2 + z₀.im ^ 2 :=
    sq_mul_cos_add_sin_pos (hopfScaleA_pos hb hσ hr₀) q₀.2
  have hz₀ : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀_sq
  set α₀ := Complex.arg z₀
  let u : ℝ × ℝ → ℝ := fun q ↦
    Real.cos α₀ * (hopfScaleA b σ q.1 * Real.cos q.2) + Real.sin α₀ * Real.sin q.2
  let v : ℝ × ℝ → ℝ := fun q ↦
    -Real.sin α₀ * (hopfScaleA b σ q.1 * Real.cos q.2) + Real.cos α₀ * Real.sin q.2
  obtain ⟨hx_cd, hy_cd⟩ := contDiffOn_hopfScaleA_cos_sin b σ
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hx_at : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ hopfScaleA b σ q.1 * Real.cos q.2) q₀ :=
    (hx_cd.contDiffAt (hopen.mem_nhds hq₀)).of_le hn
  have hy_at : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Real.sin q.2) q₀ :=
    (hy_cd.contDiffAt (hopen.mem_nhds hq₀)).of_le hn
  have hu_at : ContDiffAt ℝ n u q₀ := (contDiffAt_const.mul hx_at).add (contDiffAt_const.mul hy_at)
  have hv_at : ContDiffAt ℝ n v q₀ := (contDiffAt_const.mul hx_at).add (contDiffAt_const.mul hy_at)
  have hu0 : 0 < u q₀ := by
    dsimp [u, α₀]; rw [Complex.cos_arg hz₀, Complex.sin_arg]
    have hnz : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    rw [show z₀.re / ‖z₀‖ * z₀.re + z₀.im / ‖z₀‖ * z₀.im = (z₀.re ^ 2 + z₀.im ^ 2) / ‖z₀‖ by ring]
    exact div_pos hz₀_sq hnz
  have hloc_cd : ContDiffAt ℝ n (fun q ↦ G_tilde (α₀ + Real.arctan (v q / u q))) q₀ :=
    hG.contDiffAt.comp q₀ (contDiffAt_const.add
      (Real.contDiff_arctan.contDiffAt.comp q₀ (hv_at.div hu_at hu0.ne')))
  have hev_eq : (fun q : ℝ × ℝ ↦
      if hr : 0 < q.1 then hopfShearAngleLift b σ G_tilde hper (⟨q.1, hr⟩,
          (q.2 : AddCircle Real.pi))
      else 0) =ᶠ[𝓝 q₀] fun q ↦ G_tilde (α₀ + Real.arctan (v q / u q)) := by
    have hu_ev : ∀ᶠ q in 𝓝 q₀, 0 < u q := hu_at.continuousAt.eventually (Ioi_mem_nhds hu0)
    filter_upwards [hopen.mem_nhds hq₀, hu_ev] with q ⟨(hq1 : 0 < q.1), _⟩ huq
    rw [dite_eq_left_of_eq_true (eq_true hq1), hopfShearAngleLift_mk]
    set x := hopfScaleA b σ q.1 * Real.cos q.2
    set y := Real.sin q.2
    set z : ℂ := ⟨x, y⟩
    have hsq : x ^ 2 + y ^ 2 = u q ^ 2 + v q ^ 2 := by
      dsimp [u, v]; have hs := Real.sin_sq_add_cos_sq α₀; linear_combination -(x ^ 2 + y ^ 2) * hs
    have hz : z ≠ 0 := fun h ↦ by
      have hx0 : x = 0 := congr_arg Complex.re h
      have hy0 : y = 0 := congr_arg Complex.im h
      have h0 : x ^ 2 + y ^ 2 = 0 := by rw [hx0, hy0]; norm_num
      linarith [sq_pos_of_pos huq, sq_nonneg (v q)]
    set R := Real.sqrt (1 + (v q / u q) ^ 2)
    have hnorm : ‖z‖ = u q * R := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq2 : z.re * z.re + z.im * z.im = u q ^ 2 * (1 + (v q / u q) ^ 2) := by
        dsimp [z]; rw [← sq, ← sq, hsq]; field_simp [huq.ne']
      rw [hsq2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq huq.le]
    have hR : Real.sqrt (1 + (v q / u q) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcos_eq : Real.cos (α₀ + Real.arctan (v q / u q)) = Real.cos (Complex.arg z) := by
      rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan, Complex.cos_arg hz, hnorm]; dsimp [R]
      field_simp [huq.ne', hR]; dsimp [z, u, v, x, y]
      linear_combination (hopfScaleA b σ q.1 * Real.cos q.2) * Real.sin_sq_add_cos_sq α₀
    have hsin_eq : Real.sin (α₀ + Real.arctan (v q / u q)) = Real.sin (Complex.arg z) := by
      rw [Real.sin_add, Real.cos_arctan, Real.sin_arctan, Complex.sin_arg z, hnorm]; dsimp [R]
      field_simp [huq.ne', hR]; dsimp [z, u, v, x, y]
      linear_combination Real.sin q.2 * Real.sin_sq_add_cos_sq α₀
    have hsin_diff : Real.sin (Complex.arg z - (α₀ + Real.arctan (v q / u q))) = 0 := by
      rw [Real.sin_sub, hcos_eq, hsin_eq]; ring
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_diff
    rw [show Complex.arg z = (α₀ + Real.arctan (v q / u q)) + m * Real.pi by linarith]
    exact hper.int_mul m _
  exact (hloc_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt

/-- Compactly supported radial-cutoff pullback
`φ(r, ψ) = h(r) \widetilde{G}(\arg(A(r) \cos ψ + i \sin ψ))`. -/
def hopfShearCutoffMul (b σ : ℝ) (h : ℝ → ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) : ℝ :=
  h p.1.1 * hopfShearAngleLift b σ G_tilde hper p

/-- Definitional expansion of `hopfShearCutoffMul`. -/
theorem hopfShearCutoffMul_def (b σ : ℝ) (h : ℝ → ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearCutoffMul b σ h G_tilde hper p =
      h p.1.1 * hopfShearAngleLift b σ G_tilde hper p := rfl

/-- Pointwise evaluation of `hopfShearCutoffMul`. -/
@[simp, grind =]
theorem hopfShearCutoffMul_apply (b σ : ℝ) (h : ℝ → ℝ) (G_tilde : ℝ → ℝ)
    (hper : Function.Periodic G_tilde Real.pi) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfShearCutoffMul b σ h G_tilde hper p =
      h p.1.1 * hopfShearAngleLift b σ G_tilde hper p := rfl

/-- Smoothness (`IsHopfSmooth n`) of `hopfShearCutoffMul b σ h G_tilde hper`. -/
theorem isHopfSmooth_hopfShearCutoffMul {b σ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    {n : WithTop ℕ∞} {h G_tilde : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Set.Ioi 0))
    (hG : ContDiff ℝ n G_tilde) (hper : Function.Periodic G_tilde Real.pi)
    (hn : n ≤ ∞ := by simp) :
    IsHopfSmooth n (hopfShearCutoffMul b σ h G_tilde hper) :=
  (isHopfSmooth_fst_comp hh).mul (isHopfSmooth_hopfShearAngleLift hb hσ hG hper hn)

/-- Compact support of `hopfShearCutoffMul b σ h G_tilde hper` whenever
`tsupport h ⊆ [κ₁, κ₂] ⊂ (0, ∞)`. -/
theorem hasCompactSupport_hopfShearCutoffMul (b σ : ℝ) {h G_tilde : ℝ → ℝ}
    (hper : Function.Periodic G_tilde Real.pi) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (hsupp : tsupport h ⊆ Set.Icc κ₁ κ₂) :
    HasCompactSupport (hopfShearCutoffMul b σ h G_tilde hper) :=
  hasCompactSupport_of_fst_subset_Icc hκ₁ _ fun _ hp ↦
    hsupp (subset_tsupport _ fun hz ↦ hp (by simp [hopfShearCutoffMul_apply, hz]))

/-- Existence of a `C^∞` radial cutoff `h : ℝ → ℝ` equal to `1` on `[κ₁, κ₂]`, taking values in
`[0, 1]`, and supported in `[κ₁ / 2, κ₂ + 1]`. -/
theorem exists_smooth_radial_cutoff {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ tsupport h ⊆ Set.Icc (κ₁ / 2) (κ₂ + 1) ∧
      (∀ r, 0 ≤ h r ∧ h r ≤ 1) ∧ (∀ r ∈ Set.Icc κ₁ κ₂, h r = 1) := by
  let h : ℝ → ℝ := fun r ↦
    Real.smoothTransition (2 * (r - κ₁ / 2) / κ₁) * Real.smoothTransition (κ₂ + 1 - r)
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hcd1 : ContDiff ℝ ∞ (fun r : ℝ ↦ 2 * (r - κ₁ / 2) / κ₁) := by fun_prop
  have hcd2 : ContDiff ℝ ∞ (fun r : ℝ ↦ κ₂ + 1 - r) := by fun_prop
  refine ⟨h, (hsm.comp hcd1).mul (hsm.comp hcd2), ?_, fun r ↦ ?_, fun r hr ↦ ?_⟩
  · refine closure_minimal (fun r hr ↦ ?_) isClosed_Icc
    by_contra hnot; apply Function.mem_support.mp hr
    rcases not_and_or.mp hnot with hlt | hgt
    · have ha : 2 * (r - κ₁ / 2) / κ₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ₁.le
      dsimp only [h]; rw [Real.smoothTransition.zero_of_nonpos ha, zero_mul]
    · have ha : κ₂ + 1 - r ≤ 0 := by linarith
      dsimp only [h]; rw [Real.smoothTransition.zero_of_nonpos ha, mul_zero]
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩
  · have ha1 : 1 ≤ 2 * (r - κ₁ / 2) / κ₁ := (one_le_div hκ₁).mpr (by linarith [hr.1])
    have ha2 : 1 ≤ κ₂ + 1 - r := by linarith [hr.2]
    dsimp [h]
    rw [Real.smoothTransition.one_of_one_le ha1, Real.smoothTransition.one_of_one_le ha2, mul_one]

/-- Off-pole evaluation of `hopfShearCutoffMul`. -/
theorem hopfShearCutoffMul_mk_of_cos_ne_zero {b σ r θ : ℝ} (hb : 0 < b) (hσ : 0 < σ)
    (hr : 0 < r) (hθ : Real.cos θ ≠ 0) (h : ℝ → ℝ) {G G_tilde : ℝ → ℝ}
    (hper : Function.Periodic G_tilde Real.pi)
    (hlink : ∀ α : ℝ, Real.cos α ≠ 0 → G_tilde α = G (Real.tan α)) :
    hopfShearCutoffMul b σ h G_tilde hper (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      h r * G (Real.tan θ / hopfScaleA b σ r) := by
  rw [hopfShearCutoffMul_apply, hopfShearAngleLift_mk_of_cos_ne_zero hb hσ hr hθ hper hlink]

/-- Off-pole generator intertwining: wherever `cos θ ≠ 0` and `r > 0`,
`hopfGenerator μ a b σ (hopfShearCutoffMul b σ h G_tilde hper) (⟨r, hr⟩, θ) = shearM μ a b σ (h ⊗ G)
r (tan θ / A(r))`. -/
theorem hopfGenerator_hopfShearCutoffMul_mk_of_cos_ne_zero (μ a : ℝ) {b σ r θ : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (hθ : Real.cos θ ≠ 0) {h G G_tilde : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hG_cd : ContDiff ℝ 2 G_tilde)
    (hper : Function.Periodic G_tilde Real.pi)
    (hlink : ∀ α : ℝ, Real.cos α ≠ 0 → G_tilde α = G (Real.tan α)) :
    hopfGenerator μ a b σ (hopfShearCutoffMul b σ h G_tilde hper)
        (⟨r, hr⟩, (θ : AddCircle Real.pi)) =
      shearM μ a b σ (fun r' w' ↦ h r' * G w') r (Real.tan θ / hopfScaleA b σ r) := by
  let H : ℝ → ℝ → ℝ := fun r' w' ↦ h r' * G w'
  let F : ℝ → ℝ → ℝ := fun r' z' ↦ H r' (z' / hopfScaleA b σ r')
  have hG_eq : G = G_tilde ∘ Real.arctan := by
    ext w; have hc := (Real.cos_arctan_pos w).ne'
    rw [Function.comp_apply, hlink (Real.arctan w) hc, Real.tan_arctan]
  have hG_cd' : ContDiff ℝ 2 G := hG_eq ▸ hG_cd.comp Real.contDiff_arctan
  have hH_cd : ContDiffOn ℝ 2 (Function.uncurry H) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (hh.comp contDiff_fst).mul (hG_cd'.comp contDiff_snd) |>.contDiffOn
  have hF_cd : ContDiffAt ℝ 2 (Function.uncurry F) (r, Real.tan θ) := by
    have hA_cd : ContDiffAt ℝ 2 (hopfScaleA b σ) r :=
      ((contDiffOn_hopfScaleA b σ).contDiffAt (isOpen_Ioi.mem_nhds hr)).of_le (by simp)
    have hA_ne : hopfScaleA b σ r ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
    have hmap : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2 / hopfScaleA b σ q.1)) (r, Real.tan θ) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.div (hA_cd.comp (r, Real.tan θ) contDiffAt_fst) hA_ne)
    exact (hH_cd.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨show r ∈ Set.Ioi 0 from hr, trivial⟩)).comp _ hmap
  have hFr_ev : (fun r' : ℝ ↦ if hr' : 0 < r' then
      hopfShearCutoffMul b σ h G_tilde hper (⟨r', hr'⟩, (θ : AddCircle Real.pi)) else 0) =ᶠ[𝓝 r]
      fun r' ↦ F r' (Real.tan θ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with r' (hr' : 0 < r')
    rw [dite_eq_left_of_eq_true (eq_true hr'),
        hopfShearCutoffMul_mk_of_cos_ne_zero hb hσ hr' hθ h hper hlink]
  have hFθ_ev : (fun θ' : ℝ ↦
      hopfShearCutoffMul b σ h G_tilde hper (⟨r, hr⟩, (θ' : AddCircle Real.pi))) =ᶠ[𝓝 θ]
      fun θ' ↦ F r (Real.tan θ') := by
    filter_upwards [(isOpen_ne.preimage Real.continuous_cos).mem_nhds hθ] with θ' hθ'
    exact hopfShearCutoffMul_mk_of_cos_ne_zero hb hσ hr hθ' h hper hlink
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hopfRadialDrift_apply, hopfPsiDrift_mk,
    partialR_def, partialRR_eq_deriv_deriv, partialPsi_mk, partialPsiPsi_mk,
    hFr_ev.deriv_eq, hFr_ev.deriv.deriv_eq, hFθ_ev.deriv_eq, hFθ_ev.deriv.deriv_eq]
  rw [show (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ F r' (Real.tan θ)) r +
        σ ^ 2 / 2 * deriv (deriv (fun r' ↦ F r' (Real.tan θ))) r +
        (2 * r ^ 2 * Real.cos θ * (b * Real.cos θ + a * Real.sin θ) *
            deriv (fun θ' ↦ F r (Real.tan θ')) θ +
          σ ^ 2 / (2 * r ^ 2) * deriv (deriv (fun θ' ↦ F r (Real.tan θ'))) θ) =
      hopfLrz μ a b σ F r (Real.tan θ) from hopfLrz_eq_polar_tan μ a b σ r hθ hF_cd]
  exact hopfLrz_comp_div_hopfScaleA μ a hb hσ hr (Real.tan θ) hH_cd

/-! ### Part 4: Large-shear second-step estimates (`\ref{prop Phi}`, `\ref{thm binf unif}`) -/

private lemma shearPhiPolar_band_bound {M_P B μ a b σ : ℝ}
    {h G G_tilde : ℝ → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hh_01 : ∀ r, 0 ≤ h r ∧ h r ≤ 1)
    (hGt_cd : ContDiff ℝ ∞ G_tilde) (hGt_per : Function.Periodic G_tilde Real.pi)
    (hG_link : ∀ θ, Real.cos θ ≠ 0 → G_tilde θ = G (Real.tan θ))
    (hG_ode : ∀ w, shearM0 G w = shearPhi w - airyGamma0)
    (hB_bd : ∀ μ a σ, |μ| ≤ M_P → |a| ≤ M_P → 0 < σ → σ ≤ M_P → ∀ r > 0, ∀ w,
      |shearM1 μ a σ (fun r' w' ↦ h r' * G w') r w| ≤ B ∧
        |r ^ (-(2 : ℝ) / 3) * shearM2 σ (fun r' w' ↦ h r' * G w') r w| ≤ B)
    (hμ : |μ| ≤ M_P) (ha : |a| ≤ M_P) (hb : 0 < b) (hσ : 0 < σ) (hσ_le : σ ≤ M_P)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)} (hν : IsHopfInvariantProbMeasure μ a b σ ν)
    (hφ_smooth : IsHopfSmooth 2 (hopfShearCutoffMul b σ h G_tilde hGt_per))
    (hφ_supp : HasCompactSupport (hopfShearCutoffMul b σ h G_tilde hGt_per))
    (hPhi_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0)) ν) :
    Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0)) ν ∧
      |∫ p, p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| ≤
        B / (2 * b * σ) ^ ((2 : ℝ) / 3) + B / (2 * b * σ) ^ ((4 : ℝ) / 3) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let φ := hopfShearCutoffMul b σ h G_tilde hGt_per
  have hLφ_zero : ∫ p, hopfGenerator μ a b σ φ p ∂ν = 0 :=
    hν.integral_hopfGenerator_eq_zero hφ_smooth hφ_supp
  have hLφ_int : Integrable (hopfGenerator μ a b σ φ) ν :=
    (hφ_smooth.continuous_hopfGenerator μ a b σ).integrable_of_hasCompactSupport
      (HasCompactSupport.hopfGenerator μ a b σ hφ_supp)
  have h_pt_bd : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      |(2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
          (hopfShearPhiPolar b σ p - airyGamma0) - hopfGenerator μ a b σ φ p| ≤
        B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B := by
    let f : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦
      |(2 * b * σ) ^ ((2 : ℝ) / 3) * q.1.1 ^ ((2 : ℝ) / 3) * h q.1.1 *
          (hopfShearPhiPolar b σ q - airyGamma0) - hopfGenerator μ a b σ φ q| -
        (B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B)
    have hr_cont : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun q : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ q.1.1 ^ ((2 : ℝ) / 3)) :=
      hr_cont.rpow_const fun _ ↦ Or.inr (by positivity)
    have hf_cont : Continuous f :=
      ((((h1.const_mul _).mul (hh_cd.continuous.comp hr_cont)).mul
        ((continuous_hopfShearPhiPolar hb hσ).sub continuous_const)).sub
        (hφ_smooth.continuous_hopfGenerator μ a b σ)).abs.sub continuous_const
    refine fun p ↦ sub_nonpos.mp (hopf_le_zero_of_cos_ne_zero hf_cont (fun r θ hθ ↦ ?_) p)
    have hr : 0 < r.1 := r.2
    dsimp only [f]
    rw [sub_nonpos, hopfGenerator_hopfShearCutoffMul_mk_of_cos_ne_zero μ a hb hσ r.2 hθ
        (hh_cd.of_le (by simp)) (hGt_cd.of_le (by simp)) hGt_per hG_link,
      hopfShearPhiPolar_mk_of_cos_ne_zero hb hσ r.2 hθ]
    set w := Real.tan θ / hopfScaleA b σ r.1
    rw [shearM_apply, shearM0_const_mul, hG_ode w,
      Real.mul_rpow (by positivity) hr.le, Real.mul_rpow (by positivity) hr.le]
    have hdiff : (2 * b * σ) ^ ((2 : ℝ) / 3) * r.1 ^ ((2 : ℝ) / 3) * h r.1 *
        (shearPhi w - airyGamma0) -
        ((2 * b * σ) ^ ((2 : ℝ) / 3) * r.1 ^ ((2 : ℝ) / 3) * (h r.1 * (shearPhi w - airyGamma0)) +
          shearM1 μ a σ (fun r' w' ↦ h r' * G w') r.1 w +
          (2 * b * σ) ^ (-(2 : ℝ) / 3) * r.1 ^ (-(2 : ℝ) / 3) *
            shearM2 σ (fun r' w' ↦ h r' * G w') r.1 w) =
        -(shearM1 μ a σ (fun r' w' ↦ h r' * G w') r.1 w +
          (2 * b * σ) ^ (-(2 : ℝ) / 3) *
            (r.1 ^ (-(2 : ℝ) / 3) * shearM2 σ (fun r' w' ↦ h r' * G w') r.1 w)) := by ring
    obtain ⟨hm1, hm2⟩ := hB_bd μ a σ hμ ha hσ hσ_le r.1 hr w
    rw [hdiff, abs_neg]
    calc |shearM1 μ a σ (fun r' w' ↦ h r' * G w') r.1 w +
          (2 * b * σ) ^ (-(2 : ℝ) / 3) *
            (r.1 ^ (-(2 : ℝ) / 3) * shearM2 σ (fun r' w' ↦ h r' * G w') r.1 w)|
        ≤ |shearM1 μ a σ (fun r' w' ↦ h r' * G w') r.1 w| +
          |(2 * b * σ) ^ (-(2 : ℝ) / 3) *
            (r.1 ^ (-(2 : ℝ) / 3) * shearM2 σ (fun r' w' ↦ h r' * G w') r.1 w)| := abs_add_le _ _
      _ ≤ B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact add_le_add hm1 (mul_le_mul_of_nonneg_left hm2 (Real.rpow_nonneg (by positivity) _))
  have hh_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
        (hopfShearPhiPolar b σ p - airyGamma0)) ν := by
    refine (hPhi_sub_int.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))).mono
      ((((continuous_const.mul (continuous_subtype_val.comp continuous_fst |>.rpow_const fun _ ↦
        Or.inr (by positivity))).mul (hh_cd.continuous.comp (continuous_subtype_val.comp
          continuous_fst))).mul
        ((continuous_hopfShearPhiPolar hb hσ).sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    obtain ⟨h0, h1⟩ := hh_01 p.1.1
    simp only [Real.norm_eq_abs]
    rw [show (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
        (hopfShearPhiPolar b σ p - airyGamma0) =
        h p.1.1 * ((2 * b * σ) ^ ((2 : ℝ) / 3) * (p.1.1 ^ ((2 : ℝ) / 3) *
          (hopfShearPhiPolar b σ p - airyGamma0))) by ring, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hbs23_pos : 0 < (2 * b * σ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have hh_sub_int' : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0)) ν :=
    (hh_sub_int.const_mul ((2 * b * σ) ^ ((2 : ℝ) / 3))⁻¹).congr (ae_of_all _ fun _ ↦ by
      dsimp only; field_simp [hbs23_pos.ne'])
  refine ⟨hh_sub_int', ?_⟩
  have hband_int : |∫ p, (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
      (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| ≤ B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B := by
    have heq : (∫ p, (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
        (hopfShearPhiPolar b σ p - airyGamma0) ∂ν) =
        ∫ p, ((2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
          (hopfShearPhiPolar b σ p - airyGamma0) - hopfGenerator μ a b σ φ p) ∂ν := by
      rw [integral_sub hh_sub_int hLφ_int, hLφ_zero, sub_zero]
    rw [heq]
    calc |∫ p, ((2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
            (hopfShearPhiPolar b σ p - airyGamma0) - hopfGenerator μ a b σ φ p) ∂ν|
        ≤ ∫ p, |(2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
            (hopfShearPhiPolar b σ p - airyGamma0) - hopfGenerator μ a b σ φ p| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B) ∂ν :=
          integral_mono (hh_sub_int.sub hLφ_int).abs (integrable_const _) h_pt_bd
      _ = B + (2 * b * σ) ^ (-(2 : ℝ) / 3) * B := by simp
  have heq : (∫ p, (2 * b * σ) ^ ((2 : ℝ) / 3) * p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 *
      (hopfShearPhiPolar b σ p - airyGamma0) ∂ν) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) *
        ∫ p, p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [heq, abs_mul, abs_of_pos hbs23_pos] at hband_int
  have hdiv := (le_div_iff₀' hbs23_pos).mpr hband_int
  refine hdiv.trans_eq ?_
  have h43 : (2 * b * σ) ^ ((2 : ℝ) / 3) * (2 * b * σ) ^ ((2 : ℝ) / 3) =
      (2 * b * σ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [add_div, show (2 * b * σ) ^ (-(2 : ℝ) / 3) * B / (2 * b * σ) ^ ((2 : ℝ) / 3) =
      B / ((2 * b * σ) ^ ((2 : ℝ) / 3) * (2 * b * σ) ^ ((2 : ℝ) / 3)) by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity)]; ring, h43]

private lemma shearPhiPolar_tail_bound {κ₁ κ₂ μ a b σ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (hσ : 0 < σ) (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0)
    {h : ℝ → ℝ} (hh_01 : ∀ r, 0 ≤ h r ∧ h r ≤ 1) (hh_one : ∀ r ∈ Set.Icc κ₁ κ₂, h r = 1)
    {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)}
    (hfst : Measure.map Prod.fst ν = radialMeasure μ a σ)
    (hr23_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ ((2 : ℝ) / 3)) (radialMeasure μ a σ))
    (hPhi_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0)) ν)
    (hh_sub_int' : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0)) ν) :
    |∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (1 - h p.1.1) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| ≤
      (1 + airyGamma0) *
        (κ₁ ^ ((2 : ℝ) / 3) +
          κ₂ ^ (-(4 : ℝ) / 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) := by
  let S : Set (Set.Ioi (0 : ℝ)) := {r | r.1 ∉ Set.Icc κ₁ κ₂}
  have hS_meas : MeasurableSet S := (measurableSet_Icc.preimage measurable_subtype_coe).compl
  have htail_rad_int : Integrable (S.indicator fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ ((2 : ℝ) / 3))
      (radialMeasure μ a σ) := hr23_rad.indicator hS_meas
  have hint_diff : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * (1 - h p.1.1) * (hopfShearPhiPolar b σ p - airyGamma0)) ν :=
    (hPhi_sub_int.sub hh_sub_int').congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
  have hmono : (∫ p,
      |p.1.1 ^ ((2 : ℝ) / 3) * (1 - h p.1.1) * (hopfShearPhiPolar b σ p - airyGamma0)| ∂ν) ≤
      ∫ p, (1 + airyGamma0) * S.indicator (fun r : Set.Ioi (0 : ℝ) ↦
        r.1 ^ ((2 : ℝ) / 3)) p.1 ∂ν := by
    refine integral_mono hint_diff.abs
      (integrable_fst_of_map_fst hfst (htail_rad_int.const_mul (1 + airyGamma0))) fun p ↦ ?_
    have h_om_bd : |1 - h p.1.1| ≤ S.indicator (fun _ ↦ (1 : ℝ)) p.1 := by
      obtain ⟨h0, h1⟩ := hh_01 p.1.1
      by_cases hm : p.1.1 ∈ Set.Icc κ₁ κ₂
      · rw [Set.indicator_of_notMem (s := S) (fun hs ↦ hs hm), hh_one p.1.1 hm, sub_self, abs_zero]
      · rw [Set.indicator_of_mem (s := S) hm, abs_of_nonneg (by linarith)]; linarith
    have h_phi_bd : |hopfShearPhiPolar b σ p - airyGamma0| ≤ 1 + airyGamma0 :=
      (abs_sub _ _).trans (add_le_add (abs_hopfShearPhiPolar_le_one b σ p)
        (by rw [abs_of_pos airyGamma0_pos]))
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg p.1.2.le _)]
    have h_ind_nn : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) p.1 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) p.1
    calc p.1.1 ^ ((2 : ℝ) / 3) * |1 - h p.1.1| * |hopfShearPhiPolar b σ p - airyGamma0|
        ≤ p.1.1 ^ ((2 : ℝ) / 3) * S.indicator (fun _ ↦ (1 : ℝ)) p.1 * (1 + airyGamma0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_om_bd (Real.rpow_nonneg p.1.2.le _)) h_phi_bd
            (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg p.1.2.le _) h_ind_nn)
      _ = (1 + airyGamma0) * S.indicator (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ ((2 : ℝ) / 3)) p.1 := by
          by_cases hp : p.1 ∈ S
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; ring
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; ring
  have hrhs_eq : (∫ p, (1 + airyGamma0) *
        S.indicator (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ ((2 : ℝ) / 3)) p.1 ∂ν) =
      (1 + airyGamma0) * ∫ r in S, r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) := by
    rw [integral_fst_of_map_fst hfst (htail_rad_int.const_mul (1 + airyGamma0)),
      integral_const_mul, MeasureTheory.integral_indicator hS_meas]
  have htail_le := setIntegral_compl_Icc_two_thirds_radialMeasure_le hσ ha_rec hκ₁
    (lt_of_lt_of_le hκ₁ hκ)
  exact (abs_integral_le_integral_abs).trans (hmono.trans (hrhs_eq ▸
    mul_le_mul_of_nonneg_left htail_le (by linarith [airyGamma0_pos])))

/-- Quantitative uniform second-step large-shear adjoint bound:
for any `0 < κ₁ ≤ κ₂` and `M_P : ℝ`, there exists `B ≥ 0` independent of `(μ, a, b, σ, ν)`
such that for all `|μ|, |a| ≤ M_P`, `0 < σ ≤ M_P`, `0 < b`, `0 < a ∨ a = 0 ∧ μ < 0`, and any
invariant probability measure `ν` with radial marginal `radialMeasure μ a σ`,
`|∫ p.1^{2/3} (Φ_polar p - γ₀) dν| ≤ B / (2bσ)^{2/3} + B / (2bσ)^{4/3} +
(1 + γ₀)(κ₁^{2/3} + κ₂^{-4/3} ∫ r² dν_r)`. -/
theorem exists_uniform_bound_integral_rpow_two_thirds_hopfShearPhiPolar_sub
    {κ₁ κ₂ : ℝ} (M_P : ℝ) (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) :
    ∃ B ≥ 0, ∀ (μ a b σ : ℝ), |μ| ≤ M_P → |a| ≤ M_P → 0 < b → 0 < σ → σ ≤ M_P →
      (0 < a ∨ a = 0 ∧ μ < 0) → ∀ {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)},
        IsHopfInvariantProbMeasure μ a b σ ν → Measure.map Prod.fst ν = radialMeasure μ a σ →
        |∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| ≤
          B / (2 * b * σ) ^ ((2 : ℝ) / 3) + B / (2 * b * σ) ^ ((4 : ℝ) / 3) + (1 + airyGamma0) *
            (κ₁ ^ ((2 : ℝ) / 3) +
              κ₂ ^ (-(4 : ℝ) / 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) := by
  obtain ⟨G, G_tilde, _, _, _, hGt_cd, hGt_per, hG_link, hG_ode, hG_bd⟩ :=
    exists_smooth_bounded_shearM0_eq
  obtain ⟨h, hh_cd, hh_supp, hh_01, hh_one⟩ := exists_smooth_radial_cutoff (κ₂ := κ₂) hκ₁
  obtain ⟨B, hB_nn, hB_bd⟩ := exists_bound_shearM1_shearM2_cutoff_mul (κ₂ + 1) M_P
    (hh_cd.of_le (by simp)) hh_supp (by positivity) hG_bd
  refine ⟨B, hB_nn, fun μ a b σ hμ ha hb hσ hσ_le ha_rec ν hν hfst ↦ ?_⟩
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha_rec
  have hφ_smooth : IsHopfSmooth 2 (hopfShearCutoffMul b σ h G_tilde hGt_per) :=
    isHopfSmooth_hopfShearCutoffMul hb hσ (hh_cd.contDiffOn.of_le (by simp))
      (hGt_cd.of_le (by simp)) hGt_per
  have hφ_supp : HasCompactSupport (hopfShearCutoffMul b σ h G_tilde hGt_per) :=
    hasCompactSupport_hopfShearCutoffMul b σ hGt_per (by positivity) hh_supp
  have hr23_rad := integrable_rpow_radialMeasure_of_nonneg_a (μ := μ) hσ ha_rec
    (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3)
  have hr23_nu : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3)) ν := integrable_fst_of_map_fst hfst hr23_rad
  have hPhi_int := integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst hb hσ ha_rec hfst
  have hPhi_sub_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
      p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0)) ν :=
    (hPhi_int.sub ((hr23_nu.const_mul airyGamma0).congr (ae_of_all _ fun _ ↦ mul_comm _ _))).congr
      (ae_of_all _ fun _ ↦ (mul_sub _ _ _).symm)
  obtain ⟨hh_sub_int', hband_div⟩ := shearPhiPolar_band_bound
    hh_cd hh_01 hGt_cd hGt_per hG_link hG_ode hB_bd hμ ha hb hσ hσ_le hν hφ_smooth
    hφ_supp hPhi_sub_int
  have htail_bd := shearPhiPolar_tail_bound hκ₁ hκ hσ ha_rec hh_01 hh_one hfst hr23_rad
    hPhi_sub_int hh_sub_int'
  have hsplit : (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν) =
      (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * h p.1.1 * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν) +
        ∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (1 - h p.1.1) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν := by
    have hrem_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        p.1.1 ^ ((2 : ℝ) / 3) * (1 - h p.1.1) * (hopfShearPhiPolar b σ p - airyGamma0)) ν :=
      (hPhi_sub_int.sub hh_sub_int').congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
    rw [← integral_add hh_sub_int' hrem_int]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hband_div htail_bd)

/-- Second-step large-shear asymptotic vanishing: for fixed `μ`, `a`, `σ > 0` with
`0 < a ∨ a = 0 ∧ μ < 0`, any family of invariant probability measures `ν b` with radial marginal
`radialMeasure μ a σ` satisfies
`∫ p.1^{2/3} Φ_polar p d(ν b) - γ₀ ∫ r^{2/3} dν_r → 0` as `b → ∞`. -/
theorem tendsto_integral_rpow_two_thirds_hopfShearPhiPolar {μ a σ : ℝ} (hσ : 0 < σ)
    (ha_rec : 0 < a ∨ a = 0 ∧ μ < 0) (ν : ℝ → Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi))
    (hν : ∀ b > 0, IsHopfInvariantProbMeasure μ a b σ (ν b))
    (hfst : ∀ b > 0, Measure.map Prod.fst (ν b) = radialMeasure μ a σ) :
    Tendsto (fun b : ℝ ↦ (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂(ν b)) -
        airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha_rec
  have hr23_rad := integrable_rpow_radialMeasure_of_nonneg_a hσ ha_rec
    (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3)
  have hr2_int := integrable_sq_radialMeasure_of_nonneg_a hσ ha_rec
  set I₂ := ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)
  set S₂ := ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)
  have hS₂_nn : 0 ≤ S₂ := integral_nonneg fun r ↦ sq_nonneg r.1
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨κ₁, hκ₁_pos, hκ₁_lt⟩ : ∃ κ₁ > 0, (1 + airyGamma0) * κ₁ ^ ((2 : ℝ) / 3) < ε / 4 := by
    have h1g : 0 < 1 + airyGamma0 := by linarith [airyGamma0_pos]
    set t := (ε / (8 * (1 + airyGamma0))) ^ ((3 : ℝ) / 2)
    refine ⟨t, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    rw [show t ^ ((2 : ℝ) / 3) = ε / (8 * (1 + airyGamma0)) by
      dsimp [t]; rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one]]
    have : (1 + airyGamma0) * (ε / (8 * (1 + airyGamma0))) = ε / 8 := by field_simp [h1g.ne']
    linarith
  obtain ⟨κ₂, hκ₁₂, hκ₂_lt⟩ : ∃ κ₂ ≥ κ₁,
      (1 + airyGamma0) * κ₂ ^ (-(4 : ℝ) / 3) * S₂ < ε / 4 := by
    have h1g : 0 < 1 + airyGamma0 := by linarith [airyGamma0_pos]
    set κ₂ := max κ₁ (((8 * (1 + airyGamma0) * (S₂ + 1)) / ε) ^ ((3 : ℝ) / 4))
    refine ⟨κ₂, le_max_left _ _, ?_⟩
    have hκ₂_ge : (((8 * (1 + airyGamma0) * (S₂ + 1)) / ε) ^ ((3 : ℝ) / 4)) ≤ κ₂ := le_max_right _ _
    have hκ₂_pos : 0 < κ₂ := lt_of_lt_of_le hκ₁_pos (le_max_left _ _)
    have hpow : κ₂ ^ (-(4 : ℝ) / 3) ≤ ε / (8 * (1 + airyGamma0) * (S₂ + 1)) := by
      have hrp := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos (by positivity) _) hκ₂_ge (by norm_num : -(4 : ℝ) / 3 ≤ 0)
      rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (-(4 : ℝ) / 3) = -1 by norm_num,
        Real.rpow_neg_one, inv_div] at hrp
      exact hrp
    calc (1 + airyGamma0) * κ₂ ^ (-(4 : ℝ) / 3) * S₂
        ≤ (1 + airyGamma0) * (ε / (8 * (1 + airyGamma0) * (S₂ + 1))) * S₂ := by gcongr
      _ = (ε / 8) * (S₂ / (S₂ + 1)) := by field_simp [h1g.ne']
      _ ≤ ε / 8 :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      _ < ε / 4 := by linarith
  obtain ⟨B, hB_nn, hB_bd⟩ := exists_uniform_bound_integral_rpow_two_thirds_hopfShearPhiPolar_sub
    (max |μ| (max |a| σ)) hκ₁_pos hκ₁₂
  set b₀ := max (max 1 (1 / (2 * σ))) (((4 * (B + 1) / ε) ^ ((3 : ℝ) / 2)) / (2 * σ))
  refine ⟨b₀, fun b hb_ge ↦ ?_⟩
  have hb_pos : 0 < b :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb_ge))
  have hbound := hB_bd μ a b σ (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    hb_pos hσ (le_trans (le_max_right _ _) (le_max_right _ _)) ha_rec (hν b hb_pos) (hfst b hb_pos)
  have heq : (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂(ν b)) - airyGamma0 * I₂ =
      ∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂(ν b) := by
    have hr23_nu := integrable_fst_of_map_fst (hfst b hb_pos) hr23_rad
    have hPhi := integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst hb_pos hσ ha_rec
      (hfst b hb_pos)
    have heq1 : (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂(ν b)) =
        (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂(ν b)) -
          ∫ p, airyGamma0 * p.1.1 ^ ((2 : ℝ) / 3) ∂(ν b) := by
      rw [← integral_sub hPhi (hr23_nu.const_mul airyGamma0)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [heq1, integral_const_mul, integral_fst_of_map_fst (hfst b hb_pos) hr23_rad]
  have hbs_ge : (4 * (B + 1) / ε) ^ ((3 : ℝ) / 2) ≤ 2 * b * σ := by
    have h1 := le_trans (le_max_right _ _) hb_ge
    calc (4 * (B + 1) / ε) ^ ((3 : ℝ) / 2) =
          2 * (((4 * (B + 1) / ε) ^ ((3 : ℝ) / 2)) / (2 * σ)) * σ := by field_simp [hσ.ne']
      _ ≤ 2 * b * σ := by gcongr
  have h1_le_bs : 1 ≤ 2 * b * σ := by
    have h1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb_ge
    calc (1 : ℝ) = 2 * (1 / (2 * σ)) * σ := by field_simp [hσ.ne']
      _ ≤ 2 * b * σ := by gcongr
  have hbs23 : 4 * (B + 1) / ε ≤ (2 * b * σ) ^ ((2 : ℝ) / 3) := by
    have hrp := Real.rpow_le_rpow (by positivity) hbs_ge (by positivity : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at hrp
  have hbs43 : (2 * b * σ) ^ ((2 : ℝ) / 3) ≤ (2 * b * σ) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le h1_le_bs (by norm_num)
  have hB1 : B / (2 * b * σ) ^ ((2 : ℝ) / 3) < ε / 4 := by
    have hinv : 1 / (2 * b * σ) ^ ((2 : ℝ) / 3) ≤ ε / (4 * (B + 1)) := by
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hbs23
    simpa [div_eq_mul_inv] using mul_div_add_one_lt hB_nn (by norm_num : (0 : ℝ) < 4) hε hinv
  have hB2 : B / (2 * b * σ) ^ ((4 : ℝ) / 3) < ε / 4 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_left hB_nn (by positivity) hbs43) hB1
  rw [Real.dist_eq, sub_zero, heq]
  exact hbound.trans_lt (by linarith)

/-- Quantitative uniform large-shear limit on `(0, ∞) × AddCircle π`:
for any upper bounds `M_P ≥ 0`, `C_sq ≥ 0`, `C_neg ≥ 0`, and any `ε > 0`, there exists `k > 0`
such that whenever `|μ| ≤ M_P`, `0 < a ≤ M_P`, `0 < σ ≤ M_P`, `k ≤ b * σ` (hence `0 < b`),
`∫ r² dν_r ≤ C_sq`, `∫ r^{-2/3} dν_r ≤ C_neg`, and `ν` is an invariant probability measure
with radial marginal `radialMeasure μ a σ`,
`|(∫ hopfQ μ a b dν) / (2 * b * σ)^{2/3} - γ₀ ∫ r^{2/3} dν_r| < ε`. -/
theorem exists_k_abs_integral_hopfQ_div_sub_airyGamma0_lt
    {M_P C_sq C_neg ε : ℝ} (hM_P : 0 ≤ M_P) (hC_sq : 0 ≤ C_sq) (hC_neg : 0 ≤ C_neg) (hε : 0 < ε) :
    ∃ k > 0, ∀ (μ a b σ : ℝ), |μ| ≤ M_P → 0 < a → a ≤ M_P → 0 < σ → σ ≤ M_P → k ≤ b * σ →
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤ C_sq →
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤ C_neg →
      ∀ {ν : Measure (Set.Ioi (0 : ℝ) × AddCircle Real.pi)},
        IsHopfInvariantProbMeasure μ a b σ ν → Measure.map Prod.fst ν = radialMeasure μ a σ →
        |(∫ p, hopfQ μ a b p ∂ν) / (2 * b * σ) ^ ((2 : ℝ) / 3) -
          airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)| < ε := by
  have h1g : 0 < 1 + airyGamma0 := by linarith [airyGamma0_pos]
  set κ₁ := (ε / (12 * (1 + airyGamma0))) ^ ((3 : ℝ) / 2)
  have hκ₁_pos : 0 < κ₁ := Real.rpow_pos_of_pos (by positivity) _
  have hκ₁_lt : (1 + airyGamma0) * κ₁ ^ ((2 : ℝ) / 3) < ε / 6 := by
    rw [show κ₁ ^ ((2 : ℝ) / 3) = ε / (12 * (1 + airyGamma0)) by
      dsimp [κ₁]; rw [← Real.rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one]]
    have : (1 + airyGamma0) * (ε / (12 * (1 + airyGamma0))) = ε / 12 := by field_simp [h1g.ne']
    linarith
  set κ₂ := max κ₁ (((12 * (1 + airyGamma0) * (C_sq + 1)) / ε) ^ ((3 : ℝ) / 4))
  have hκ₁₂ : κ₁ ≤ κ₂ := le_max_left _ _
  have hκ₂_lt : (1 + airyGamma0) * κ₂ ^ (-(4 : ℝ) / 3) * C_sq < ε / 6 := by
    have hrp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _)
      (le_max_right κ₁ (((12 * (1 + airyGamma0) * (C_sq + 1)) / ε) ^ ((3 : ℝ) / 4)))
      (by norm_num : -(4 : ℝ) / 3 ≤ 0)
    rw [← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (-(4 : ℝ) / 3) = -1 by norm_num,
      Real.rpow_neg_one, inv_div] at hrp
    calc (1 + airyGamma0) * κ₂ ^ (-(4 : ℝ) / 3) * C_sq
        ≤ (1 + airyGamma0) * (ε / (12 * (1 + airyGamma0) * (C_sq + 1))) * C_sq := by gcongr
      _ = (ε / 12) * (C_sq / (C_sq + 1)) := by field_simp [h1g.ne']
      _ ≤ ε / 12 :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      _ < ε / 6 := by linarith
  obtain ⟨B, hB_nn, hB_bd⟩ :=
    exists_uniform_bound_integral_rpow_two_thirds_hopfShearPhiPolar_sub M_P hκ₁_pos hκ₁₂
  set K_err : ℝ := 59 * M_P * C_neg / 36 + M_P ^ 2 * (1 + C_sq) +
    (7 / 3) * (M_P + M_P * C_sq) + 2 * M_P * C_sq + 2 * B
  have hK_nn : 0 ≤ K_err := by positivity
  set k : ℝ := (1 / 2) * max 1 ((3 * (K_err + 1) / ε) ^ 3)
  refine ⟨k, by positivity, fun μ a b σ hμ ha_pos ha_le hσ hσ_le hk_bs hCsq hCneg ν hν hfst ↦ ?_⟩
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ := isProbabilityMeasure_radialMeasure μ ha_pos hσ
  have hbs_ge_max : max 1 ((3 * (K_err + 1) / ε) ^ 3) ≤ 2 * b * σ := by
    have hk2 : max 1 ((3 * (K_err + 1) / ε) ^ 3) = 2 * k := by dsimp [k]; ring
    linarith
  have h1_le_bs : 1 ≤ 2 * b * σ := (le_max_left _ _).trans hbs_ge_max
  have hbs_pos : 0 < 2 * b * σ := lt_of_lt_of_le zero_lt_one h1_le_bs
  have hb_pos : 0 < b := by nlinarith
  have ha_abs : |a| ≤ M_P := (abs_of_pos ha_pos).symm ▸ ha_le
  have h1 := abs_integral_hopfQ_sub_shearPhi_add_weight_le ha_pos.le hb_pos hσ (Or.inl ha_pos)
    hν hfst
  have h2 := hB_bd μ a b σ hμ ha_abs hb_pos hσ hσ_le (Or.inl ha_pos) hν hfst
  have hr2_rad := integrable_sq_radialMeasure μ ha_pos hσ
  have hr23_rad := integrable_rpow_radialMeasure_of_nonneg_a (μ := μ) hσ (Or.inl ha_pos)
    (by norm_num : -(2 : ℝ) < (2 : ℝ) / 3)
  have hI23_le := integral_rpow_two_thirds_le_one_add_sq hσ (Or.inl ha_pos) hCsq
  have hdiff_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |μ - a * r.1 ^ 2|) (radialMeasure μ a σ) :=
    ((integrable_const μ).sub (hr2_rad.const_mul a)).abs
  have hIdiff_le : (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) ≤
      M_P + M_P * C_sq := by
    have hm : (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) ≤
        ∫ r : Set.Ioi (0 : ℝ), (M_P + M_P * r.1 ^ 2) ∂(radialMeasure μ a σ) := by
      refine integral_mono hdiff_rad ((integrable_const M_P).add (hr2_rad.const_mul M_P)) fun r ↦ ?_
      have hs : |μ - a * r.1 ^ 2| ≤ |μ| + |a| * r.1 ^ 2 :=
        (abs_sub μ (a * r.1 ^ 2)).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg r.1)])
      nlinarith [sq_nonneg r.1]
    have heq : (∫ r : Set.Ioi (0 : ℝ), (M_P + M_P * r.1 ^ 2) ∂(radialMeasure μ a σ)) =
        M_P + M_P * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
      rw [integral_add (integrable_const M_P) (hr2_rad.const_mul M_P), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    exact hm.trans (heq ▸ by nlinarith)
  have hW_int := integrable_sq_mul_hopfShearWeightPolar_of_map_fst hb_pos hσ (Or.inl ha_pos) hfst
  have hIW_nn : 0 ≤ ∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν :=
    integral_nonneg fun p ↦ mul_nonneg (sq_nonneg p.1.1) (hopfShearWeightPolar_nonneg b σ p)
  have hIW_le : (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν) ≤ C_sq := by
    have hm := integral_mono hW_int (integrable_fst_of_map_fst hfst hr2_rad) fun p ↦
      mul_le_of_le_one_right (sq_nonneg p.1.1) (hopfShearWeightPolar_le_one b σ p)
    rw [integral_fst_of_map_fst hfst hr2_rad] at hm; exact hm.trans hCsq
  set P13 := (2 * b * σ) ^ ((1 : ℝ) / 3)
  set P23 := (2 * b * σ) ^ ((2 : ℝ) / 3)
  set P43 := (2 * b * σ) ^ ((4 : ℝ) / 3)
  have hP13_pos : 0 < P13 := Real.rpow_pos_of_pos hbs_pos _
  have hP23_pos : 0 < P23 := Real.rpow_pos_of_pos hbs_pos _
  have hP43_pos : 0 < P43 := Real.rpow_pos_of_pos hbs_pos _
  have hP13_le_23 : P13 ≤ P23 := Real.rpow_le_rpow_of_exponent_le h1_le_bs (by norm_num)
  have hP13_le_bs : P13 ≤ 2 * b * σ := by
    simpa [P13] using Real.rpow_le_rpow_of_exponent_le h1_le_bs (by norm_num : (1 : ℝ) / 3 ≤ 1)
  have hP13_le_43 : P13 ≤ P43 := Real.rpow_le_rpow_of_exponent_le h1_le_bs (by norm_num)
  have hP23_sq : P13 * P13 = P23 := by dsimp [P13, P23]; rw [← Real.rpow_add hbs_pos]; norm_num
  have hP13_23 : P13 * P23 = 2 * b * σ := by
    dsimp [P13, P23]; rw [← Real.rpow_add hbs_pos]; norm_num
  have hP13_ge : 3 * (K_err + 1) / ε ≤ P13 := by
    have hrp := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hbs_ge_max)
      (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrp
    exact hrp
  have hKerr_lt : K_err / P13 < ε / 3 := by
    have hinv : 1 / P13 ≤ ε / (3 * (K_err + 1)) := by
      simpa [one_div] using one_div_le_one_div_of_le (by positivity) hP13_ge
    simpa [div_eq_mul_inv] using mul_div_add_one_lt hK_nn (by norm_num : (0 : ℝ) < 3) hε hinv
  have h1_div : |(∫ p, hopfQ μ a b p ∂ν) -
      P23 * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
      2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)| / P23 ≤
      (59 * M_P * C_neg / 36) / P13 + (M_P ^ 2 * (1 + C_sq)) / (2 * b * σ) +
        ((7 / 3) * (M_P + M_P * C_sq)) / P23 := by
    have hd := div_le_div_of_nonneg_right h1 hP23_pos.le
    have hIneg_nn : 0 ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
      integral_nonneg fun r ↦ Real.rpow_nonneg r.2.le _
    have hI23_nn : 0 ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
      integral_nonneg fun r ↦ Real.rpow_nonneg r.2.le _
    have hIdiff_nn : 0 ≤ ∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ) :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have ht1 : (59 * σ * P13 / 36) *
        (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) / P23 ≤
        (59 * M_P * C_neg / 36) / P13 := by
      have heq1 : (59 * σ * P13 / 36) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) / P23 =
          (59 * σ * (∫ r : Set.Ioi (0 : ℝ),
              r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) / 36) / P13 := by
        rw [← hP23_sq]; field_simp [hP13_pos.ne']
      rw [heq1]; gcongr
    have ht2 : (a * σ / P13) *
        (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) / P23 ≤
        (M_P ^ 2 * (1 + C_sq)) / (2 * b * σ) := by
      have heq2 : (a * σ / P13) *
          (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) / P23 =
          (a * σ * (∫ r : Set.Ioi (0 : ℝ),
              r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))) / (2 * b * σ) := by
        rw [← hP13_23]; field_simp [hP13_pos.ne', hP23_pos.ne']
      rw [heq2]; gcongr; exact (mul_le_mul ha_le hσ_le hσ.le hM_P).trans_eq (sq M_P).symm
    have ht3 : (7 / 3) * (∫ r : Set.Ioi (0 : ℝ), |μ - a * r.1 ^ 2| ∂(radialMeasure μ a σ)) / P23 ≤
        ((7 / 3) * (M_P + M_P * C_sq)) / P23 := by gcongr
    rw [add_div, add_div] at hd; linarith
  have h_inv1 : 1 / P23 ≤ 1 / P13 := one_div_le_one_div_of_le hP13_pos hP13_le_23
  have h_inv2 : 1 / (2 * b * σ) ≤ 1 / P13 := one_div_le_one_div_of_le hP13_pos hP13_le_bs
  have h_inv4 : 1 / P43 ≤ 1 / P13 := one_div_le_one_div_of_le hP13_pos hP13_le_43
  have hsplit : (∫ p, hopfQ μ a b p ∂ν) / P23 -
      airyGamma0 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) =
      ((∫ p, hopfQ μ a b p ∂ν) - P23 * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
          2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23 -
        (2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23 +
        ((∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
          airyGamma0 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))) := by
    field_simp [hP23_pos.ne']; ring
  have hPhi_eq : (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
      airyGamma0 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) =
      ∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν := by
    have hPhi_int := integrable_rpow_two_thirds_mul_hopfShearPhiPolar_of_map_fst hb_pos hσ
      (Or.inl ha_pos) hfst
    have hr23_nu := integrable_fst_of_map_fst hfst hr23_rad
    have h1_sub := integral_sub hPhi_int (hr23_nu.const_mul airyGamma0)
    rw [integral_const_mul, integral_fst_of_map_fst hfst hr23_rad] at h1_sub
    rw [← h1_sub]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  have h2' : |∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| <
      (B / P23 + B / P43) + (ε / 6 + ε / 6) := by
    have hCsq_le : (1 + airyGamma0) * (κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * C_sq) <
        ε / 6 + ε / 6 := by
      rw [mul_add, ← mul_assoc]; exact add_lt_add hκ₁_lt hκ₂_lt
    have hr2_le : (1 + airyGamma0) * (κ₁ ^ ((2 : ℝ) / 3) +
        κ₂ ^ (-(4 : ℝ) / 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤
        (1 + airyGamma0) * (κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * C_sq) := by gcongr
    linarith
  have htri : |(∫ p, hopfQ μ a b p ∂ν) / P23 -
      airyGamma0 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))| ≤
      |(∫ p, hopfQ μ a b p ∂ν) - P23 * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
          2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)| / P23 +
        (2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23 +
        |∫ p, p.1.1 ^ ((2 : ℝ) / 3) * (hopfShearPhiPolar b σ p - airyGamma0) ∂ν| := by
    rw [hsplit, ← hPhi_eq]
    have t1 := abs_add_le
      (((∫ p, hopfQ μ a b p ∂ν) - P23 * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
          2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23 -
        (2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23)
      ((∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) -
        airyGamma0 * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)))
    have t2 := abs_sub
      (((∫ p, hopfQ μ a b p ∂ν) - P23 * (∫ p, p.1.1 ^ ((2 : ℝ) / 3) * hopfShearPhiPolar b σ p ∂ν) +
          2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23)
      ((2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23)
    rw [abs_div, abs_of_pos hP23_pos, abs_div, abs_of_pos hP23_pos, abs_of_nonneg (by positivity :
        0 ≤ 2 * a * ∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)] at t2
    linarith
  have hW_div : (2 * a * (∫ p, p.1.1 ^ 2 * hopfShearWeightPolar b σ p ∂ν)) / P23 ≤
      (2 * M_P * C_sq) / P23 := by gcongr
  have hsum_K : (59 * M_P * C_neg / 36) / P13 + (M_P ^ 2 * (1 + C_sq)) / (2 * b * σ) +
      ((7 / 3) * (M_P + M_P * C_sq)) / P23 + (2 * M_P * C_sq) / P23 + (B / P23 + B / P43) ≤
      K_err / P13 := by
    have s1 : (M_P ^ 2 * (1 + C_sq)) / (2 * b * σ) ≤ (M_P ^ 2 * (1 + C_sq)) / P13 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv2 (by positivity)
    have s2 : ((7 / 3) * (M_P + M_P * C_sq)) / P23 ≤ ((7 / 3) * (M_P + M_P * C_sq)) / P13 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv1 (by positivity)
    have s3 : (2 * M_P * C_sq) / P23 ≤ (2 * M_P * C_sq) / P13 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv1 (by positivity)
    have s4 : B / P23 ≤ B / P13 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv1 hB_nn
    have s5 : B / P43 ≤ B / P13 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv4 hB_nn
    dsimp only [K_err]
    rw [add_div, add_div, add_div, add_div, show (2 * B) / P13 = B / P13 + B / P13 by ring]
    linarith
  linarith

end Papers.arxiv_2312_03962

end
