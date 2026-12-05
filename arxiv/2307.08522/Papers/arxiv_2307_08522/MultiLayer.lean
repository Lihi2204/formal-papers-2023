module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08522.LowerLayer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Section 3: Multi-Layer Induction, $n \to \infty$ Convergence, and Non-Vacuity

Formalization of Section 3 Remark 3.5 ($n$-layer induction Eq. (3.6), Cauchy estimate, and
$n \to \infty$ uniform convergence, lines 308–324 of
`3D_wave_8_Aug-2023.tex`), Remark 3.6 (flat top surface and
equal layer densities, lines 333–335), and intended-domain non-vacuity on a genuinely
time-dependent two-layer $\beta$-plane wave flow (`arXiv:2307.08522v2`).

## Main declarations

* `Papers.«arxiv-2307.08522».multiLayerPressureFormula`
* `Papers.«arxiv-2307.08522».lowestLayerPressureSeq`
* `Papers.«arxiv-2307.08522».multiLayerPressureFormula_zero_succ_eq_lowestLayerPressureSeq`
* `Papers.«arxiv-2307.08522».remark34_multiLayer_solution`
* `Papers.«arxiv-2307.08522».remark34_lowestLayer_cauchy_bound`
* `Papers.«arxiv-2307.08522».remark34_lowestLayer_tendstoUniformly`
* `Papers.«arxiv-2307.08522».remark35_flatTop_equalDensity`
* `Papers.«arxiv-2307.08522».remark35_multiLayer_flow_flatTop_equalDensity`
* `Papers.«arxiv-2307.08522».exists_nonvacuous_timeDependent_twoLayerFlow`

## Source correspondence

* Section 3, Remark 3.5 (Eq. (3.6), lines 308–313 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».multiLayerPressureFormula`,
  `Papers.«arxiv-2307.08522».remark34_multiLayer_solution`.
* Section 3, Remark 3.5 ($n \to \infty$ Cauchy estimate and uniform convergence, lines 314–321 of
  `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».lowestLayerPressureSeq`,
  `Papers.«arxiv-2307.08522».remark34_lowestLayer_cauchy_bound`,
  `Papers.«arxiv-2307.08522».remark34_lowestLayer_tendstoUniformly`.
* Section 3, Remark 3.6 (flat top and equal density, lines 333–335 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».remark35_flatTop_equalDensity`,
  `Papers.«arxiv-2307.08522».remark35_multiLayer_flow_flatTop_equalDensity`.
* Intended-domain inhabitation of `IsTwoLayerBetaPlaneFlow` and bounded-$y$-derivative hypotheses:
  `Papers.«arxiv-2307.08522».exists_nonvacuous_timeDependent_twoLayerFlow`.

## Formalization notes

* In Remark 3.5 (Eq. (3.6), line 312 of `arXiv:2307.08522v2`), the vertical pressure term is
  written $+\rho_i k z$ rather than $-\rho_i k z$ due to the Section 3 sign discrepancy on $k$.
  Moreover, uniform convergence of $\{P_1^n\}_{n \ge 1}$ (lines 319–320) requires the vertical
  interface ordering $\eta_j \le \eta_{j+1}$ of the stratified multi-layer model so that the
  increment series $\sum_{j=n}^{m-1} |\eta_j - \eta_{j+1}|$ telescopes to $|\eta_m - \eta_n|$
  (disproved without ordering in `Errata.lean`).
* In Remark 3.6 (line 334 of `arXiv:2307.08522v2`), the common density factor $\rho_0$ is omitted
  from $P - P_{\mathrm{atm}}$ and the sign of $k$ is reversed; the exact identity
  $P_i(p, t) = -k \rho_0 (z - d_0) + P_{\mathrm{atm}}$ and
  $c_1(t) = P_{\mathrm{atm}}/\rho_0 + k d_0$ are proved in `remark35_flatTop_equalDensity` and
  `remark35_multiLayer_flow_flatTop_equalDensity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Explicit $n$-layer pressure formula and lowest-layer sequence -/

section PressureFormulas

/-- Explicit $n$-layer hydrostatic-rotational pressure formula Eq. (3.6) (Remark 3.5 of
`arXiv:2307.08522v2`, lines 311–313, with corrected vertical sign $-k$): in 0-based layer
`i : Fin n` bounded below by `surfaces i.castSucc` and above by `surfaces i.succ`,
$$P_i(p, t) = -\rho_i k z - \sum_{j = i}^{n - 2} k \rho_{j+1} (\eta_{j+1}(x, y, t) -
  \eta_{j+2}(x, y, t)) + k \rho_i \eta_{i+1}(x, y, t) + P_{\mathrm{atm}},$$
where $\eta_r(x, y, t) = \mathrm{surfaces}\,r\,x\,y\,t$ and $k = \mathrm{pressureCoeffK}$. -/
def multiLayerPressureFormula (n : ℕ) (Ω β R g P_atm : ℝ) (ρ : Fin n → ℝ)
    (surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (i : Fin n) (p : Vec3) (t : ℝ) : ℝ :=
  -ρ i * pressureCoeffK Ω β R g * p 2 -
    (∑ j ∈ Finset.Ico i.1 (n - 1),
      if hj : j + 1 < n then
        pressureCoeffK Ω β R g * ρ ⟨j + 1, hj⟩ *
          (surfaces ⟨j + 1, Nat.lt_succ_of_lt hj⟩ (p 0) (p 1) t -
            surfaces ⟨j + 2, Nat.succ_lt_succ hj⟩ (p 0) (p 1) t)
      else 0) +
    pressureCoeffK Ω β R g * ρ i * surfaces i.succ (p 0) (p 1) t + P_atm

lemma multiLayerPressureFormula_def (n : ℕ) (Ω β R g P_atm : ℝ) (ρ : Fin n → ℝ)
    (surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ) (i : Fin n) (p : Vec3) (t : ℝ) :
    multiLayerPressureFormula n Ω β R g P_atm ρ surfaces i p t =
      -ρ i * pressureCoeffK Ω β R g * p 2 -
        (∑ j ∈ Finset.Ico i.1 (n - 1),
          if hj : j + 1 < n then
            pressureCoeffK Ω β R g * ρ ⟨j + 1, hj⟩ *
              (surfaces ⟨j + 1, Nat.lt_succ_of_lt hj⟩ (p 0) (p 1) t -
                surfaces ⟨j + 2, Nat.succ_lt_succ hj⟩ (p 0) (p 1) t)
          else 0) +
        pressureCoeffK Ω β R g * ρ i * surfaces i.succ (p 0) (p 1) t + P_atm := by
  unfold multiLayerPressureFormula; rfl

/-- Sequence $\{P_1^n(p, t)\}_{n \ge 0}$ of lowest-layer pressures as the number of upper fluid
layers grows (`arXiv:2307.08522v2`, Section 3, Remark 3.5, lines 314–320), where $\eta_j$ denotes
the $j$-th interface above the bottom layer. -/
def lowestLayerPressureSeq (Ω β R g P_atm : ℝ) (ρ : ℕ → ℝ)
    (η : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (p : Vec3) (t : ℝ) : ℝ :=
  -ρ 0 * pressureCoeffK Ω β R g * p 2 +
    ρ 0 * pressureCoeffK Ω β R g * η 0 (p 0) (p 1) t + P_atm -
    pressureCoeffK Ω β R g *
      ∑ j ∈ Finset.range n, ρ (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t)

lemma lowestLayerPressureSeq_def (Ω β R g P_atm : ℝ) (ρ : ℕ → ℝ)
    (η : ℕ → ℝ → ℝ → ℝ → ℝ) (n : ℕ) (p : Vec3) (t : ℝ) :
    lowestLayerPressureSeq Ω β R g P_atm ρ η n p t =
      -ρ 0 * pressureCoeffK Ω β R g * p 2 +
        ρ 0 * pressureCoeffK Ω β R g * η 0 (p 0) (p 1) t + P_atm -
        pressureCoeffK Ω β R g *
          ∑ j ∈ Finset.range n, ρ (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t) := by
  unfold lowestLayerPressureSeq; rfl

/-- In an $(n + 1)$-layer stratified flow whose internal/upper interfaces `surfaces (j + 1)`
agree with `η j` for `j ≤ n`, the bottom-layer formula `multiLayerPressureFormula` (`i = 0`)
equals `lowestLayerPressureSeq` at index `n`. -/
theorem multiLayerPressureFormula_zero_succ_eq_lowestLayerPressureSeq
    (n : ℕ) (Ω β R g P_atm : ℝ) (ρ_fin : Fin (n + 1) → ℝ) (ρ_nat : ℕ → ℝ)
    (surfaces : Fin (n + 2) → ℝ → ℝ → ℝ → ℝ) (η : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hρ : ∀ j : Fin (n + 1), ρ_fin j = ρ_nat j.1)
    (hη : ∀ j : Fin (n + 1), surfaces j.succ = η j.1) (p : Vec3) (t : ℝ) :
    multiLayerPressureFormula (n + 1) Ω β R g P_atm ρ_fin surfaces ⟨0, Nat.succ_pos n⟩ p t =
      lowestLayerPressureSeq Ω β R g P_atm ρ_nat η n p t := by
  rw [multiLayerPressureFormula_def, lowestLayerPressureSeq_def,
    Nat.add_sub_cancel n 1, Nat.Ico_zero_eq_range]
  have hsum : (∑ j ∈ Finset.range n,
      if hj : j + 1 < n + 1 then
        pressureCoeffK Ω β R g * ρ_fin ⟨j + 1, hj⟩ *
          (surfaces ⟨j + 1, Nat.lt_succ_of_lt hj⟩ (p 0) (p 1) t -
            surfaces ⟨j + 2, Nat.succ_lt_succ hj⟩ (p 0) (p 1) t)
      else 0) =
      pressureCoeffK Ω β R g *
        ∑ j ∈ Finset.range n, ρ_nat (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hj1 : j + 1 < n + 1 := Nat.succ_lt_succ hj_lt
    have hs1 : surfaces ⟨j + 1, Nat.lt_succ_of_lt hj1⟩ = η j := hη ⟨j, Nat.lt_succ_of_lt hj_lt⟩
    have hs2 : surfaces ⟨j + 2, Nat.succ_lt_succ hj1⟩ = η (j + 1) := hη ⟨j + 1, hj1⟩
    simp only [hj1, ↓reduceDIte, hρ ⟨j + 1, hj1⟩, hs1, hs2]; ring
  rw [hρ ⟨0, Nat.succ_pos n⟩, hη ⟨0, Nat.succ_pos n⟩, hsum]; ring

end PressureFormulas

/-! ### Private helpers for Remark 3.5 induction -/

private lemma eq_zero_of_linear_bdd {A C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ y : ℝ, |A * y| < C) :
    A = 0 := by
  by_contra hA; have hA_pos : 0 < |A| := abs_pos.mpr hA
  have hy_pos : 0 < (C + 1) / |A| := div_pos (by linarith) hA_pos
  have h := hbdd ((C + 1) / |A|)
  rw [abs_mul, abs_of_pos hy_pos, mul_div_cancel₀ _ hA_pos.ne'] at h; linarith

private lemma fderiv2_eq_zero_of_basis {f : ℝ × ℝ → ℝ} {w : ℝ × ℝ}
    (h0 : fderiv ℝ f w (1, 0) = 0) (h1 : fderiv ℝ f w (0, 1) = 0) : fderiv ℝ f w = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, h0, h1]; simp

private lemma isPathConnected_vertSlice {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (h_low : Continuous fun y : ℝ ↦ η_low 0 y t)
    (h_high : Continuous fun y : ℝ ↦ η_high 0 y t)
    (hlt : ∀ y : ℝ, η_low 0 y t < η_high 0 y t) :
    IsPathConnected {w : ℝ × ℝ | η_low 0 w.1 t < w.2 ∧ w.2 < η_high 0 w.1 t} := by
  let S := {w : ℝ × ℝ | η_low 0 w.1 t < w.2 ∧ w.2 < η_high 0 w.1 t}
  let mid : ℝ → ℝ := fun y ↦ (η_low 0 y t + η_high 0 y t) / 2
  have hmid_mem : ∀ y : ℝ, (y, mid y) ∈ S := fun y ↦ by
    have h := hlt y; simp only [S, mem_ofPred_eq, mid]; constructor <;> linarith
  refine ⟨(0, mid 0), hmid_mem 0, fun {q} hq ↦ ?_⟩
  have h_vert : JoinedIn S (q.1, mid q.1) q := by
    refine JoinedIn.of_segment_subset ?_; rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hm := hmid_mem q.1
    have hseg : ∀ c : ℝ, a * c + b * c = c := fun c ↦ by rw [← add_mul, hab, one_mul]
    simp only [S, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hseg q.1] at hm hq ⊢
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, zero_mul, zero_add, hb1, one_mul]; exact hq
    · constructor
      · rw [← hseg (η_low 0 q.1 t)]; exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hm.1 ha_pos) (mul_le_mul_of_nonneg_left hq.1.le hb)
      · rw [← hseg (η_high 0 q.1 t)]; exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hm.2 ha_pos) (mul_le_mul_of_nonneg_left hq.2.le hb)
  have hmid_cont : Continuous mid := (h_low.add h_high).div_const 2
  have h_horiz : JoinedIn S (0, mid 0) (q.1, mid q.1) :=
    ⟨⟨⟨fun s : unitInterval ↦ ((s : ℝ) * q.1, mid ((s : ℝ) * q.1)),
      (continuous_subtype_val.mul continuous_const).prodMk
        (hmid_cont.comp (continuous_subtype_val.mul continuous_const))⟩, by simp, by simp⟩,
      fun s ↦ hmid_mem ((s : ℝ) * q.1)⟩
  exact h_horiz.trans h_vert

private lemma eq_on_layerClosure_of_eqOn {α : Type*} [TopologicalSpace α] [T2Space α]
    {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {f g : Vec3 → α}
    (hlt : ∀ x y : ℝ, η_low x y t < η_high x y t)
    (hf : ContinuousOn f (layerClosure η_low η_high t))
    (hg : ContinuousOn g (layerClosure η_low η_high t))
    (heq : ∀ p ∈ layerDomain η_low η_high t, f p = g p) :
    ∀ p ∈ layerClosure η_low η_high t, f p = g p := fun p hp ↦ by
  have : (𝓝[layerDomain η_low η_high t] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (layerClosure_subset_closure_layerDomain hlt hp)
  have hsub : layerDomain η_low η_high t ⊆ layerClosure η_low η_high t :=
    fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hf p hp).mono_left (nhdsWithin_mono p hsub))
    ((hg p hp).mono_left (nhdsWithin_mono p hsub)) (eventually_nhdsWithin_of_forall heq)

private lemma upperLayer_zonal_speed_of_affVel {Ω β R g ρ : ℝ} {Λ : Vec3} {I : Set ℝ}
    {η_low η_high : ℝ → ℝ → ℝ → ℝ} {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    {a b : ℝ → ℝ} (hβ : β ≠ 0)
    (hlow_cont : Continuous fun q : ℝ × ℝ × ℝ ↦ η_low q.1 q.2.1 q.2.2)
    (hhigh_cont : Continuous fun q : ℝ × ℝ × ℝ ↦ η_high q.1 q.2.1 q.2.2)
    (hlt : ∀ t ∈ I, ∀ x y : ℝ, η_low x y t < η_high x y t)
    (hEuler : IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain η_low η_high) vel P)
    (hP_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure η_low η_high t))
    (ha : ∀ t ∈ I, DifferentiableAt ℝ a t) (hb : ∀ t ∈ I, DifferentiableAt ℝ b t)
    (hvel : ∀ t ∈ I, ∀ p ∈ layerDomain η_low η_high t,
      vel p t 0 = a t ∧ vel p t 1 = 2 * Ω * Λ 0 / β ∧ vel p t 2 = b t - Λ 1 * p 0 + Λ 0 * p 1)
    (hη_high_bdd : HasBoundedYDeriv η_high I)
    (hP_bdd : HasBoundedSurfacePressureYDeriv P η_high I) :
    ∀ t ∈ I, a t = -(Ω ^ 2 / β) := by
  intro t ht; have hρ : 0 < ρ := hEuler.1
  obtain ⟨_, hOpenST, _, hspace, hmom⟩ := isBetaPlaneEulerOn_iff_coords.mp hEuler
  have hlow_y : Continuous fun y : ℝ ↦ η_low 0 y t :=
    hlow_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hhigh_y : Continuous fun y : ℝ ↦ η_high 0 y t :=
    hhigh_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  let S : Set (ℝ × ℝ) := {w : ℝ × ℝ | η_low 0 w.1 t < w.2 ∧ w.2 < η_high 0 w.1 t}
  have hS_open : IsOpen S := (isOpen_lt (hlow_y.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hhigh_y.comp continuous_fst))
  have hS_conn : IsConnected S :=
    (isPathConnected_vertSlice hlow_y hhigh_y (fun y ↦ hlt t ht 0 y)).isConnected
  let A : ℝ := -ρ * (Ω ^ 2 + β * a t)
  let B : ℝ := -ρ * (deriv b t - Λ 1 * a t + Λ 0 * (2 * Ω * Λ 0 / β) - 2 * Ω * a t - Ω ^ 2 * R + g)
  let Ψ : ℝ × ℝ → ℝ := fun w ↦ P (spatialPos 0 w.1 w.2) t - (A / 2 * (w.1 * w.1) + B * w.2)
  have hΨ_const : ∀ w ∈ S, Ψ w = Ψ hS_conn.nonempty.some := by
    obtain ⟨hD_open, _, hP_cd⟩ := hspace t ht
    have hemb : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ spatialPos 0 r.1 r.2) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i <;> [exact contDiff_const; exact contDiff_fst; exact contDiff_snd]
    have hP_slice : DifferentiableOn ℝ (fun w : ℝ × ℝ ↦ P (spatialPos 0 w.1 w.2) t) S :=
      fun w hw ↦ ((hP_cd.contDiffAt (hD_open.mem_nhds hw)).differentiableAt
        (by norm_num)).comp_differentiableWithinAt w
        ((hemb.differentiable (by simp)) w).differentiableWithinAt
    have hpoly_diff : Differentiable ℝ (fun w : ℝ × ℝ ↦ A / 2 * (w.1 * w.1) + B * w.2) :=
      ((differentiable_const (A / 2)).mul
        ((differentiable_fst (𝕜 := ℝ)).mul (differentiable_fst (𝕜 := ℝ)))).add
        ((differentiable_const B).mul differentiable_snd)
    intro w hw
    refine IsOpen.is_const_of_fderiv_eq_zero hS_open hS_conn.isPreconnected
      (hP_slice.sub hpoly_diff.differentiableOn) (fun u hu ↦ ?_) hw hS_conn.nonempty.some_mem
    set p : Vec3 := spatialPos 0 u.1 u.2
    have hp : p ∈ layerDomain η_low η_high t := hu
    have hp_nhds : layerDomain η_low η_high t ∈ 𝓝 p := hD_open.mem_nhds hp
    have hP_at : DifferentiableAt ℝ (fun q ↦ P q t) p :=
      (hP_cd.contDiffAt hp_nhds).differentiableAt (by norm_num)
    have h1_ev : (fun q ↦ vel q t 1) =ᶠ[𝓝 p] fun _ ↦ 2 * Ω * Λ 0 / β := by
      filter_upwards [hp_nhds] with q hq; exact (hvel t ht q hq).2.1
    have h2_ev : (fun q ↦ vel q t 2) =ᶠ[𝓝 p] fun q ↦ b t - Λ 1 * q 0 + Λ 0 * q 1 := by
      filter_upwards [hp_nhds] with q hq; exact (hvel t ht q hq).2.2
    have hslice_open : IsOpen {s : ℝ | (p, s) ∈ layerSpacetime I (layerDomain η_low η_high)} :=
      hOpenST.preimage (continuous_const.prodMk continuous_id)
    have hvel_s_ev : (fun s ↦ vel p s) =ᶠ[𝓝 t]
        fun s ↦ spatialPos (a s) (2 * Ω * Λ 0 / β) (b s - Λ 1 * p 0 + Λ 0 * p 1) := by
      filter_upwards [hslice_open.mem_nhds (mem_layerSpacetime_iff.mpr ⟨ht, hp⟩)] with s hs
      rw [mem_layerSpacetime_iff] at hs; have hv := hvel s hs.1 p hs.2
      ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2]
    have hvel_hd : HasDerivAt
        (fun s ↦ spatialPos (a s) (2 * Ω * Λ 0 / β) (b s - Λ 1 * p 0 + Λ 0 * p 1))
        (spatialPos (deriv a t) 0 (deriv b t)) t := by
      have ha' := ((ha t ht).hasDerivAt).smul_const (single (0 : Fin 3) (1 : ℝ) : Vec3)
      have hb' := (((hb t ht).hasDerivAt.sub_const (Λ 1 * p 0)).add_const (Λ 0 * p 1)).smul_const
        (single (2 : Fin 3) (1 : ℝ) : Vec3)
      have hfn : (fun s ↦ spatialPos (a s) (2 * Ω * Λ 0 / β) (b s - Λ 1 * p 0 + Λ 0 * p 1)) =
          (fun s ↦ a s • (single (0 : Fin 3) (1 : ℝ) : Vec3) +
            (b s - Λ 1 * p 0 + Λ 0 * p 1) • (single (2 : Fin 3) (1 : ℝ) : Vec3)) +
            fun _ ↦ (2 * Ω * Λ 0 / β) • (single (1 : Fin 3) (1 : ℝ) : Vec3) := by
        ext s i; fin_cases i <;> simp [spatialPos_def]
      rw [hfn]; convert (ha'.add hb').add_const _ using 1
      ext i; fin_cases i <;> simp [spatialPos_def]
    have hderiv_t : deriv (fun s ↦ vel p s) t = spatialPos (deriv a t) 0 (deriv b t) := by
      rw [hvel_s_ev.deriv_eq, hvel_hd.deriv]
    have h2_fd : ∀ j : Fin 3, fderiv ℝ (fun q ↦ vel q t 2) p (single j 1) =
        if j = 0 then -Λ 1 else if j = 1 then Λ 0 else 0 := fun j ↦ by
      have hfn : (fun q : Vec3 ↦ b t - Λ 1 * q 0 + Λ 0 * q 1) =
          (((fun _ : Vec3 ↦ b t) + fun q : Vec3 ↦ (-Λ 1) * (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) q) +
            fun q : Vec3 ↦ Λ 0 * (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) q) := by
        ext q; dsimp only [proj]; simp; ring
      have hd := ((hasFDerivAt_const (b t) p).add
        ((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (-Λ 1))).add
        ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ 0))
      rw [h2_ev.fderiv_eq, hfn, hd.fderiv]; fin_cases j <;> simp
    obtain ⟨_, _, hm1, hm2⟩ := hmom t ht p hp
    rw [hderiv_t, (hvel t ht p hp).1, (hvel t ht p hp).2.1] at hm1 hm2
    rw [h1_ev.fderiv_eq] at hm1; rw [h2_fd 0, h2_fd 1, h2_fd 2] at hm2
    simp only [spatialPos_apply_one, spatialPos_apply_two, fderiv_const_apply, zero_apply,
      mul_zero, add_zero, one_ne_zero, Fin.reduceEq, ↓reduceIte, p] at hm1 hm2
    have hPy : fderiv ℝ (fun q ↦ P q t) p (single 1 1) = A * u.1 := by
      have := congr_arg (fun x ↦ -ρ * x) hm1; field_simp [hρ.ne'] at this; dsimp only [A]; linarith
    have hPz : fderiv ℝ (fun q ↦ P q t) p (single 2 1) = B := by
      have h1 : deriv b t - Λ 1 * a t + Λ 0 * (2 * Ω * Λ 0 / β) - 2 * Ω * a t - Ω ^ 2 * R + g =
          -(ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 2 1)) := by linarith [hm2]
      have h2 := congr_arg (fun x ↦ -ρ * x) h1; dsimp only [B]; rw [h2]; field_simp [hρ.ne']
    have hd_emb : HasFDerivAt (fun r : ℝ × ℝ ↦ spatialPos 0 r.1 r.2)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (single (1 : Fin 3) (1 : ℝ) : Vec3) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (single (2 : Fin 3) (1 : ℝ) : Vec3)) u := by
      have hfn : (fun r : ℝ × ℝ ↦ spatialPos 0 r.1 r.2) = fun r : ℝ × ℝ ↦
          r.1 • (single (1 : Fin 3) (1 : ℝ) : Vec3) +
            r.2 • (single (2 : Fin 3) (1 : ℝ) : Vec3) := by
        ext r i; fin_cases i <;> simp [spatialPos_def]
      rw [hfn]; exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := u)).smul_const _).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := u)).smul_const _)
    have hd_poly : HasFDerivAt (fun r : ℝ × ℝ ↦ A / 2 * (r.1 * r.1) + B * r.2)
        ((A / 2) • (u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          B • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
      (((hasFDerivAt_fst.mul hasFDerivAt_fst).const_mul (A / 2)).add (hasFDerivAt_snd.const_mul B))
    have hΨ_fn : ((fun w : ℝ × ℝ ↦ P (spatialPos 0 w.1 w.2) t) -
        fun w : ℝ × ℝ ↦ A / 2 * (w.1 * w.1) + B * w.2) =
        ((fun q ↦ P q t) ∘ fun r : ℝ × ℝ ↦ spatialPos 0 r.1 r.2) -
        fun r : ℝ × ℝ ↦ A / 2 * (r.1 * r.1) + B * r.2 := rfl
    have hP_u : HasFDerivAt (fun q ↦ P q t) (fderiv ℝ (fun q ↦ P q t) p) (spatialPos 0 u.1 u.2) :=
      hP_at.hasFDerivAt
    have hc := (hP_u.comp u hd_emb).sub hd_poly
    have hfst1 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = 1 := rfl
    have hsnd1 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 0 := rfl
    have hfst2 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = 0 := rfl
    have hsnd2 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 := rfl
    apply fderiv2_eq_zero_of_basis
    · rw [hΨ_fn, hc.fderiv]; simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        hfst1, hsnd1, one_smul, zero_smul, add_zero]; rw [hPy]; ring
    · rw [hΨ_fn, hc.fderiv]; simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        hfst2, hsnd2, zero_smul, one_smul, zero_add]; rw [hPz]; ring
  set C₀ : ℝ := Ψ hS_conn.nonempty.some
  have hP_top_y : ∀ y : ℝ,
      P (spatialPos 0 y (η_high 0 y t)) t = A / 2 * (y * y) + B * η_high 0 y t + C₀ := by
    intro y; let m : ℝ := (η_low 0 y t + η_high 0 y t) / 2; have hlt_y := hlt t ht 0 y
    let seq : ℕ → Vec3 := fun k ↦
      spatialPos 0 y ((1 - ((k : ℝ) + 2)⁻¹) * η_high 0 y t + ((k : ℝ) + 2)⁻¹ * m)
    have hseq_mem : ∀ k : ℕ, seq k ∈ layerDomain η_low η_high t := fun k ↦ by
      have hr0 : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hr1 : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      have h1r0 : 0 < 1 - ((k : ℝ) + 2)⁻¹ := sub_pos.mpr hr1
      simp only [mem_layerDomain_iff, seq, spatialPos_apply_zero, spatialPos_apply_one,
        spatialPos_apply_two, m]; exact ⟨by nlinarith, by nlinarith⟩
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    have hz_tend : Filter.Tendsto
        (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) * η_high 0 y t + ((k : ℝ) + 2)⁻¹ * m)
        Filter.atTop (nhds (η_high 0 y t)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
        (tendsto_const_nhds (x := η_high 0 y t))).add (hinv.mul (tendsto_const_nhds (x := m)))
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (spatialPos 0 y (η_high 0 y t))) := by
      refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i <;> [exact tendsto_const_nhds; exact tendsto_const_nhds; exact hz_tend]
    have hP_tend : Filter.Tendsto (fun k ↦ P (seq k) t) Filter.atTop
        (nhds (P (spatialPos 0 y (η_high 0 y t)) t)) :=
      (hP_cont t ht _ ⟨hlt_y.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Filter.Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1.le, (hseq_mem k).2.le⟩))
    have heq_k : (fun k : ℕ ↦ P (seq k) t) = fun k : ℕ ↦ A / 2 * (y * y) +
        B * ((1 - ((k : ℝ) + 2)⁻¹) * η_high 0 y t + ((k : ℝ) + 2)⁻¹ * m) + C₀ := by
      ext k; have hw : (y, (1 - ((k : ℝ) + 2)⁻¹) * η_high 0 y t + ((k : ℝ) + 2)⁻¹ * m) ∈ S :=
        hseq_mem k
      have hc := hΨ_const _ hw; dsimp only [seq, Ψ, C₀] at hc ⊢; linarith
    rw [heq_k] at hP_tend
    exact tendsto_nhds_unique hP_tend (((tendsto_const_nhds (x := A / 2 * (y * y))).add
      ((tendsto_const_nhds (x := B)).mul hz_tend)).add (tendsto_const_nhds (x := C₀)))
  obtain ⟨hη_diff, M_η, _, hη_M⟩ := hη_high_bdd t ht
  obtain ⟨_, M_P, _, hP_M⟩ := hP_bdd t ht
  have hderiv_y : ∀ y : ℝ, deriv (fun s ↦ P (spatialPos 0 s (η_high 0 s t)) t) y =
      A * y + B * deriv (fun s ↦ η_high 0 s t) y := fun y ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ A / 2 * (s * s)) (A / 2 * (1 * y + y * 1)) y :=
      ((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul (A / 2)
    have hd2 : HasDerivAt (fun s : ℝ ↦ B * η_high 0 s t) (B * deriv (fun s ↦ η_high 0 s t) y) y :=
      ((hη_diff 0 y).hasDerivAt).const_mul B
    rw [funext hP_top_y, ((hd1.fun_add hd2).add_const C₀).deriv]; ring
  have hlin_bdd : ∀ y : ℝ, |A * y| < M_P + |B| * M_η + 1 := fun y ↦ by
    have hp := hP_M 0 y; rw [hderiv_y y] at hp
    have htri : |A * y| ≤ |A * y + B * deriv (fun s ↦ η_high 0 s t) y| +
        |B * deriv (fun s ↦ η_high 0 s t) y| := by
      calc |A * y| = |(A * y + B * deriv (fun s ↦ η_high 0 s t) y) -
            B * deriv (fun s ↦ η_high 0 s t) y| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have hb_term := mul_le_mul_of_nonneg_left (hη_M 0 y).le (abs_nonneg B)
    rw [← abs_mul] at hb_term; linarith
  have hA0 : A = 0 := eq_zero_of_linear_bdd (by positivity) hlin_bdd
  have hsum : Ω ^ 2 + β * a t = 0 := (mul_eq_zero.mp hA0).resolve_left (neg_ne_zero.mpr hρ.ne')
  field_simp [hβ]; linarith

private lemma upperLayer_step_solution {Ω β R g ρ : ℝ} {Λ : Vec3} {I : Set ℝ}
    {η_low η_high : ℝ → ℝ → ℝ → ℝ} {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    (hI_ne : I.Nonempty) (hβ : β ≠ 0) (hα : Λ 1 + 2 * Ω ≠ 0)
    (hlow_cont : Continuous fun q : ℝ × ℝ × ℝ ↦ η_low q.1 q.2.1 q.2.2)
    (hhigh_cont : Continuous fun q : ℝ × ℝ × ℝ ↦ η_high q.1 q.2.1 q.2.2)
    (hlt : ∀ t ∈ I, ∀ x y : ℝ, η_low x y t < η_high x y t)
    (hEuler : IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain η_low η_high) vel P)
    (hVort : HasConstantVorticityOn Λ I (layerDomain η_low η_high) vel)
    (hvel_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ vel p t) (layerClosure η_low η_high t))
    (hP_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure η_low η_high t))
    (hη_low_bdd : HasBoundedYDeriv η_low I) (hη_high_bdd : HasBoundedYDeriv η_high I)
    (hP_bdd : HasBoundedSurfacePressureYDeriv P η_high I)
    (hkin_high : HasInterfaceKinematicBC η_low I vel)
    (hkin_low_zonal : ∀ t ∈ I, ∀ x y : ℝ,
      deriv (fun s ↦ η_low x y s) t + (-(Ω ^ 2 / β)) * deriv (fun s ↦ η_low s y t) x = 0) :
    Λ = 0 ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t, vel p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    ∃ c : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t,
      P p t = ρ * (-pressureCoeffK Ω β R g * p 2 + c t) := by
  have hlow_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η_low q.1 q.2 t := fun t ↦
    hlow_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hhigh_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η_high q.1 q.2 t := fun t ↦
    hhigh_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨a, b, hvel⟩ := constantVorticity_velocity_structure hEuler.2.1
    (fun t _ ↦ isOpen_layerDomain (hlow_slice t) (hhigh_slice t))
    (fun t ht ↦ isConnected_layerDomain (hlow_slice t) (hhigh_slice t) (hlt t ht))
    hEuler.2.2.1 (fun t ht ↦ (hEuler.2.2.2.1 t ht).2.1)
    hVort (hEuler.isLinearizedVorticityPDEOn hVort) hβ hα
  have hclosure_vel : ∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t,
      vel p t = spatialPos (a t) (2 * Ω * Λ 0 / β) (b t - Λ 1 * p 0 + Λ 0 * p 1) := by
    intro t ht
    have haff_cont : Continuous
        (fun q : Vec3 ↦ spatialPos (a t) (2 * Ω * Λ 0 / β) (b t - Λ 1 * q 0 + Λ 0 * q 1)) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_const
      · exact (continuous_const.sub
          (continuous_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).add
          (continuous_const.mul (proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
    refine eq_on_layerClosure_of_eqOn (hlt t ht) (hvel_cont t ht) haff_cont.continuousOn
      fun p hp ↦ ?_
    have hv := (hvel t ht).2.2.2 p hp; ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2]
  have ha_eq : ∀ t ∈ I, a t = -(Ω ^ 2 / β) :=
    upperLayer_zonal_speed_of_affVel hβ hlow_cont hhigh_cont hlt hEuler hP_cont
      (fun t ht ↦ (hvel t ht).1) (fun t ht ↦ (hvel t ht).2.1)
      (fun t ht ↦ (hvel t ht).2.2.2) hη_high_bdd hP_bdd
  have haff_zero : ∀ t ∈ I, b t = 0 ∧ Λ 0 = 0 ∧ Λ 1 = 0 := fun t ht ↦ by
    obtain ⟨_, M, _, hM⟩ := hη_low_bdd t ht
    have hkin_aff : ∀ x y : ℝ,
        (2 * Ω * Λ 0 / β) * deriv (fun s ↦ η_low x s t) y = b t - Λ 1 * x + Λ 0 * y := by
      intro x y; obtain ⟨_, _, _, hbc⟩ := hkin_high t ht x y
      rw [hclosure_vel t ht _ ⟨le_rfl, (hlt t ht x y).le⟩, ha_eq t ht] at hbc
      simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two] at hbc
      have hbot := hkin_low_zonal t ht x y; linarith
    set C : ℝ := |2 * Ω * Λ 0 / β| * M + 1
    have hbdd_xy : ∀ x y : ℝ, |b t - Λ 1 * x + Λ 0 * y| < C := fun x y ↦ by
      rw [← hkin_aff x y, abs_mul]
      have h1 := mul_le_mul_of_nonneg_left (hM x y).le (abs_nonneg (2 * Ω * Λ 0 / β))
      dsimp only [C]; linarith
    have hΛ1 : Λ 1 = 0 := by
      refine eq_zero_of_linear_bdd (by positivity : 0 ≤ C + |b t|) fun x ↦ ?_
      have h1 := hbdd_xy x 0; simp only [mul_zero, add_zero] at h1
      have htri : |Λ 1 * x| ≤ |b t - Λ 1 * x| + |b t| := by
        calc |Λ 1 * x| = |b t - (b t - Λ 1 * x)| := by congr 1; ring
          _ ≤ |b t| + |b t - Λ 1 * x| := abs_sub _ _
          _ = _ := add_comm _ _
      linarith
    have hΛ0 : Λ 0 = 0 := by
      refine eq_zero_of_linear_bdd (by positivity : 0 ≤ C + |b t|) fun y ↦ ?_
      have h1 := hbdd_xy 0 y; simp only [mul_zero, sub_zero] at h1
      have htri : |Λ 0 * y| ≤ |b t + Λ 0 * y| + |b t| := by
        calc |Λ 0 * y| = |(b t + Λ 0 * y) - b t| := by congr 1; ring
          _ ≤ |b t + Λ 0 * y| + |b t| := abs_sub _ _
      linarith
    have hb0 : b t = 0 := by
      have h00 := hkin_aff 0 0; rw [hΛ0, hΛ1] at h00; simp at h00; exact h00.symm
    exact ⟨hb0, hΛ0, hΛ1⟩
  obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨_, hΛ0, hΛ1⟩ := haff_zero t₀ ht₀
  have hΛ2 : Λ 2 = 0 := (hvel t₀ ht₀).2.2.1
  have hvel_zonal : ∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t,
      vel p t = spatialPos (-(Ω ^ 2 / β)) 0 0 := fun t ht p hp ↦ by
    obtain ⟨hb0, _, _⟩ := haff_zero t ht
    rw [hclosure_vel t ht p hp, ha_eq t ht, hb0, hΛ0, hΛ1]; simp
  obtain ⟨c, hc⟩ := zonalFlow_pressure_quadratic_on_layerClosure hEuler
    (fun t _ ↦ hlow_slice t) (fun t _ ↦ hhigh_slice t) hlt hP_cont
    (fun _ _ ↦ differentiableAt_const _)
    (fun t ht p hp ↦ hvel_zonal t ht p ⟨hp.1.le, hp.2.le⟩)
  refine ⟨by ext i; fin_cases i <;> simp [hΛ0, hΛ1, hΛ2], hvel_zonal, c, fun t ht p hp ↦ ?_⟩
  rw [hc t ht p hp, deriv_const, pressureCoeffK_def]; congr 1; field_simp [hβ]; ring

/-! ### 2. Remark 3.5: $n$-layer induction, Cauchy estimate, and uniform convergence -/

section Remark34

/-- Remark 3.5 of `arXiv:2307.08522v2` (Section 3, lines 308–313, Eq. (3.6)): in a
stratified $n$-layer ($n \ge 1$) $\beta$-plane constant-vorticity water wave flow over a flat bed
with bounded $y$-derivatives of all interfaces and surface pressure traces, induction from bottom
to top establishes $\Lambda_i = 0$ and $u_i = (-\Omega^2/\beta, 0, 0)$ in every layer, and
downward induction from the atmospheric top surface yields the explicit multi-layer pressure
formula `multiLayerPressureFormula` throughout every layer closure. -/
theorem remark34_multiLayer_solution {n : ℕ} {hn : 1 ≤ n} {Ω β R g d P_atm : ℝ}
    {ρ : Fin n → ℝ} {Λ : Fin n → Vec3} {I : Set ℝ}
    {surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ}
    {vel : Fin n → Vec3 → ℝ → Vec3} {P : Fin n → Vec3 → ℝ → ℝ}
    (hflow : IsMultiLayerBetaPlaneFlow n hn Ω β R g d P_atm ρ Λ I surfaces vel P)
    (hsurf_bdd : ∀ j : Fin (n + 1), HasBoundedYDeriv (surfaces j) I)
    (hP_bdd : ∀ i : Fin n, HasBoundedSurfacePressureYDeriv (P i) (surfaces i.succ) I) :
    (∀ i : Fin n, Λ i = 0) ∧
    (∀ i : Fin n, ∀ t ∈ I, ∀ p ∈ layerClosure (surfaces i.castSucc) (surfaces i.succ) t,
      vel i p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    (∀ i : Fin n, ∀ t ∈ I, ∀ p ∈ layerClosure (surfaces i.castSucc) (surfaces i.succ) t,
      P i p t = multiLayerPressureFormula n Ω β R g P_atm ρ surfaces i p t) := by
  rw [isMultiLayerBetaPlaneFlow_iff] at hflow
  obtain ⟨hI_open, hI_ne, hβ, hbed, hsurf_cont, hsurf_lt, hlayers,
    hflat, hkin, hP_match, hP_top⟩ := hflow
  have hlayer_sol : ∀ k : ℕ, (hk : k < n) →
      Λ ⟨k, hk⟩ = 0 ∧
      (∀ t ∈ I, ∀ p ∈ layerClosure (surfaces (⟨k, hk⟩ : Fin n).castSucc)
          (surfaces (⟨k, hk⟩ : Fin n).succ) t,
        vel ⟨k, hk⟩ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
      ∃ c : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure (surfaces (⟨k, hk⟩ : Fin n).castSucc)
          (surfaces (⟨k, hk⟩ : Fin n).succ) t,
        P ⟨k, hk⟩ p t = ρ ⟨k, hk⟩ * (-pressureCoeffK Ω β R g * p 2 + c t) := by
    intro k
    induction k with
    | zero =>
      intro hk; let i₀ : Fin n := ⟨0, hk⟩
      have hbot_eq : surfaces i₀.castSucc = fun _ _ _ ↦ -d :=
        funext fun x ↦ funext fun y ↦ funext fun t ↦ hbed x y t
      have hlow_flow : IsLowerLayerBetaPlaneFlow Ω β R g (ρ i₀) d (Λ i₀) I
          (surfaces i₀.succ) (vel i₀) (P i₀) := by
        rw [isLowerLayerBetaPlaneFlow_iff]
        refine ⟨hI_open, hI_ne, hβ, (hlayers i₀).1, hsurf_cont i₀.succ, ?_, ?_, ?_, ?_, ?_, hflat⟩
        · have h := hsurf_lt i₀; rw [hbot_eq] at h; exact h
        · have h := (hlayers i₀).2.1; rw [hbot_eq] at h; exact h
        · have h := (hlayers i₀).2.2.1; rw [hbot_eq] at h; exact h
        · have h := (hlayers i₀).2.2.2.1; rw [hbot_eq] at h; exact h
        · have h := (hlayers i₀).2.2.2.2; rw [hbot_eq] at h; exact h
      obtain ⟨hΛ0, hvel0, c₀, hc₀⟩ := theorem1_lowerLayer_solution hlow_flow
        (hsurf_bdd i₀.succ) (hP_bdd i₀)
      refine ⟨hΛ0, fun t ht p hp ↦ ?_, c₀, fun t ht p hp ↦ ?_⟩
      · rw [hbot_eq] at hp; exact hvel0 t ht p hp
      · rw [hbot_eq] at hp; exact hc₀ t ht p hp
    | succ k ih =>
      intro hk'; have hk : k < n := Nat.lt_of_succ_lt hk'
      obtain ⟨_, hvel_prev, _⟩ := ih hk
      let i : Fin n := ⟨k, hk⟩; let i' : Fin n := ⟨k + 1, hk'⟩
      have hkin_bot_zonal : ∀ t ∈ I, ∀ x y : ℝ,
          deriv (fun s ↦ surfaces i'.castSucc x y s) t +
            (-(Ω ^ 2 / β)) * deriv (fun s ↦ surfaces i'.castSucc s y t) x = 0 := by
        intro t ht x y; obtain ⟨_, _, _, hbc⟩ := (hkin i hk').1 t ht x y
        rw [hvel_prev t ht _ ⟨(hsurf_lt i t ht x y).le, le_rfl⟩] at hbc
        simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two,
          zero_mul, add_zero] at hbc; exact hbc
      exact upperLayer_step_solution hI_ne hβ (hlayers i').1
        (hsurf_cont i'.castSucc) (hsurf_cont i'.succ) (hsurf_lt i')
        (hlayers i').2.1 (hlayers i').2.2.1 (hlayers i').2.2.2.1 (hlayers i').2.2.2.2
        (hsurf_bdd i'.castSucc) (hsurf_bdd i'.succ) (hP_bdd i')
        (hkin i hk').2 hkin_bot_zonal
  refine ⟨fun i ↦ (hlayer_sol i.1 i.2).1, fun i ↦ (hlayer_sol i.1 i.2).2.1, ?_⟩
  have hP_down : ∀ r : ℕ, ∀ (hk : n - 1 - r < n), ∀ t ∈ I,
      ∀ p ∈ layerClosure (surfaces (⟨n - 1 - r, hk⟩ : Fin n).castSucc)
          (surfaces (⟨n - 1 - r, hk⟩ : Fin n).succ) t,
        P ⟨n - 1 - r, hk⟩ p t =
          multiLayerPressureFormula n Ω β R g P_atm ρ surfaces ⟨n - 1 - r, hk⟩ p t := by
    intro r
    induction r with
    | zero =>
      intro hk t ht p hp; simp only [Nat.sub_zero] at hk hp ⊢
      obtain ⟨c, hc⟩ := (hlayer_sol (n - 1) hk).2.2
      let i_top : Fin n := ⟨n - 1, hk⟩
      have hsucc_n : i_top.succ = ⟨n, Nat.lt_succ_self n⟩ := by ext; simp [i_top]; omega
      let p_top : Vec3 := spatialPos (p 0) (p 1) (surfaces i_top.succ (p 0) (p 1) t)
      have h1 := hc t ht p hp
      have h2 := hc t ht p_top ⟨(hsurf_lt i_top t ht (p 0) (p 1)).le, le_rfl⟩
      have h3 : P i_top p_top t = P_atm := by
        simpa [p_top, hsucc_n] using hP_top t ht (p 0) (p 1)
      simp only [p_top, spatialPos_apply_two] at h2
      rw [multiLayerPressureFormula_def, Finset.Ico_self, Finset.sum_empty, sub_zero]; linarith
    | succ r ih =>
      intro hk t ht p hp
      by_cases hr : n - 1 < r + 1
      · have heq_idx : (⟨n - 1 - (r + 1), hk⟩ : Fin n) = ⟨n - 1 - r, by omega⟩ := by
          ext; simp; omega
        rw [heq_idx]; exact ih (by omega) t ht p (by rwa [← heq_idx])
      · push Not at hr
        let k := n - 1 - (r + 1); have hk1 : k + 1 < n := by omega
        let i : Fin n := ⟨k, hk⟩; let i' : Fin n := ⟨k + 1, hk1⟩
        obtain ⟨c, hc⟩ := (hlayer_sol k hk).2.2
        let p_int : Vec3 := spatialPos (p 0) (p 1) (surfaces i.succ (p 0) (p 1) t)
        have hi'_form : P i' p_int t =
            multiLayerPressureFormula n Ω β R g P_atm ρ surfaces i' p_int t := by
          have h := ih (by omega : n - 1 - r < n) t ht
          have heq_i' : (⟨n - 1 - r, by omega⟩ : Fin n) = i' := by ext; simp [i', k]; omega
          rw [heq_i'] at h; exact h p_int ⟨le_rfl, (hsurf_lt i' t ht (p 0) (p 1)).le⟩
        have h1 := hc t ht p hp
        have h2 := hc t ht p_int ⟨(hsurf_lt i t ht (p 0) (p 1)).le, le_rfl⟩
        rw [hP_match i hk1 t ht (p 0) (p 1), hi'_form, multiLayerPressureFormula_def] at h2
        rw [multiLayerPressureFormula_def]
        have hs1 : (⟨k + 1, Nat.lt_succ_of_lt hk1⟩ : Fin (n + 1)) = i.succ := rfl
        have hs2 : (⟨k + 2, Nat.succ_lt_succ hk1⟩ : Fin (n + 1)) = i'.succ := rfl
        have hico := Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n - 1)
          (fun j ↦ if hj : j + 1 < n then pressureCoeffK Ω β R g * ρ ⟨j + 1, hj⟩ *
            (surfaces ⟨j + 1, Nat.lt_succ_of_lt hj⟩ (p 0) (p 1) t -
              surfaces ⟨j + 2, Nat.succ_lt_succ hj⟩ (p 0) (p 1) t) else 0)
        simp only [hk1, ↓reduceDIte, hs1, hs2] at hico
        simp only [p_int, spatialPos_apply_zero, spatialPos_apply_one,
          spatialPos_apply_two, i, i'] at h1 h2 hico ⊢
        rw [hico]; linarith
  intro i t ht p hp
  have heq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by ext; simp; omega
  have h := hP_down (n - 1 - i.1) (by omega) t ht
  rw [heq] at h; exact h p hp

/-- Cauchy difference bound for the lowest-layer pressure sequence `lowestLayerPressureSeq`
(`arXiv:2307.08522v2`, Section 3, Remark 3.5, line 317): for $n \le m$ and bounded nonnegative
densities $0 \le \rho_j \le M_\rho$,
$$|P_1^m(p, t) - P_1^n(p, t)| \le |k| M_\rho \sum_{j = n}^{m - 1} |\eta_j(x, y, t) -
  \eta_{j+1}(x, y, t)|.$$ -/
theorem remark34_lowestLayer_cauchy_bound {Ω β R g P_atm M_ρ : ℝ}
    {ρ : ℕ → ℝ} {η : ℕ → ℝ → ℝ → ℝ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hρ_bdd : ∀ j : ℕ, 0 ≤ ρ j ∧ ρ j ≤ M_ρ) (p : Vec3) (t : ℝ) :
    |lowestLayerPressureSeq Ω β R g P_atm ρ η m p t -
        lowestLayerPressureSeq Ω β R g P_atm ρ η n p t| ≤
      |pressureCoeffK Ω β R g| * M_ρ *
        ∑ j ∈ Finset.Ico n m, |η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t| := by
  let f : ℕ → ℝ := fun j ↦ ρ (j + 1) * (η j (p 0) (p 1) t - η (j + 1) (p 0) (p 1) t)
  have hdiff : lowestLayerPressureSeq Ω β R g P_atm ρ η m p t -
      lowestLayerPressureSeq Ω β R g P_atm ρ η n p t =
      -(pressureCoeffK Ω β R g * ∑ j ∈ Finset.Ico n m, f j) := by
    simp only [lowestLayerPressureSeq_def, f]; rw [← Finset.sum_range_add_sum_Ico f hnm]; ring
  rw [hdiff, abs_neg, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs f _) ?_) (abs_nonneg _)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [f, abs_mul, abs_of_nonneg (hρ_bdd (j + 1)).1]
  exact mul_le_mul_of_nonneg_right (hρ_bdd (j + 1)).2 (abs_nonneg _)

/-- Uniform convergence of the lowest-layer pressure sequence $\{P_1^n\}_{n \ge 0}$ as
$n \to \infty$ (`arXiv:2307.08522v2`, Section 3, Remark 3.5, lines 319–320): when the layer
densities satisfy $0 \le \rho_j \le M_\rho$, the interfaces are vertically ordered
$\eta_j \le \eta_{j+1}$, and $\{\eta_j\}_{j \ge 0}$ converges uniformly on $S \subseteq
\mathbb{R}^3 \times \mathbb{R}$, the increment sum telescopes to $\eta_m - \eta_n$ and
$\{P_1^n\}_{n \ge 0}$ converges uniformly on $S$. -/
theorem remark34_lowestLayer_tendstoUniformly {Ω β R g P_atm M_ρ : ℝ}
    {ρ : ℕ → ℝ} {η : ℕ → ℝ → ℝ → ℝ → ℝ} {η_lim : Vec3 × ℝ → ℝ}
    {S : Set (Vec3 × ℝ)}
    (hρ_bdd : ∀ j : ℕ, 0 ≤ ρ j ∧ ρ j ≤ M_ρ)
    (hmono : ∀ j : ℕ, ∀ x y t : ℝ, η j x y t ≤ η (j + 1) x y t)
    (hunif : TendstoUniformlyOn (fun j (q : Vec3 × ℝ) ↦ η j (q.1 0) (q.1 1) q.2)
      η_lim Filter.atTop S) :
    ∃ P_lim : Vec3 × ℝ → ℝ,
      TendstoUniformlyOn
        (fun n (q : Vec3 × ℝ) ↦ lowestLayerPressureSeq Ω β R g P_atm ρ η n q.1 q.2)
        P_lim Filter.atTop S := by
  classical
  have hM_nonneg : 0 ≤ M_ρ := le_trans (hρ_bdd 0).1 (hρ_bdd 0).2
  have htele : ∀ {n m : ℕ}, n ≤ m → ∀ x y t : ℝ,
      ∑ j ∈ Finset.Ico n m, |η j x y t - η (j + 1) x y t| = η m x y t - η n x y t := by
    intro n m hnm x y t
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [Finset.sum_Ico_succ_top hnm, ih, abs_of_nonpos (sub_nonpos.mpr (hmono m x y t))]; ring
  have hcauchy_η := hunif.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hcauchy_η
  have hcauchy_P : UniformCauchySeqOn
      (fun n (q : Vec3 × ℝ) ↦ lowestLayerPressureSeq Ω β R g P_atm ρ η n q.1 q.2)
      Filter.atTop S := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    let C : ℝ := |pressureCoeffK Ω β R g| * M_ρ + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨N, hN⟩ := hcauchy_η (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn q hq ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist_η : |η n (q.1 0) (q.1 1) q.2 - η m (q.1 0) (q.1 1) q.2| < ε / C := by
      simpa only [Real.dist_eq] using hN n hn m hm q hq
    have hle_b : ∀ {a b : ℕ}, a ≤ b →
        |lowestLayerPressureSeq Ω β R g P_atm ρ η b q.1 q.2 -
          lowestLayerPressureSeq Ω β R g P_atm ρ η a q.1 q.2| ≤
        |pressureCoeffK Ω β R g| * M_ρ * |η b (q.1 0) (q.1 1) q.2 - η a (q.1 0) (q.1 1) q.2| := by
      intro a b hab
      have hb := remark34_lowestLayer_cauchy_bound (Ω := Ω) (β := β) (R := R) (g := g)
        (P_atm := P_atm) (η := η) hab hρ_bdd q.1 q.2
      rw [htele hab] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    have hbound : |lowestLayerPressureSeq Ω β R g P_atm ρ η m q.1 q.2 -
        lowestLayerPressureSeq Ω β R g P_atm ρ η n q.1 q.2| ≤
        |pressureCoeffK Ω β R g| * M_ρ *
          |η n (q.1 0) (q.1 1) q.2 - η m (q.1 0) (q.1 1) q.2| := by
      rcases le_total n m with hle | hle
      · simpa only [abs_sub_comm] using hle_b hle
      · rw [abs_sub_comm]; exact hle_b hle
    have h1 := mul_le_mul_of_nonneg_left hdist_η.le
      (by positivity : 0 ≤ |pressureCoeffK Ω β R g| * M_ρ)
    have h2 : |pressureCoeffK Ω β R g| * M_ρ * (ε / C) < C * (ε / C) :=
      mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hε hC_pos)
    rw [mul_div_cancel₀ _ hC_pos.ne'] at h2; linarith
  refine ⟨fun q ↦ if hq : q ∈ S then
      (cauchySeq_tendsto_of_complete (hcauchy_P.cauchySeq hq)).choose else 0,
    hcauchy_P.tendstoUniformlyOn_of_tendsto fun q hq ↦ ?_⟩
  simp only [hq, ↓reduceDIte]
  exact (cauchySeq_tendsto_of_complete (hcauchy_P.cauchySeq hq)).choose_spec

end Remark34

/-! ### 3. Remark 3.6: Flat top surface and equal density -/

section Remark35

/-- Remark 3.6 of `arXiv:2307.08522v2` (Section 3, lines 333–335, formula level): when all $n$
fluid layers share a common density $\rho_i = \rho_0$ and the top free surface is flat
($\eta_n(x, y, t) = d_0$), the interface sum in `multiLayerPressureFormula` telescopes and
collapses to $P_i(p, t) = -k \rho_0 (z - d_0) + P_{\mathrm{atm}}$ in every layer. -/
theorem remark35_flatTop_equalDensity {n : ℕ} (hn : 1 ≤ n) {Ω β R g P_atm ρ₀ d₀ : ℝ}
    {ρ : Fin n → ℝ} {surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ}
    (hρ_eq : ∀ i : Fin n, ρ i = ρ₀)
    (htop_flat : ∀ x y t : ℝ, surfaces ⟨n, Nat.lt_succ_self n⟩ x y t = d₀)
    (i : Fin n) (p : Vec3) (t : ℝ) :
    multiLayerPressureFormula n Ω β R g P_atm ρ surfaces i p t =
      -pressureCoeffK Ω β R g * ρ₀ * (p 2 - d₀) + P_atm := by
  rw [multiLayerPressureFormula_def, hρ_eq i]
  have htele : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < n),
      (∑ j ∈ Finset.Ico a b,
        if hj : j + 1 < n then
          pressureCoeffK Ω β R g * ρ ⟨j + 1, hj⟩ *
            (surfaces ⟨j + 1, Nat.lt_succ_of_lt hj⟩ (p 0) (p 1) t -
              surfaces ⟨j + 2, Nat.succ_lt_succ hj⟩ (p 0) (p 1) t)
        else 0) =
      pressureCoeffK Ω β R g * ρ₀ *
        (surfaces ⟨a + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hab hb)⟩ (p 0) (p 1) t -
          surfaces ⟨b + 1, Nat.succ_lt_succ hb⟩ (p 0) (p 1) t) := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ih (Nat.lt_of_succ_lt hb)]
      simp only [hb, ↓reduceDIte, hρ_eq ⟨b + 1, hb⟩]; ring
  have htop_idx :
      (⟨(n - 1) + 1, Nat.succ_lt_succ (Nat.sub_lt hn Nat.zero_lt_one)⟩ : Fin (n + 1)) =
        ⟨n, Nat.lt_succ_self n⟩ := by ext; simp; omega
  have hi_idx : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (n + 1)) = i.succ := rfl
  rw [htele i.1 (n - 1) (by omega) (Nat.sub_lt hn Nat.zero_lt_one), htop_idx, hi_idx,
    htop_flat (p 0) (p 1) t]; ring

/-- Complete Remark 3.6 specialization for an $n$-layer $\beta$-plane flow (`arXiv:2307.08522v2`,
lines 333–335): when all layers have equal density $\rho_0 > 0$ and the top surface is flat
($\eta_n = d_0$), the pressure in every layer equals $-k \rho_0 (z - d_0) + P_{\mathrm{atm}}$ and
any bottom-layer integration constant $c_1(t)$ satisfies
$c_1(t) = P_{\mathrm{atm}}/\rho_0 + k d_0$. -/
theorem remark35_multiLayer_flow_flatTop_equalDensity {n : ℕ} {hn : 1 ≤ n}
    {Ω β R g d P_atm ρ₀ d₀ : ℝ} {ρ : Fin n → ℝ} {Λ : Fin n → Vec3} {I : Set ℝ}
    {surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ}
    {vel : Fin n → Vec3 → ℝ → Vec3} {P : Fin n → Vec3 → ℝ → ℝ}
    (hflow : IsMultiLayerBetaPlaneFlow n hn Ω β R g d P_atm ρ Λ I surfaces vel P)
    (hsurf_bdd : ∀ j : Fin (n + 1), HasBoundedYDeriv (surfaces j) I)
    (hP_bdd : ∀ i : Fin n, HasBoundedSurfacePressureYDeriv (P i) (surfaces i.succ) I)
    (hρ_eq : ∀ i : Fin n, ρ i = ρ₀)
    (htop_flat : ∀ x y t : ℝ, surfaces ⟨n, Nat.lt_succ_self n⟩ x y t = d₀) :
    (∀ i : Fin n, ∀ t ∈ I, ∀ p ∈ layerClosure (surfaces i.castSucc) (surfaces i.succ) t,
      P i p t = -pressureCoeffK Ω β R g * ρ₀ * (p 2 - d₀) + P_atm) ∧
    (∀ c₁ : ℝ → ℝ,
      (∀ t ∈ I, ∀ p ∈ layerClosure (surfaces (⟨0, hn⟩ : Fin n).castSucc)
          (surfaces (⟨0, hn⟩ : Fin n).succ) t,
        P ⟨0, hn⟩ p t = ρ₀ * (-pressureCoeffK Ω β R g * p 2 + c₁ t)) →
      ∀ t ∈ I, c₁ t = P_atm / ρ₀ + pressureCoeffK Ω β R g * d₀) := by
  obtain ⟨_, _, hP_form⟩ := remark34_multiLayer_solution hflow hsurf_bdd hP_bdd
  have hP_all : ∀ i : Fin n, ∀ t ∈ I,
      ∀ p ∈ layerClosure (surfaces i.castSucc) (surfaces i.succ) t,
        P i p t = -pressureCoeffK Ω β R g * ρ₀ * (p 2 - d₀) + P_atm := fun i t ht p hp ↦ by
    rw [hP_form i t ht p hp, remark35_flatTop_equalDensity hn hρ_eq htop_flat i p t]
  refine ⟨hP_all, fun c₁ hc₁ t ht ↦ ?_⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hρ₀ : 0 < ρ₀ := by have h := (hflow.2.2.2.2.2.2.1 i₀).2.1.1; rwa [hρ_eq i₀] at h
  let p₀ : Vec3 := spatialPos 0 0 (surfaces i₀.succ 0 0 t)
  have hp₀_mem : p₀ ∈ layerClosure (surfaces i₀.castSucc) (surfaces i₀.succ) t :=
    ⟨(hflow.2.2.2.2.2.1 i₀ t ht 0 0).le, le_rfl⟩
  have h1 := hP_all i₀ t ht p₀ hp₀_mem
  have h2 := hc₁ t ht p₀ hp₀_mem
  simp only [p₀, spatialPos_apply_two] at h1 h2
  have hmul : ρ₀ * c₁ t = P_atm + ρ₀ * (pressureCoeffK Ω β R g * d₀) := by linarith
  calc c₁ t = (ρ₀ * c₁ t) / ρ₀ := (mul_div_cancel_left₀ _ hρ₀.ne').symm
    _ = (P_atm + ρ₀ * (pressureCoeffK Ω β R g * d₀)) / ρ₀ := by rw [hmul]
    _ = P_atm / ρ₀ + pressureCoeffK Ω β R g * d₀ := by
        rw [add_div, mul_div_cancel_left₀ _ hρ₀.ne']

end Remark35

/-! ### 4. Intended-domain non-vacuity witness -/

section NonVacuity

private lemma affZ_contDiff2_and_fderiv (a b : ℝ) :
    ContDiff ℝ 2 (fun p : Vec3 ↦ a * p 2 + b) ∧
    ∀ (p : Vec3) (i : Fin 3),
      fderiv ℝ (fun q : Vec3 ↦ a * q 2 + b) p (single i 1) = if i = 2 then a else 0 := by
  have hfn : (fun p : Vec3 ↦ a * p 2 + b) =
      fun p : Vec3 ↦ a * (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) p + b := rfl
  rw [hfn]
  refine ⟨(contDiff_const.mul (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff).add contDiff_const,
    fun p i ↦ ?_⟩
  have hd := ((proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt (x := p)).const_mul a |>.add_const b
  rw [hd.fderiv]; fin_cases i <;> simp

private lemma unitBetaPlaneEuler_constVel_affP {ρ : ℝ} (hρ : 0 < ρ)
    {η_lo η_hi : ℝ → ℝ → ℝ → ℝ}
    (hlo : Continuous fun q : ℝ × ℝ × ℝ ↦ η_lo q.1 q.2.1 q.2.2)
    (hhi : Continuous fun q : ℝ × ℝ × ℝ ↦ η_hi q.1 q.2.1 q.2.2)
    {P : Vec3 → ℝ → ℝ} {c : ℝ → ℝ}
    (hP : ∀ t : ℝ, (fun p : Vec3 ↦ P p t) = fun p : Vec3 ↦ (-11 * ρ) * p 2 + c t) :
    IsBetaPlaneEulerOn 1 1 1 10 ρ Set.univ (layerDomain η_lo η_hi)
      (fun _ _ ↦ spatialPos (-1) 0 0) P := by
  let vel₀ : Vec3 → ℝ → Vec3 := fun _ _ ↦ spatialPos (-1) 0 0
  rw [isBetaPlaneEulerOn_iff_coords]
  refine ⟨hρ, isOpen_layerSpacetime isOpen_univ hlo hhi,
    (contDiff_const : ContDiff ℝ 2 (Function.uncurry vel₀)).contDiffOn,
    fun t _ ↦ ⟨isOpen_layerDomain
      (hlo.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      (hhi.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))),
      fun p _ ↦ ?_, (hP t ▸ (affZ_contDiff2_and_fderiv _ _).1).contDiffOn⟩,
    fun t _ p _ ↦ ⟨differentiableAt_const _, ?_, ?_, ?_⟩⟩
  · have h0 : (fun q ↦ vel₀ q t 0) = fun _ ↦ (-1 : ℝ) := rfl
    have h1 : (fun q ↦ vel₀ q t 1) = fun _ ↦ (0 : ℝ) := rfl
    have h2 : (fun q ↦ vel₀ q t 2) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0, h1, h2]; simp
  · rw [hP t, (affZ_contDiff2_and_fderiv _ _).2 p 0]; simp
  · rw [hP t, (affZ_contDiff2_and_fderiv _ _).2 p 1]; simp
  · rw [hP t, (affZ_contDiff2_and_fderiv _ _).2 p 2]; simp; field_simp [hρ.ne']; ring

/-- Intended-domain non-vacuity witness: there exists a genuinely time-dependent, non-flat
two-layer $\beta$-plane constant-vorticity water wave flow with distinct layer densities
($\rho_1 = 1, \rho_2 = 2$), nonzero planetary parameters ($\Omega = 1, \beta = 1, R = 1, g = 10$),
flat bed $z = -3$, atmospheric pressure $P_{\mathrm{atm}} = 5$, internal interface
$\eta_1(x, y, t) = -1$, and oscillating top free surface
$\eta_2(x, y, t) = 1 + \frac{1}{4}\cos t$ ($\eta_2(0, 0, 0) \ne \eta_2(0, 0, \pi / 2)$) that
jointly satisfies `IsTwoLayerBetaPlaneFlow` and all four bounded-$y$-derivative hypotheses. -/
theorem exists_nonvacuous_timeDependent_twoLayerFlow :
    ∃ (Ω β R g ρ₁ ρ₂ d P_atm : ℝ) (Λ₁ Λ₂ : Vec3) (I : Set ℝ)
      (η₁ η₂ : ℝ → ℝ → ℝ → ℝ) (vel₁ vel₂ : Vec3 → ℝ → Vec3) (P₁ P₂ : Vec3 → ℝ → ℝ),
      IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂ ∧
      HasBoundedYDeriv η₁ I ∧
      HasBoundedYDeriv η₂ I ∧
      HasBoundedSurfacePressureYDeriv P₁ η₁ I ∧
      HasBoundedSurfacePressureYDeriv P₂ η₂ I ∧
      η₂ 0 0 0 ≠ η₂ 0 0 (Real.pi / 2) := by
  let η₁ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ -1
  let η₂ : ℝ → ℝ → ℝ → ℝ := fun _ _ t ↦ 1 + (1 / 4 : ℝ) * Real.cos t
  let vel₀ : Vec3 → ℝ → Vec3 := fun _ _ ↦ spatialPos (-1) 0 0
  let P₁ : Vec3 → ℝ → ℝ := fun p t ↦
    -1 * 11 * p 2 - 11 * η₁ (p 0) (p 1) t + 22 * η₂ (p 0) (p 1) t + 5
  let P₂ : Vec3 → ℝ → ℝ := fun p t ↦ -2 * 11 * (p 2 - η₂ (p 0) (p 1) t) + 5
  have hη₂_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₂ q.1 q.2.1 q.2.2) :=
    continuous_const.add (continuous_const.mul (Real.continuous_cos.comp continuous_snd.snd))
  have hvort : ∀ (t : ℝ) (p : Vec3), vecCurl (fun q ↦ vel₀ q t) p = 0 := fun t p ↦ by
    ext m; rw [vecCurl_apply, PiLp.zero_apply]
    have h1 : (fun q ↦ vel₀ q t (curlIndexPair m).2) =
        fun _ ↦ spatialPos (-1) 0 0 (curlIndexPair m).2 := rfl
    have h2 : (fun q ↦ vel₀ q t (curlIndexPair m).1) =
        fun _ ↦ spatialPos (-1) 0 0 (curlIndexPair m).1 := rfl
    rw [h1, h2]; simp
  have hP₁_eq : ∀ t : ℝ, (fun p : Vec3 ↦ P₁ p t) =
      fun p : Vec3 ↦ (-11 * 1) * p 2 + (11 + 22 * (1 + (1 / 4 : ℝ) * Real.cos t) + 5) := fun _ ↦
    funext fun _ ↦ by simp only [P₁, η₁, η₂]; ring
  have hP₂_eq : ∀ t : ℝ, (fun p : Vec3 ↦ P₂ p t) =
      fun p : Vec3 ↦ (-11 * 2) * p 2 + (22 * (1 + (1 / 4 : ℝ) * Real.cos t) + 5) := fun _ ↦
    funext fun _ ↦ by simp only [P₂, η₂]; ring
  have hkin₁ : HasInterfaceKinematicBC η₁ Set.univ vel₀ := fun _ _ _ _ ↦
    ⟨differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, by simp [η₁, vel₀]⟩
  have hbdd_const : ∀ c : ℝ, HasBoundedYDeriv (fun _ _ _ ↦ c) Set.univ := fun c _ _ ↦
    ⟨fun _ _ ↦ differentiableAt_const _, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  have hbdd_surf : ∀ (f : Vec3 → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ t x s, f (spatialPos x s (η x s t)) t = g t) →
      HasBoundedSurfacePressureYDeriv f η Set.univ := fun f η g hfg t _ ↦
    ⟨fun x _ ↦ (funext (hfg t x) : (fun s ↦ f (spatialPos x s (η x s t)) t) = fun _ ↦ g t) ▸
      differentiableAt_const _, 1, zero_lt_one,
      fun x _ ↦ by rw [(funext (hfg t x) :
        (fun s ↦ f (spatialPos x s (η x s t)) t) = fun _ ↦ g t), deriv_const]; norm_num⟩
  refine ⟨1, 1, 1, 10, 1, 2, 3, 5, 0, 0, Set.univ, η₁, η₂, vel₀, vel₀, P₁, P₂,
    ?_, hbdd_const (-1), fun _ _ ↦ ⟨fun _ _ ↦ differentiableAt_const _, 1, zero_lt_one,
      fun _ _ ↦ by simp [η₂]⟩,
    hbdd_surf P₁ η₁ (fun t ↦ 22 + 22 * (1 + (1 / 4 : ℝ) * Real.cos t) + 5)
      (fun _ _ _ ↦ by simp only [P₁, η₁, η₂, spatialPos_apply_two]; ring),
    hbdd_surf P₂ η₂ (fun _ ↦ 5)
      (fun _ _ _ ↦ by simp only [P₂, spatialPos_apply_two]; ring),
    by simp [η₂, Real.cos_zero, Real.cos_pi_div_two]⟩
  rw [isTwoLayerBetaPlaneFlow_iff, isLowerLayerBetaPlaneFlow_iff]
  refine ⟨⟨isOpen_univ, Set.univ_nonempty, one_ne_zero, by norm_num,
      continuous_const, fun _ _ _ _ ↦ by norm_num [η₁],
      unitBetaPlaneEuler_constVel_affP zero_lt_one continuous_const continuous_const hP₁_eq,
      fun t _ p _ ↦ hvort t p, fun _ _ ↦ continuous_const.continuousOn,
      fun t _ ↦ (hP₁_eq t ▸ (affZ_contDiff2_and_fderiv _ _).1).continuous.continuousOn,
      fun _ _ _ _ ↦ rfl⟩,
    by norm_num, hη₂_cont,
    fun t _ _ _ ↦ by have := Real.neg_one_le_cos t; simp only [η₁, η₂]; linarith,
    unitBetaPlaneEuler_constVel_affP zero_lt_two continuous_const hη₂_cont hP₂_eq,
    fun t _ p _ ↦ hvort t p, fun _ _ ↦ continuous_const.continuousOn,
    fun t _ ↦ (hP₂_eq t ▸ (affZ_contDiff2_and_fderiv _ _).1).continuous.continuousOn,
    hkin₁, hkin₁,
    fun t _ x y ↦ by simp [P₁, P₂, η₁]; ring,
    fun t _ x y ↦ by simp [P₂]⟩

end NonVacuity

end Papers.arxiv_2307_08522
end
