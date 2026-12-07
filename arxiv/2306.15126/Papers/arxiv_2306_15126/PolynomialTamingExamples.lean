module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.PolynomialTaming
public import Papers.arxiv_2306_15126.InfiniteAndSuspendedBridges

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Polynomial Taming of `Σ^2` (Example 2) and Derivative Helpers for Bridge Profiles

Formalizes Example 2 (`\label{second_example}`) of Arathoon–Kvalheim (`arXiv:2306.15126v2`) and
provides reusable derivative and slice-diffeomorphism lemmas for the polynomial taming proof of
Theorem 1 (`\label{claim}`):

1. **Slice diffeomorphism criterion (`bijective_and_isLocalDiffeomorph_slice`)**: shows that
   `u ↦ ![u 1, h u]` on `Fin 2 → ℝ` is bijective and a `C^∞` local diffeomorphism whenever `h` is
   `C^∞` with strictly negative `u 0`-derivative everywhere and `h(t, v) → ±∞` as `t → ∓∞`.
2. **Bridge profile derivative estimates**: proves `deriv Real.smoothTransition (1 / 2) = 2`,
   `deriv (bridgeWave l) r < 0` for `r < 0`, and nonnegativity / strict positivity at `2m` of
   `deriv (cellDrop m · v)`.
3. **Example 2 (`\label{second_example}`, `polyTameTwo`, `isPolynomiallyTamed_bridgeEmbed_two`)**:
   proves that $q(x, y, z) = y$ and $p_2(x, y, z) = (z - \frac{1}{2})(x + 1 + y^2)$ of degree $3$
   polynomially tame $\Sigma^2 = \mathrm{range}(\text{bridgeEmbed } 2)$, giving a global
   smooth conjugacy from a planar flow with two isolated equilibria to a global super-linearizing
   embedding into $P^3((\mathbb{R}^3)^*) \cong \mathbb{R}^{20}$.
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. General 2D polynomial-slice diffeomorphism criterion -/

section PlanarTamingHelpers

private lemma bijective_and_isLocalDiffeomorph_slice_pos
    (h : (Fin 2 → ℝ) → ℝ) (hcd : ContDiff ℝ ∞ h)
    (hpos : ∀ (r v : ℝ), 0 < deriv (fun t ↦ h ![t, v]) r)
    (htend_bot : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atBot atBot)
    (htend_top : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atTop atTop) :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 1, h u]
    Function.Bijective F ∧ IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ F := by
  intro F
  have hF_cd : ContDiff ℝ ∞ F := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
    · exact hcd
  have hstrict : ∀ v : ℝ, StrictMono (fun t ↦ h ![t, v]) := by
    intro v
    apply strictMono_of_deriv_pos
    intro t
    exact hpos t v
  have hbij : Function.Bijective F := by
    constructor
    · intro u₁ u₂ heq
      have hv : u₁ 1 = u₂ 1 := congr_fun heq 0
      have hh : h ![u₁ 0, u₁ 1] = h ![u₂ 0, u₁ 1] := by
        have h1 := congr_fun heq 1
        simp only [F, Matrix.cons_val_one] at h1
        have hu₁_eq : u₁ = ![u₁ 0, u₁ 1] := by ext i; fin_cases i <;> rfl
        have hu₂_eq : u₂ = ![u₂ 0, u₁ 1] := by ext i; fin_cases i <;> simp [hv]
        rwa [← hu₁_eq, ← hu₂_eq]
      have hu0 : u₁ 0 = u₂ 0 := (hstrict (u₁ 1)).injective hh
      ext i
      fin_cases i
      · exact hu0
      · exact hv
    · intro y
      have hcont_slice : Continuous (fun t : ℝ ↦ h ![t, y 0]) := by
        have harg : Continuous (fun t : ℝ ↦ (![t, y 0] : Fin 2 → ℝ)) :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
        exact hcd.continuous.comp harg
      obtain ⟨a, ha⟩ := ((htend_bot (y 0)).eventually (eventually_le_atBot (y 1))).exists
      obtain ⟨b, hb⟩ := ((htend_top (y 0)).eventually (eventually_ge_atTop (y 1))).exists
      have hle_ab : min a b ≤ max a b := min_le_max
      have ha' : h ![min a b, y 0] ≤ y 1 :=
        le_trans ((hstrict (y 0)).monotone (min_le_left a b)) ha
      have hb' : y 1 ≤ h ![max a b, y 0] :=
        le_trans hb ((hstrict (y 0)).monotone (le_max_right a b))
      obtain ⟨r, _, hr⟩ := intermediate_value_Icc hle_ab hcont_slice.continuousOn ⟨ha', hb'⟩
      refine ⟨![r, y 0], ?_⟩
      ext i
      fin_cases i
      · rfl
      · simpa [F] using hr
  refine ⟨hbij, ?_⟩
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq hF_cd.contMDiff (by decide : (1 : ℕ∞) ≤ ∞)
    fun u ↦ ?_
  have hF_at : HasFDerivAt F (fderiv ℝ F u) u :=
    ((hF_cd.differentiable (by decide) u)).hasFDerivAt
  have hDF_inj : Function.Injective (fderiv ℝ F u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw0 : w 1 = 0 := by
      have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ F x 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp
        u hF_at
      have happ := DFunLike.congr_fun (hcomp.unique hp0) w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at happ
      have h0 : (fderiv ℝ F u) w 0 = 0 := congr_fun hw 0
      rw [h0] at happ
      exact happ.symm
    have hw_eq : w = (w 0) • (![1, 0] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp [hw0]
    have hw0_zero : w 0 = 0 := by
      by_contra hne
      have hdir : fderiv ℝ F u ![1, 0] = 0 := by
        rw [hw_eq, map_smul] at hw
        exact (smul_eq_zero.mp hw).resolve_left hne
      let γ : ℝ → (Fin 2 → ℝ) := fun t ↦ u + t • (![1, 0] : Fin 2 → ℝ)
      have hγ_eq : ∀ t : ℝ, γ t = ![u 0 + t, u 1] := fun t ↦ by
        ext i
        fin_cases i
        · change u 0 + t * 1 = u 0 + t; ring
        · change u 1 + t * 0 = u 1; ring
      have hγ0 : γ 0 = u := by
        ext i
        fin_cases i
        · change u 0 + 0 * 1 = u 0; ring
        · change u 1 + 0 * 0 = u 1; ring
      have hγ : HasDerivAt γ ![1, 0] 0 := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ)).const_add u
      have hcomp : HasDerivAt (F ∘ γ) 0 0 := by
        rw [← hdir]
        have hf0 : HasFDerivAt F (fderiv ℝ F u) (γ 0) := by rwa [hγ0]
        exact hf0.comp_hasDerivAt 0 hγ
      have hp1 : HasDerivAt (fun t : ℝ ↦ F (γ t) 1) 0 0 := by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
          (x := F (γ 0))
        convert hproj.comp_hasDerivAt 0 hcomp using 1
        · rfl
        · simp
      have hfn1 : (fun t : ℝ ↦ F (γ t) 1) = fun t : ℝ ↦ h ![u 0 + t, u 1] := by
        funext t; simp only [F, hγ_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hfn1] at hp1
      have hadd : HasDerivAt (fun t : ℝ ↦ u 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (u 0)
      have harg_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ (![r, u 1] : Fin 2 → ℝ)) :=
        contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_const]
      have hslice_diff : HasDerivAt (fun r : ℝ ↦ h ![r, u 1])
          (deriv (fun r : ℝ ↦ h ![r, u 1]) (u 0)) (u 0 + 0) := by
        rw [add_zero]
        exact ((hcd.comp harg_cd).differentiable (by decide) (u 0)).hasDerivAt
      have hcomp_slice : HasDerivAt (fun t : ℝ ↦ h ![u 0 + t, u 1])
          (deriv (fun r : ℝ ↦ h ![r, u 1]) (u 0)) 0 := by
        simpa [Function.comp_def] using hslice_diff.comp (0 : ℝ) hadd
      have hpos0 := hpos (u 0) (u 1)
      linarith [hcomp_slice.unique hp1]
    ext i; fin_cases i <;> assumption
  have hDF_bij : Function.Bijective (fderiv ℝ F u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
    ⟨hDF_inj, LinearMap.injective_iff_surjective.mp hDF_inj⟩
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ F u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      hDF_bij).toContinuousLinearEquiv
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) u).trans
      (e.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F u)).symm), ?_⟩
  ext w
  rw [mfderiv_eq_fderiv]
  simp [e]

/-- On `Fin 2 → ℝ`, `u ↦ ![u 1, h u]` is bijective and a `C^∞` local diffeomorphism whenever `h` is
`C^∞` with strictly negative `u 0`-derivative everywhere and `h(t, v) → ±∞` as `t → ∓∞`. -/
lemma bijective_and_isLocalDiffeomorph_slice
    (h : (Fin 2 → ℝ) → ℝ) (hcd : ContDiff ℝ ∞ h)
    (hneg : ∀ (r v : ℝ), deriv (fun t ↦ h ![t, v]) r < 0)
    (htend_bot : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atBot atTop)
    (htend_top : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atTop atBot) :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u ↦ ![u 1, h u]
    Function.Bijective F ∧ IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ F := by
  intro F
  let h' : (Fin 2 → ℝ) → ℝ := fun u ↦ -h u
  have hpos' : ∀ (r v : ℝ), 0 < deriv (fun t ↦ h' ![t, v]) r := by
    intro r v
    have hd : deriv (fun t ↦ h' ![t, v]) r = -deriv (fun t ↦ h ![t, v]) r := by
      change deriv (fun t ↦ -(h ![t, v])) r = _
      exact deriv.neg
    linarith [hneg r v]
  obtain ⟨hbij', hld'⟩ := bijective_and_isLocalDiffeomorph_slice_pos h' hcd.neg hpos'
    (fun v ↦ tendsto_neg_atTop_atBot.comp (htend_bot v))
    (fun v ↦ tendsto_neg_atBot_atTop.comp (htend_top v))
  let R : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![w 0, -w 1]
      invFun := fun w ↦ ![w 0, -w 1]
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c w ↦ by ext i; fin_cases i <;> simp }
  have hF_eq : F = R ∘ (fun u : Fin 2 → ℝ ↦ ![u 1, h' u]) := by
    funext u
    ext i
    fin_cases i <;> simp [F, R, h']
  have hR_ld : IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ R := by
    refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq R.contDiff.contMDiff (by decide : (1 : ℕ∞) ≤ ∞)
      fun x ↦ ?_
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).trans
        (R.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (R x)).symm), ?_⟩
    ext w
    rw [mfderiv_eq_fderiv, R.fderiv]
    simp
  rw [hF_eq]
  exact ⟨R.bijective.comp hbij',
    fun u ↦ (hld' u).comp (P := Fin 2 → ℝ) (K := 𝓘(ℝ, Fin 2 → ℝ)) (hR_ld _)⟩

end PlanarTamingHelpers

/-! ### 2. Reusable derivative lemmas for `smoothTransition`, `bridgeWave`, and `cellDrop` -/

section BridgeDerivativeHelpers

/-- `deriv Real.smoothTransition (1 / 2) = 2`. -/
lemma deriv_smoothTransition_half : deriv Real.smoothTransition (1 / 2) = 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t⁻¹)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(1 - t)⁻¹)
  have hev : Real.smoothTransition =ᶠ[𝓝 (1 / 2 : ℝ)] fun t ↦ f t / (f t + g t) := by
    have hopen : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨by norm_num, by norm_num⟩] with t ht
    exact Real.smoothTransition_eq_exp_div ht.1 ht.2
  have hf_d : HasDerivAt f (Real.exp (-2) * 4) (1 / 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t⁻¹) 4 (1 / 2) := by
      have hi := (hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg
      convert hi using 1
      norm_num
    have h2 := h1.exp
    convert h2 using 2
    norm_num
  have hg_d : HasDerivAt g (Real.exp (-2) * (-4)) (1 / 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) (1 / 2) :=
      (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ -(1 - t)⁻¹) (-4) (1 / 2) := by
      have hi := (h1.inv (by norm_num : (1 - (1 / 2 : ℝ)) ≠ 0)).neg
      convert hi using 1
      norm_num
    have h3 := h2.exp
    convert h3 using 2
    norm_num
  have hden_ne : f (1 / 2) + g (1 / 2) ≠ 0 := by
    dsimp only [f, g]
    have hp1 : 0 < Real.exp (-(1 / 2 : ℝ)⁻¹) := Real.exp_pos _
    have hp2 : 0 < Real.exp (-(1 - (1 / 2 : ℝ))⁻¹) := Real.exp_pos _
    linarith
  have hdiv := hf_d.div (hf_d.add hg_d) hden_ne
  rw [hev.deriv_eq]
  change deriv (f / (f + g)) (1 / 2) = 2
  rw [hdiv.deriv]
  have hf_val : f (1 / 2) = Real.exp (-2) := by dsimp only [f]; congr 1; norm_num
  have hg_val : g (1 / 2) = Real.exp (-2) := by dsimp only [g]; congr 1; norm_num
  simp only [Pi.add_apply, hf_val, hg_val]
  have hexp_ne : Real.exp (-2) ≠ 0 := Real.exp_ne_zero _
  field_simp [hexp_ne]
  norm_num

/-- On `(-∞, 0)`, `bridgeWave l` has strictly negative derivative everywhere. -/
lemma deriv_bridgeWave_neg_of_lt_zero {l : ℕ} (hl : 2 ≤ l) {r : ℝ} (hr : r < 0) :
    deriv (bridgeWave l) r < 0 := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  have hderiv_lt_neg2 : ∀ x : ℝ, x < -2 → deriv (bridgeWave l) x = -(Real.pi / 2) := by
    intro x hx
    have hev : bridgeWave l =ᶠ[𝓝 x] fun t ↦ (Real.pi / 2) * (-t - 1) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hx] with t ht
      exact bridgeWave_of_le_neg_two ht.le
    have hd : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * (-t - 1)) (-(Real.pi / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) x := (hasDerivAt_id x).neg.sub_const 1
      convert h1.const_mul (Real.pi / 2) using 1
      ring
    rw [hev.deriv_eq, hd.deriv]
  have hderiv_mid : ∀ x : ℝ, -1 < x → x < 2 * (l : ℝ) - 3 →
      deriv (bridgeWave l) x = (Real.pi / 2) * Real.sin ((Real.pi / 2) * x) := by
    intro x hx1 hx2
    have hev : bridgeWave l =ᶠ[𝓝 x] fun t ↦ -Real.cos ((Real.pi / 2) * t) := by
      have hopen : IsOpen (Ioo (-1 : ℝ) (2 * (l : ℝ) - 3)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨hx1, hx2⟩] with t ht
      exact bridgeWave_eq_neg_cos hl ht.1.le ht.2.le
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.cos ((Real.pi / 2) * t))
        ((Real.pi / 2) * Real.sin ((Real.pi / 2) * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
      convert ((Real.hasDerivAt_cos ((Real.pi / 2) * x)).comp x h1).neg using 1
      · rfl
      · ring
    rw [hev.deriv_eq, hd.deriv]
  have hcont_d : Continuous (deriv (bridgeWave l)) :=
    (contDiff_bridgeWave l).continuous_deriv (by decide : (1 : ℕ∞) ≤ ∞)
  rcases lt_trichotomy r (-2) with hr2 | rfl | hr2
  · rw [hderiv_lt_neg2 r hr2]
    linarith [Real.pi_pos]
  · let seq : ℕ → ℝ := fun n ↦ -2 - 1 / ((n : ℝ) + 1)
    have hseq_tend : Tendsto seq atTop (𝓝 (-2)) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using tendsto_const_nhds.sub hinv
    have hlim1 : Tendsto (fun n ↦ deriv (bridgeWave l) (seq n)) atTop
        (𝓝 (deriv (bridgeWave l) (-2))) :=
      (hcont_d.tendsto (-2)).comp hseq_tend
    have hlim2 : Tendsto (fun n ↦ deriv (bridgeWave l) (seq n)) atTop (𝓝 (-(Real.pi / 2))) := by
      have heq : (fun n ↦ deriv (bridgeWave l) (seq n)) = fun _ ↦ -(Real.pi / 2) := by
        funext n
        apply hderiv_lt_neg2
        dsimp only [seq]
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [heq]
      exact tendsto_const_nhds
    rw [tendsto_nhds_unique hlim1 hlim2]
    linarith [Real.pi_pos]
  · rcases lt_trichotomy r (-1) with hr1 | rfl | hr1
    · let f : ℝ → ℝ := fun x ↦ (Real.pi / 2) * (-x - 1)
      let g : ℝ → ℝ := fun x ↦ -Real.cos ((Real.pi / 2) * x)
      let b : ℝ → ℝ := smoothBlend (-2) (-1) f g
      have hev : bridgeWave l =ᶠ[𝓝 r] b := by
        filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hr1] with t ht
        exact bridgeWave_eq_smoothBlend_left hl ht.le
      have hf_d : HasDerivAt f (-(Real.pi / 2)) r := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t - 1) (-1) r := (hasDerivAt_id r).neg.sub_const 1
        convert h1.const_mul (Real.pi / 2) using 1
        ring
      have hg_d : HasDerivAt g ((Real.pi / 2) * Real.sin ((Real.pi / 2) * r)) r := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) r := by
          simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
        convert ((Real.hasDerivAt_cos ((Real.pi / 2) * r)).comp r h1).neg using 1
        · rfl
        · ring
      have hs_arg : HasDerivAt (fun t : ℝ ↦ (t - (-2)) / (-1 - (-2))) 1 r := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - (-2)) 1 r := (hasDerivAt_id r).sub_const (-2)
        convert h1.div_const (-1 - (-2)) using 1
        norm_num
      have hs_d := hs_arg.smoothTransition
      have hblend_d := ((hasDerivAt_const r (1 : ℝ)).sub hs_d |>.mul hf_d).add (hs_d.mul hg_d)
      rw [hev.deriv_eq]
      change deriv (((fun _ ↦ (1 : ℝ)) - fun y ↦ ((y - -2) / (-1 - -2)).smoothTransition) * f +
        (fun y ↦ ((y - -2) / (-1 - -2)).smoothTransition) * g) r < 0
      rw [hblend_d.deriv]
      set s := Real.smoothTransition ((r - (-2)) / (-1 - (-2)))
      set ds := deriv Real.smoothTransition ((r - (-2)) / (-1 - (-2)))
      have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
      have hds0 : 0 ≤ ds := Real.smoothTransition.monotone.deriv_nonneg
      have hsin_neg : Real.sin ((Real.pi / 2) * r) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have hfg : 0 ≤ f r - g r := by
        have hcos_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ -Real.cos ((Real.pi / 2) * x)) :=
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg
        have hh_anti : Antitone (fun t ↦ f t - g t) := by
          refine antitone_of_deriv_nonpos (((contDiff_const.mul
            (contDiff_id.neg.sub contDiff_const)).sub hcos_cd).differentiable (by decide))
            fun t ↦ ?_
          have hft : HasDerivAt f (-(Real.pi / 2)) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ -s - 1) (-1) t :=
              (hasDerivAt_id t).neg.sub_const 1
            convert h1.const_mul (Real.pi / 2) using 1
            ring
          have hgt : HasDerivAt g ((Real.pi / 2) * Real.sin ((Real.pi / 2) * t)) t := by
            have h1 : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) (Real.pi / 2) t := by
              simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
            convert ((Real.hasDerivAt_cos ((Real.pi / 2) * t)).comp t h1).neg using 1
            · rfl
            · ring
          change deriv (f - g) t ≤ 0
          rw [(hft.sub hgt).deriv]
          have hsin_ge : -1 ≤ Real.sin ((Real.pi / 2) * t) := Real.neg_one_le_sin _
          nlinarith [Real.pi_pos]
        have hval_neg1 : f (-1) - g (-1) = 0 := by
          dsimp only [f, g]
          have hcos : Real.cos ((Real.pi / 2) * (-1)) = 0 := by
            rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
              Real.cos_pi_div_two]
          rw [hcos]
          ring
        have hle := hh_anti hr1.le
        dsimp only at hle
        linarith
      have hpi : 0 < Real.pi / 2 := by positivity
      have hneg_term : -(1 - s) + s * Real.sin ((Real.pi / 2) * r) < 0 := by
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · rw [← hs_zero]; norm_num
        · have hprod : s * Real.sin ((Real.pi / 2) * r) < 0 :=
            mul_neg_of_pos_of_neg hs_pos hsin_neg
          linarith
      have hterm1 : (1 - s) * (-(Real.pi / 2)) +
          s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * r)) < 0 := by
        have hfac : (1 - s) * (-(Real.pi / 2)) +
            s * ((Real.pi / 2) * Real.sin ((Real.pi / 2) * r)) =
            (Real.pi / 2) * (-(1 - s) + s * Real.sin ((Real.pi / 2) * r)) := by ring
        rw [hfac]
        exact mul_neg_of_pos_of_neg hpi hneg_term
      have hterm2 : 0 ≤ ds * (f r - g r) := mul_nonneg hds0 hfg
      have h1s : 1 - ((r - (-2)) / (-1 - (-2))).smoothTransition = 1 - s := rfl
      simp only [Pi.sub_apply]
      rw [h1s]
      linarith
    · let seq : ℕ → ℝ := fun n ↦ -1 + 1 / ((n : ℝ) + 1)
      have hseq_tend : Tendsto seq atTop (𝓝 (-1)) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using tendsto_const_nhds.add hinv
      have hlim1 : Tendsto (fun n ↦ deriv (bridgeWave l) (seq n)) atTop
          (𝓝 (deriv (bridgeWave l) (-1))) :=
        (hcont_d.tendsto (-1)).comp hseq_tend
      have hlim2 : Tendsto (fun n ↦ deriv (bridgeWave l) (seq n)) atTop
          (𝓝 ((Real.pi / 2) * Real.sin ((Real.pi / 2) * (-1)))) := by
        have heq : (fun n ↦ deriv (bridgeWave l) (seq n)) =
            fun n ↦ (Real.pi / 2) * Real.sin ((Real.pi / 2) * seq n) := by
          funext n
          apply hderiv_mid
          · dsimp only [seq]
            have : 0 < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          · dsimp only [seq]
            have : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith
        rw [heq]
        exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul
          (Real.pi / 2) |>.tendsto (-1)).comp hseq_tend
      rw [tendsto_nhds_unique hlim1 hlim2]
      have hsin_neg1 : Real.sin ((Real.pi / 2) * (-1)) = -1 := by
        rw [show (Real.pi / 2) * (-1 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg,
          Real.sin_pi_div_two]
      rw [hsin_neg1]
      linarith [Real.pi_pos]
    · rw [hderiv_mid r hr1 (by linarith)]
      have hsin_neg : Real.sin ((Real.pi / 2) * r) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      nlinarith [Real.pi_pos]

/-- Explicit derivative formula for `t ↦ cellDrop m t v`. -/
lemma deriv_cellDrop_eq (m : ℕ) (r v : ℝ) :
    deriv (cellDrop m · v) r =
      if r ≤ 2 * (m : ℝ) - 1 ∨ 2 * (m : ℝ) + 1 ≤ r then 0
      else deriv Real.smoothTransition (cellBridgeCoord m r v + 1 / 2) *
        (Real.sqrt 2 * (Real.pi / 2) * Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) *
          Real.sqrt (v ^ 2 + 1 / 2)) := by
  by_cases h1 : r < 2 * (m : ℝ) - 1
  · have hif : r ≤ 2 * (m : ℝ) - 1 ∨ 2 * (m : ℝ) + 1 ≤ r := Or.inl h1.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hif h]
    have hev : (cellDrop m · v) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h1] with t ht
      exact cellDrop_of_le ht.le
    rw [hev.deriv_eq, deriv_const]
  by_cases h2 : 2 * (m : ℝ) + 1 < r
  · have hif : r ≤ 2 * (m : ℝ) - 1 ∨ 2 * (m : ℝ) + 1 ≤ r := Or.inr h2.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hif h]
    have hev : (cellDrop m · v) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h2] with t ht
      exact cellDrop_of_ge ht.le
    rw [hev.deriv_eq, deriv_const]
  push Not at h1 h2
  have hev : (cellDrop m · v) =ᶠ[𝓝 r] (cellDropAux m · v) := by
    have hopen : IsOpen (Ioo (2 * (m : ℝ) - 3 / 2) (2 * (m : ℝ) + 3 / 2)) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with t ht
    exact cellDrop_eq_cellDropAux_of_mem_Ioo ht.1 ht.2
  have harg_d : HasDerivAt (fun t : ℝ ↦
      Real.sqrt 2 * Real.sin ((Real.pi / 2) * (t - 2 * (m : ℝ))) * Real.sqrt (v ^ 2 + 1 / 2) +
        1 / 2)
      (Real.sqrt 2 * (Real.pi / 2) * Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) *
        Real.sqrt (v ^ 2 + 1 / 2)) r := by
    have h1d : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * (t - 2 * (m : ℝ))) (Real.pi / 2) r := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - 2 * (m : ℝ)) 1 r :=
        (hasDerivAt_id r).sub_const (2 * (m : ℝ))
      convert hsub.const_mul (Real.pi / 2) using 1
      ring
    have hsin := (Real.hasDerivAt_sin ((Real.pi / 2) * (r - 2 * (m : ℝ)))).comp r h1d
    have hmul := (hsin.const_mul (Real.sqrt 2)).mul_const (Real.sqrt (v ^ 2 + 1 / 2))
    convert hmul.add_const (1 / 2) using 1
    · funext t; simp [Function.comp_apply]
    · ring
  have hd_aux : deriv (cellDropAux m · v) r =
      deriv Real.smoothTransition (cellBridgeCoord m r v + 1 / 2) *
        (Real.sqrt 2 * (Real.pi / 2) * Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) *
          Real.sqrt (v ^ 2 + 1 / 2)) := by
    have hfn : (cellDropAux m · v) = fun t : ℝ ↦
        Real.smoothTransition (Real.sqrt 2 * Real.sin ((Real.pi / 2) * (t - 2 * (m : ℝ))) *
          Real.sqrt (v ^ 2 + 1 / 2) + 1 / 2) := by
      funext t; rw [cellDropAux_def, cellBridgeCoord_def]
    rw [hfn, harg_d.smoothTransition.deriv, cellBridgeCoord_def]
  rw [hev.deriv_eq, hd_aux]
  split_ifs with hor
  · rcases hor with hle | hge
    · have hreq : r = 2 * (m : ℝ) - 1 := le_antisymm hle h1
      have hcos : Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) = 0 := by
        rw [hreq, show (Real.pi / 2) * (2 * (m : ℝ) - 1 - 2 * (m : ℝ)) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]
      rw [hcos]
      ring
    · have hreq : r = 2 * (m : ℝ) + 1 := le_antisymm h2 hge
      have hcos : Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) = 0 := by
        rw [hreq, show (Real.pi / 2) * (2 * (m : ℝ) + 1 - 2 * (m : ℝ)) = Real.pi / 2 by ring,
          Real.cos_pi_div_two]
      rw [hcos]
      ring
  · rfl

/-- `deriv (cellDrop m · v) r ≥ 0` for all `m, r, v`. -/
lemma deriv_cellDrop_nonneg (m : ℕ) (r v : ℝ) : 0 ≤ deriv (cellDrop m · v) r := by
  rw [deriv_cellDrop_eq]
  split_ifs with hor
  · exact le_rfl
  · push Not at hor
    have hds0 : 0 ≤ deriv Real.smoothTransition (cellBridgeCoord m r v + 1 / 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hcos0 : 0 ≤ Real.cos ((Real.pi / 2) * (r - 2 * (m : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hsqv : 0 ≤ Real.sqrt (v ^ 2 + 1 / 2) := Real.sqrt_nonneg _
    have hpi : 0 ≤ Real.pi / 2 := by positivity
    exact mul_nonneg hds0 (mul_nonneg (mul_nonneg (mul_nonneg hsq2 hpi) hcos0) hsqv)

/-- `deriv (cellDrop m · v) (2 * m) > 0` at the center of the `m`-th bridge cell. -/
lemma deriv_cellDrop_mid_pos (m : ℕ) (v : ℝ) : 0 < deriv (cellDrop m · v) (2 * (m : ℝ)) := by
  rw [deriv_cellDrop_eq]
  have hnot : ¬ (2 * (m : ℝ) ≤ 2 * (m : ℝ) - 1 ∨ 2 * (m : ℝ) + 1 ≤ 2 * (m : ℝ)) := by
    push Not; constructor <;> linarith
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hcoord : cellBridgeCoord m (2 * (m : ℝ)) v + 1 / 2 = 1 / 2 := by
    rw [cellBridgeCoord_def]; simp
  rw [hcoord, deriv_smoothTransition_half]
  simp only [sub_self, mul_zero, Real.cos_zero, mul_one]
  positivity

end BridgeDerivativeHelpers

/-! ### 3. Example 2 (`\label{second_example}`): degree-3 polynomial taming of `Σ^2` -/

section ExampleTwo

/-- Degree-3 polynomial tuple `q(x, y, z) = y`, `p₂(x, y, z) = (z - 1/2)(x + 1 + y^2)` taming
`Σ^2 = range (bridgeEmbed 2)` (Example 2, `\label{second_example}`). -/
noncomputable def polyTameTwo : Fin 2 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 1,
    (MvPolynomial.X 2 - MvPolynomial.C (1 / 2)) *
      (MvPolynomial.X 0 + MvPolynomial.C 1 + MvPolynomial.X 1 ^ 2)]

lemma polyTameTwo_deg (j : Fin 2) : (polyTameTwo j).totalDegree ≤ 3 := by
  fin_cases j
  · simp [polyTameTwo, MvPolynomial.totalDegree_X]
  · change ((MvPolynomial.X (R := ℝ) (2 : Fin 3) - MvPolynomial.C (1 / 2)) *
        (MvPolynomial.X 0 + MvPolynomial.C 1 + MvPolynomial.X 1 ^ 2)).totalDegree ≤ 3
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hd1 : (MvPolynomial.X (R := ℝ) (2 : Fin 3) - MvPolynomial.C (1 / 2)).totalDegree ≤ 1 := by
      have hc : (-MvPolynomial.C (σ := Fin 3) (2⁻¹ : ℝ)).totalDegree = 0 := by
        rw [← map_neg, MvPolynomial.totalDegree_C]
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      simp [MvPolynomial.totalDegree_X, hc]
    have hd2 : (MvPolynomial.X (R := ℝ) (0 : Fin 3) + MvPolynomial.C 1 +
        MvPolynomial.X 1 ^ 2).totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      refine max_le (le_trans (MvPolynomial.totalDegree_add _ _) ?_) ?_
      · simp [MvPolynomial.totalDegree_X]
      · refine le_trans (MvPolynomial.totalDegree_pow _ 2) ?_
        simp [MvPolynomial.totalDegree_X]
    omega

lemma evalPolyTuple_polyTameTwo_comp_bridgeEmbed (u : Fin 2 → ℝ) :
    evalPolyTuple polyTameTwo (bridgeEmbed 2 u) =
      ![u 1, (bridgeEmbed 2 u 2 - 1 / 2) * (bridgeEmbed 2 u 0 + (1 + u 1 ^ 2))] := by
  ext j
  fin_cases j
  · change MvPolynomial.eval (bridgeEmbed 2 u) (MvPolynomial.X 1) = u 1
    rw [MvPolynomial.eval_X, bridgeEmbed_apply_one]
  · change MvPolynomial.eval (bridgeEmbed 2 u)
        ((MvPolynomial.X 2 - MvPolynomial.C (1 / 2)) *
          (MvPolynomial.X 0 + MvPolynomial.C 1 + MvPolynomial.X 1 ^ 2)) =
      (bridgeEmbed 2 u 2 - 1 / 2) * (bridgeEmbed 2 u 0 + (1 + u 1 ^ 2))
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      bridgeEmbed_apply_one]
    ring

private lemma bridgeCoord2_two_eq (t v : ℝ) :
    bridgeEmbed 2 ![t, v] 2 = 1 - cellDrop 0 t v := by
  rw [bridgeEmbed_apply_two, bridgeHeight_def]
  norm_num

private lemma bridgeWave_two_ge_neg_one (r : ℝ) : -1 ≤ bridgeWave 2 r := by
  have hl : (2 : ℕ) ≤ 2 := le_rfl
  rcases le_or_gt r 0 with hr | hr
  · rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [bridgeWave_zero hl]
    · rw [← bridgeWave_zero hl]
      exact (bridgeWave_strictAnti_on_Iic_zero hl hr le_rfl hlt).le
  · have hrefl := bridgeWave_reflect hl r
    have harg : 2 * ((2 : ℕ) : ℝ) - 4 - r = -r := by
      simp only [Nat.cast_ofNat]
      ring
    rw [harg, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_mul] at hrefl
    rw [← hrefl, ← bridgeWave_zero hl]
    exact (bridgeWave_strictAnti_on_Iic_zero hl (show -r ≤ 0 by linarith)
      le_rfl (show -r < 0 by linarith)).le

private lemma bridgeWave_two_even (r : ℝ) : bridgeWave 2 (-r) = bridgeWave 2 r := by
  have hrefl := bridgeWave_reflect (le_rfl : 2 ≤ 2) r
  have harg : 2 * ((2 : ℕ) : ℝ) - 4 - r = -r := by
    simp only [Nat.cast_ofNat]
    ring
  rwa [harg, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_mul] at hrefl

/-- `(evalPolyTuple polyTameTwo) ∘ (bridgeEmbed 2)` is a global `C^∞` diffeomorphism
`(Fin 2 → ℝ) → (Fin 2 → ℝ)` (Example 2, `\label{second_example}`). -/
lemma polyTameTwo_slice_bijective_and_localDiffeomorph :
    Function.Bijective (evalPolyTuple polyTameTwo ∘ bridgeEmbed 2) ∧
      IsLocalDiffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞
        (evalPolyTuple polyTameTwo ∘ bridgeEmbed 2) := by
  let h : (Fin 2 → ℝ) → ℝ := fun u ↦
    (bridgeEmbed 2 u 2 - 1 / 2) * (bridgeEmbed 2 u 0 + (1 + u 1 ^ 2))
  have hcd : ContDiff ℝ ∞ h := by
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
      (n := ∞).comp (contDiff_bridgeEmbed 2)
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff (n := ∞)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
      (n := ∞).comp (contDiff_bridgeEmbed 2)
    exact (h2.sub contDiff_const).mul (h0.add (contDiff_const.add (h1.pow 2)))
  have hneg : ∀ r v : ℝ, deriv (fun t ↦ h ![t, v]) r < 0 := by
    intro r v
    have hsqrt_pos : 0 < Real.sqrt (v ^ 2 + 1 / 2) := by positivity
    have hsqrt_lt : Real.sqrt (v ^ 2 + 1 / 2) < 1 + v ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_nonneg v]
    have hx_pos : 0 < bridgeEmbed 2 ![r, v] 0 + (1 + v ^ 2) := by
      rw [bridgeEmbed_apply_zero]
      have hw_ge := bridgeWave_two_ge_neg_one r
      change 0 < bridgeWave 2 r * Real.sqrt (v ^ 2 + 1 / 2) + (1 + v ^ 2)
      nlinarith
    have hdz : HasDerivAt (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 2 - 1 / 2)
        (-deriv (cellDrop 0 · v) r) r := by
      have hfn : (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 2 - 1 / 2) =
          fun t : ℝ ↦ (1 - cellDrop 0 t v) - 1 / 2 := by
        funext t; rw [bridgeCoord2_two_eq]
      rw [hfn]
      have hd : HasDerivAt (cellDrop 0 · v) (deriv (cellDrop 0 · v) r) r :=
        (((contDiff_cellDrop 0).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) r).hasDerivAt
      convert ((hasDerivAt_const r (1 : ℝ)).sub hd).sub_const (1 / 2) using 1
      ring
    have hdx : HasDerivAt (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 0 + (1 + v ^ 2))
        (deriv (bridgeWave 2) r * Real.sqrt (v ^ 2 + 1 / 2)) r := by
      have hfn : (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 0 + (1 + v ^ 2)) =
          fun t : ℝ ↦ bridgeWave 2 t * Real.sqrt (v ^ 2 + 1 / 2) + (1 + v ^ 2) := by
        funext t
        rw [bridgeEmbed_apply_zero]
        rfl
      rw [hfn]
      have hwd : HasDerivAt (bridgeWave 2) (deriv (bridgeWave 2) r) r :=
        ((contDiff_bridgeWave 2).differentiable (by decide) r).hasDerivAt
      exact (hwd.mul_const (Real.sqrt (v ^ 2 + 1 / 2))).add_const (1 + v ^ 2)
    have hmul_d := hdz.mul hdx
    have hfn_eq : (fun t : ℝ ↦ h ![t, v]) =
        (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 2 - 1 / 2) *
          (fun t : ℝ ↦ bridgeEmbed 2 ![t, v] 0 + (1 + v ^ 2)) := rfl
    rw [hfn_eq, hmul_d.deriv]
    have hterm1_nonpos :
        (-deriv (cellDrop 0 · v) r) * (bridgeEmbed 2 ![r, v] 0 + (1 + v ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (deriv_cellDrop_nonneg 0 r v)) hx_pos.le
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hz_gt : 0 < bridgeEmbed 2 ![r, v] 2 - 1 / 2 := by
        rw [bridgeCoord2_two_eq]
        have hlt := cellDrop_lt_half (m := 0) (v := v) (by simpa using hr)
        linarith
      have hdw_neg := deriv_bridgeWave_neg_of_lt_zero (le_rfl : 2 ≤ 2) hr
      have hterm2_neg : (bridgeEmbed 2 ![r, v] 2 - 1 / 2) *
          (deriv (bridgeWave 2) r * Real.sqrt (v ^ 2 + 1 / 2)) < 0 :=
        mul_neg_of_pos_of_neg hz_gt (mul_neg_of_neg_of_pos hdw_neg hsqrt_pos)
      linarith
    · have hdz_pos : 0 < deriv (cellDrop 0 · v) 0 := by
        simpa using deriv_cellDrop_mid_pos 0 v
      have hterm1_neg :
          (-deriv (cellDrop 0 · v) 0) * (bridgeEmbed 2 ![0, v] 0 + (1 + v ^ 2)) < 0 :=
        mul_neg_of_neg_of_pos (neg_neg_of_pos hdz_pos) hx_pos
      have hdw_zero : deriv (bridgeWave 2) 0 = 0 := by
        have hev : bridgeWave 2 =ᶠ[𝓝 (0 : ℝ)] fun t ↦ -Real.cos ((Real.pi / 2) * t) := by
          filter_upwards [(isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).mem_nhds
            ⟨by norm_num, by norm_num⟩] with t ht
          exact bridgeWave_eq_neg_cos (le_rfl : 2 ≤ 2) ht.1.le (by norm_num; linarith [ht.2])
        have hd : HasDerivAt (fun t : ℝ ↦ -Real.cos ((Real.pi / 2) * t))
            ((Real.pi / 2) * Real.sin ((Real.pi / 2) * 0)) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.pi / 2)
          convert ((Real.hasDerivAt_cos ((Real.pi / 2) * 0)).comp 0 h1).neg using 1
          · rfl
          · ring
        rw [hev.deriv_eq, hd.deriv]
        simp
      rw [hdw_zero]
      linarith
    · have hz_lt : bridgeEmbed 2 ![r, v] 2 - 1 / 2 < 0 := by
        rw [bridgeCoord2_two_eq]
        have hgt := cellDrop_gt_half (m := 0) (v := v) (by simpa using hr)
        linarith
      have hdw_pos : 0 < deriv (bridgeWave 2) r := by
        have hcomp :
            HasDerivAt (fun t : ℝ ↦ bridgeWave 2 (-t)) (-deriv (bridgeWave 2) (-r)) r := by
          have hd := ((contDiff_bridgeWave 2).differentiable (by decide) (-r)).hasDerivAt
          convert hd.comp r (hasDerivAt_id r).neg using 1
          · funext t; rfl
          · ring
        have hfun : (fun t : ℝ ↦ bridgeWave 2 (-t)) = bridgeWave 2 := funext bridgeWave_two_even
        rw [hfun] at hcomp
        rw [hcomp.deriv]
        linarith [deriv_bridgeWave_neg_of_lt_zero (le_rfl : 2 ≤ 2) (neg_lt_zero.mpr hr)]
      have hterm2_neg : (bridgeEmbed 2 ![r, v] 2 - 1 / 2) *
          (deriv (bridgeWave 2) r * Real.sqrt (v ^ 2 + 1 / 2)) < 0 :=
        mul_neg_of_neg_of_pos hz_lt (mul_pos hdw_pos hsqrt_pos)
      linarith
  have hbot : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atBot atTop := by
    intro v
    have hev : (fun t ↦ h ![t, v]) =ᶠ[atBot]
        fun t ↦ (1 / 2 : ℝ) * ((Real.pi / 2) * (-t - 1) * Real.sqrt (v ^ 2 + 1 / 2) +
          (1 + v ^ 2)) := by
      filter_upwards [eventually_le_atBot (-2 : ℝ)] with t ht
      dsimp only [h]
      rw [bridgeCoord2_two_eq, cellDrop_of_le (m := 0) (by norm_num; linarith),
        bridgeEmbed_apply_zero]
      change (1 - 0 - 1 / 2) * (bridgeWave 2 t * Real.sqrt (v ^ 2 + 1 / 2) + (1 + v ^ 2)) = _
      rw [bridgeWave_of_le_neg_two ht]
      ring
    rw [tendsto_congr' hev]
    have hlin : Tendsto (fun t : ℝ ↦ (Real.pi / 2) * (-t - 1)) atBot atTop := by
      have hneg1 : Tendsto (fun t : ℝ ↦ -t - 1) atBot atTop :=
        tendsto_neg_atBot_atTop.atTop_add tendsto_const_nhds
      exact hneg1.const_mul_atTop (by positivity)
    have hmul := hlin.atTop_mul_const (by positivity : 0 < Real.sqrt (v ^ 2 + 1 / 2))
    exact (hmul.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have htop : ∀ v : ℝ, Tendsto (fun t ↦ h ![t, v]) atTop atBot := by
    intro v
    have hev : (fun t ↦ h ![t, v]) =ᶠ[atTop]
        fun t ↦ -(1 / 2 : ℝ) * ((Real.pi / 2) * (t - 1) * Real.sqrt (v ^ 2 + 1 / 2) +
          (1 + v ^ 2)) := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      dsimp only [h]
      rw [bridgeCoord2_two_eq, cellDrop_of_ge (m := 0) (by norm_num; linarith),
        bridgeEmbed_apply_zero]
      change (1 - 1 - 1 / 2) * (bridgeWave 2 t * Real.sqrt (v ^ 2 + 1 / 2) + (1 + v ^ 2)) = _
      rw [bridgeWave_of_ge_top (le_rfl : 2 ≤ 2) (by norm_num; linarith)]
      have hpow : ((-1 : ℝ) ^ (2 : ℕ)) = 1 := by norm_num
      rw [hpow]
      ring
    rw [tendsto_congr' hev]
    have hlin : Tendsto (fun t : ℝ ↦ (Real.pi / 2) * (t - 1)) atTop atTop := by
      have hsub : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      exact hsub.const_mul_atTop (by positivity)
    have hmul := hlin.atTop_mul_const (by positivity : 0 < Real.sqrt (v ^ 2 + 1 / 2))
    have hpos_tend : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) *
        ((Real.pi / 2) * (t - 1) * Real.sqrt (v ^ 2 + 1 / 2) + (1 + v ^ 2))) atTop atTop :=
      (hmul.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have hneg_tend := tendsto_neg_atTop_atBot.comp hpos_tend
    convert hneg_tend using 1
    funext t
    simp only [Function.comp_apply]
    ring
  have hmain := bijective_and_isLocalDiffeomorph_slice h hcd hneg hbot htop
  have heq : evalPolyTuple polyTameTwo ∘ bridgeEmbed 2 = fun u ↦ ![u 1, h u] := by
    funext u
    exact evalPolyTuple_polyTameTwo_comp_bridgeEmbed u
  rwa [heq]

/-- `bridgeEmbed 2` restricted to `⊤ : Opens (Fin 2 → ℝ)` is polynomially tamed of degree `3` via
`polyTameTwo` (Example 2, `\label{second_example}`). -/
theorem isPolynomiallyTamed_bridgeEmbed_two :
    IsPolynomiallyTamed (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ))
      (fun u : (⊤ : TopologicalSpace.Opens (Fin 2 → ℝ)) ↦ bridgeEmbed 2 u.1) 3 := by
  obtain ⟨hbij, hld⟩ := polyTameTwo_slice_bijective_and_localDiffeomorph
  refine ⟨polyTameTwo, polyTameTwo_deg, fun u₁ u₂ heq ↦ Subtype.ext (hbij.1 heq), fun u ↦ ?_⟩
  exact (TauCeti.isLocalDiffeomorph_subtype_val u).comp
    (P := Fin 2 → ℝ) (K := 𝓘(ℝ, Fin 2 → ℝ)) (hld u.1)

/-- **Example 2 (`\label{second_example}`)**: there exists a `C^∞` flow on `Fin 2 → ℝ` with two
isolated equilibria `(±1, 0)` (conjugate to `planarTwoEquilibriaFlow`) admitting a global
super-linearizing embedding into `SymPolySpace 3 3` (`dim = 20`). -/
theorem exists_superLinearizing_planarTwoEquilibriaFlow :
    ∃ (Φ' : _root_.Flow ℝ (Fin 2 → ℝ))
      (h : Diffeomorph 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) (Fin 2 → ℝ) ∞)
      (T : SymPolySpace 3 3 ≃L[ℝ] (Fin (2 + (Fintype.card (MultiIndexDegLE 3 3) - 2)) → ℝ)),
      Φ' = h.conjSmoothFlow planarTwoEquilibriaFlow ∧
      IsGlobalSuperLinearizingEmbedding Φ'
        ((T ∘ veroneseDelta 3 3 ∘ bridgeEmbed 2) ∘ h.symm) := by
  obtain ⟨h, T, hglob⟩ :=
    exists_globalSmoothConjugacy_globalSuperLinearizing_of_isPolynomiallyTamed
      (by decide : 1 ≤ 3)
      (isLinearizingEmbeddingIn_planarMultiEquilibriaFlow (by decide : 2 ≤ 2))
      polyTameTwo_deg
      polyTameTwo_slice_bijective_and_localDiffeomorph.1
      polyTameTwo_slice_bijective_and_localDiffeomorph.2
  exact ⟨h.conjSmoothFlow planarTwoEquilibriaFlow, h, T, rfl, hglob⟩

end ExampleTwo

end Papers.arxiv_2306_15126
