module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05499.LorentzNonNull

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lorentzian Non-Null Ruling Theorem `\label{L-1}` (Section 4a)

Full formalization and sharp repair of Theorem `\label{L-1}` in Section 4a of Muhittin Evren
Aydin and Ayla Erdur Kara, *"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), proved with
standard Lean axioms:

- **Striction-frame nonexistence** (`lorentz_L1_of_orth_and_striction`): when
  $\langle \gamma', w \rangle_L = 0$ and $\langle \gamma', w' \rangle_L = 0$, no non-conical
  ($P \neq 0$) solution to auxiliary Eq. (3) with $\alpha_3 \neq 0$ exists.
- **General non-orthogonality impossibility** (`lorentz_L1_noncylindrical_impossible`): for
  $\alpha_3 \neq 0$ and $2\alpha_3 + 1 \neq 0$, even without assuming
  $\langle \gamma', w \rangle_L = 0$, no unit-speed ruling / striction-frame non-conical solution
  exists.
- **Reparametrization and striction shift invariance**
  (`satisfiesLorentzAuxEqOn_ruled_reparam_shift`): proves invariance of Eq. (3), $G$, the
  discriminant scaling $\widetilde{E}\widetilde{G} - \widetilde{F}^2 = c^2 (EG - F^2)$, and
  spacelikeness under $(u, t') \mapsto (\varphi(u), t' + \lambda(u))$.
- **Repaired Theorem `\label{L-1}`** (`lorentz_L1_repaired`,
  `lorentz_L1_impossible_of_lorentzP_ne_zero`, `lorentz_L1_isAlphaSingularMaximal`): for any
  $C^3$ ruled surface with $\langle w, w \rangle_L = 1$ and $w'$ non-null wherever nonzero,
  satisfying Eq. (3) with $\alpha_3 \neq 0, 2\alpha_3 + 1 \neq 0$ (respectively,
  `IsAlphaSingularMaximalOn α` with $\alpha \neq 0, 4\alpha + 1 \neq 0$), either $w$ is
  cylindrical on $I$ or $P(s) = (\gamma'(s), w(s), w'(s)) = 0$ identically on $I$.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Calculus and Lorentzian Inner Product Helpers -/

section Helpers

private lemma differentiableAt_deriv_of_contDiffOn_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.deriv_of_isOpen hI (m := 1) (by norm_num)).contDiffAt
    (hI.mem_nhds hs)).differentiableAt one_ne_zero

private lemma lorentzInner_w_deriv_eq_zero {w : ℝ → 𝕃³} {I : Set ℝ} {s : ℝ} (hI : IsOpen I)
    (hw : DifferentiableAt ℝ w s) (hww : ∀ r ∈ I, lorentzInner (w r) (w r) = 1)
    (hs : s ∈ I) : lorentzInner (w s) (deriv w s) = 0 := by
  have hev : (fun r ↦ lorentzInner (w r) (w r)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hww
  have hd := (hasDerivAt_lorentzInner hw.hasDerivAt hw.hasDerivAt).unique
    ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  rw [lorentzInner_comm (deriv w s) (w s)] at hd
  linarith

private lemma hasDerivAt_lorentzInner_const {u : ℝ → 𝕃³} {u' v : 𝕃³} {s : ℝ}
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun r ↦ lorentzInner (u r) v) (lorentzInner u' v) s := by
  simpa only [lorentzInner_zero_right, add_zero] using
    hasDerivAt_lorentzInner hu (hasDerivAt_const s v)

private lemma hasDerivAt_det3_const_right {u w : ℝ → 𝕃³} {u' w' v : 𝕃³} {s : ℝ}
    (hu : HasDerivAt u u' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun r ↦ det3 (u r) (w r) v)
      (det3 u' (w s) v + det3 (u s) w' v) s := by
  simpa only [det3_zero_right, add_zero] using hasDerivAt_det3 hu hw (hasDerivAt_const s v)

private lemma contDiffOn_lorentzInner {n : ℕ∞ω} {u v : ℝ → 𝕃³} {s : Set ℝ}
    (hu : ContDiffOn ℝ n u s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun r ↦ lorentzInner (u r) (v r)) s := by
  have hu_c := contDiffOn_pi.mp hu
  have hv_c := contDiffOn_pi.mp hv
  have hsum : ContDiffOn ℝ n
      (fun r ↦ u r 0 * v r 0 + u r 1 * v r 1 - u r 2 * v r 2) s :=
    (((hu_c 0).mul (hv_c 0)).add ((hu_c 1).mul (hv_c 1))).sub ((hu_c 2).mul (hv_c 2))
  exact hsum.congr fun r _ ↦ lorentzInner_apply (u r) (v r)

private lemma contDiffOn_lorentzCross {n : ℕ∞ω} {u v : ℝ → 𝕃³} {s : Set ℝ}
    (hu : ContDiffOn ℝ n u s) (hv : ContDiffOn ℝ n v s) :
    ContDiffOn ℝ n (fun r ↦ lorentzCross (u r) (v r)) s := by
  have hu_c := contDiffOn_pi.mp hu
  have hv_c := contDiffOn_pi.mp hv
  rw [contDiffOn_pi]
  intro k
  fin_cases k
  · exact ((hu_c 1).mul (hv_c 2)).sub ((hu_c 2).mul (hv_c 1))
  · exact ((hu_c 2).mul (hv_c 0)).sub ((hu_c 0).mul (hv_c 2))
  · exact (((hu_c 0).mul (hv_c 1)).sub ((hu_c 1).mul (hv_c 0))).neg

private lemma contDiffOn_lorentzP_of_deriv {n : ℕ∞ω} {γ w : ℝ → 𝕃³} {s : Set ℝ}
    (hw : ContDiffOn ℝ n w s) (hdw : ContDiffOn ℝ n (deriv w) s)
    (hdγ : ContDiffOn ℝ n (deriv γ) s) :
    ContDiffOn ℝ n (lorentzP γ w) s := by
  have hfun : lorentzP γ w =
      fun r ↦ lorentzInner (lorentzCross (w r) (deriv w r)) (deriv γ r) :=
    funext fun r ↦ lorentzP_apply γ w r
  rw [hfun]
  exact contDiffOn_lorentzInner (contDiffOn_lorentzCross hw hdw) hdγ

private lemma deriv_eq_zero_of_eqOn_nhds {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {s c df : ℝ} (hs : s ∈ I) (hf : ∀ r ∈ I, f r = c) (hd : HasDerivAt f df s) :
    df = 0 := by
  have hev : f =ᶠ[𝓝 s] fun _ ↦ c := Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hf
  exact hd.unique ((hasDerivAt_const s c).congr_of_eventuallyEq hev)

private lemma fin2_eq_cons (q : Fin 2 → ℝ) : q = ![q 0, q 1] := by
  ext i; fin_cases i <;> rfl

end Helpers

/-! ### 2. Striction-Frame and Non-Orthogonal Nonexistence (`lorentz_L1_*`) -/

section NonexistenceFrames

private lemma lorentz_L1_orth_eqs {γ w : ℝ → 𝕃³} {I J : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hI : IsOpen I) (hJo : IsOpen J) (hJne : J.Nonempty) (hδ : δ = 1 ∨ δ = -1) (hα : α₃ ≠ 0)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0)
    (hstr : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv w s) = 0)
    (hP : ∀ s ∈ I, lorentzP γ w s ≠ 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    ∀ s ∈ I,
      deriv (lorentzP γ w) s = 0 ∧
        lorentzQ w s * lorentzInner (γ s) v =
          α₃ * lorentzP γ w s * lorentzInner (deriv w s) v ∧
        lorentzQ w s * lorentzInner (w s) v = -(α₃ * δ * det3 (w s) (deriv w s) v) ∧
        lorentzP γ w s * lorentzInner (deriv w s) v * lorentzInner (w s) v +
          δ * det3 (w s) (deriv w s) v * lorentzInner (γ s) v = 0 := by
  obtain ⟨t₀, t₁, t₂, t₃, ht₀, ht₁, ht₂, ht₃, h01, h02, h03, h12, h13, h23⟩ :=
    four_distinct_of_isOpen_nonempty hJo hJne
  have hpoly := lorentz_nonNull_poly_eq hI hδ hγ hw hww hdw_sq hstr hhalf haux
  intro s hs
  have hc := cubic_coeffs_zero ⟨t₀, t₁, t₂, t₃, ht₀, ht₁, ht₂, ht₃, h01, h02, h03, h12, h13,
    h23⟩ (fun t ht ↦ hpoly s hs t ht)
  rw [hγw s hs] at hc
  rcases hc with ⟨hc0, hc1, hc2, hc3⟩
  have hP'_z : deriv (lorentzP γ w) s * lorentzInner (γ s) v = 0 := by
    linear_combination -(hc1 + lorentzP γ w s ^ 2 * hc3)
  have hP'_y : lorentzP γ w s ^ 2 * (deriv (lorentzP γ w) s * lorentzInner (w s) v) = 0 := by
    linear_combination -(hc0 + lorentzP γ w s ^ 2 * hc2)
  have hP'_y' : deriv (lorentzP γ w) s * lorentzInner (w s) v = 0 :=
    (mul_eq_zero.mp hP'_y).resolve_left (pow_ne_zero 2 (hP s hs))
  have hpos : 0 < lorentzInner (γ s) v + t₀ * lorentzInner (w s) v := by
    have h1 := (mem_lorentzHalfSpace_iff v _).mp (hhalf ![s, t₀] hs ht₀)
    simpa only [lorentzRuledSurface_apply, lorentzInner_add_left,
      lorentzInner_smul_left] using h1
  have hmul :
      (lorentzInner (γ s) v + t₀ * lorentzInner (w s) v) * deriv (lorentzP γ w) s = 0 := by
    linear_combination hP'_z + t₀ * hP'_y'
  have hP'_zero : deriv (lorentzP γ w) s = 0 := (mul_eq_zero.mp hmul).resolve_left hpos.ne'
  have hQz : lorentzQ w s * lorentzInner (γ s) v =
      α₃ * lorentzP γ w s * lorentzInner (deriv w s) v := by
    have hm : lorentzP γ w s ^ 2 * (lorentzQ w s * lorentzInner (γ s) v -
        α₃ * lorentzP γ w s * lorentzInner (deriv w s) v) = 0 := by
      linear_combination hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 (hP s hs)))
  have hQy : lorentzQ w s * lorentzInner (w s) v = -(α₃ * δ * det3 (w s) (deriv w s) v) := by
    linear_combination -hc3
  have hrel : lorentzP γ w s * lorentzInner (deriv w s) v * lorentzInner (w s) v +
      δ * det3 (w s) (deriv w s) v * lorentzInner (γ s) v = 0 := by
    have hm : α₃ * (lorentzP γ w s * lorentzInner (deriv w s) v * lorentzInner (w s) v +
        δ * det3 (w s) (deriv w s) v * lorentzInner (γ s) v) = 0 := by
      linear_combination -lorentzInner (w s) v * hQz + lorentzInner (γ s) v * hQy
    exact (mul_eq_zero.mp hm).resolve_left hα
  exact ⟨hP'_zero, hQz, hQy, hrel⟩

private lemma lorentz_frame_inner_v_sq {w : ℝ → 𝕃³} {I : Set ℝ} {δ : ℝ} (v : 𝕃³)
    (hI : IsOpen I) (hδ : δ = 1 ∨ δ = -1) (hw : ContDiffOn ℝ 2 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ) {s : ℝ} (hs : s ∈ I) :
    lorentzInner v v = lorentzInner (w s) v ^ 2 +
      δ * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2) := by
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have h01_w : lorentzInner (w s) (deriv w s) = 0 :=
    lorentzInner_w_deriv_eq_zero hI
      ((hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)) hww hs
  have hcc : lorentzInner (lorentzCross (w s) (deriv w s)) (lorentzCross (w s) (deriv w s)) =
      -δ := by
    rw [lorentzInner_lorentzCross_self, hww s hs, hdw_sq s hs, h01_w]
    ring
  have hv_exp := lorentz_nonNull_basis_expansion (u := v) hδ (hww s hs) h01_w (hdw_sq s hs)
  have hcv : lorentzInner v (lorentzCross (w s) (deriv w s)) = det3 (w s) (deriv w s) v := by
    rw [lorentzInner_comm, lorentzInner_lorentzCross_eq_det3]
  conv_lhs => rw [hv_exp, hcv]
  simp only [lorentzInner_sub_left, lorentzInner_sub_right, lorentzInner_add_left,
    lorentzInner_add_right, lorentzInner_smul_left, lorentzInner_smul_right,
    hww s hs, h01_w, lorentzInner_comm (deriv w s) (w s), hdw_sq s hs,
    lorentzInner_comm (w s) (lorentzCross (w s) (deriv w s)),
    lorentzInner_lorentzCross_left,
    lorentzInner_comm (deriv w s) (lorentzCross (w s) (deriv w s)),
    lorentzInner_lorentzCross_right, hcc]
  rw [lorentzInner_comm v (w s), lorentzInner_comm v (deriv w s)]
  linear_combination δ * (lorentzInner (deriv w s) v ^ 2 -
    det3 (w s) (deriv w s) v ^ 2) * hδ_sq

private lemma lorentz_L1_orth_rel_deriv {γ w : ℝ → 𝕃³} {I : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hI : IsOpen I) (hδ : δ = 1 ∨ δ = -1)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0)
    (hstr : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv w s) = 0)
    (hP : ∀ s ∈ I, lorentzP γ w s ≠ 0)
    (hP'_zero : ∀ s ∈ I, deriv (lorentzP γ w) s = 0)
    (hQz : ∀ s ∈ I, lorentzQ w s * lorentzInner (γ s) v =
      α₃ * lorentzP γ w s * lorentzInner (deriv w s) v)
    (hQy : ∀ s ∈ I, lorentzQ w s * lorentzInner (w s) v = -(α₃ * δ * det3 (w s) (deriv w s) v))
    (hrel : ∀ s ∈ I, lorentzP γ w s * lorentzInner (deriv w s) v * lorentzInner (w s) v +
      δ * det3 (w s) (deriv w s) v * lorentzInner (γ s) v = 0)
    {s : ℝ} (hs : s ∈ I) :
    -δ * lorentzInner (w s) v ^ 2 +
      (1 - α₃) * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2) = 0 := by
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hγ_d := (hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
  have hw_d := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
  have hdγ_d := differentiableAt_deriv_of_contDiffOn_two hI hγ hs
  have hdw_d := differentiableAt_deriv_of_contDiffOn_two hI (hw.of_le (by norm_num)) hs
  obtain ⟨hγ_exp, hw2_exp, hcross_d⟩ :=
    lorentz_nonNull_frame_derivs hI hs (hw.of_le (by norm_num)) hδ hww hdw_sq (hstr s hs)
  have hγv : lorentzInner (deriv γ s) v = -(δ * lorentzP γ w s * det3 (w s) (deriv w s) v) := by
    rw [hγ_exp, hγw s hs, zero_smul, zero_sub, lorentzInner_neg_left,
      lorentzInner_smul_left, lorentzInner_lorentzCross_eq_det3]
  have hw2v : lorentzInner (deriv (deriv w) s) v =
      -(δ * (lorentzInner (w s) v + lorentzQ w s * det3 (w s) (deriv w s) v)) := by
    rw [hw2_exp, lorentzInner_smul_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_lorentzCross_eq_det3]
    ring
  have hD_has : HasDerivAt (fun r ↦ det3 (w r) (deriv w r) v)
      (-(δ * lorentzQ w s * lorentzInner (deriv w s) v)) s := by
    have hcr := hasDerivAt_lorentzCross hw_d.hasDerivAt hdw_d.hasDerivAt
    have hcr' : HasDerivAt (fun r ↦ lorentzCross (w r) (deriv w r))
        (-(δ * lorentzQ w s) • deriv w s) s := by
      rwa [← hcr.deriv, hcross_d] at hcr
    have hfun : (fun r ↦ det3 (w r) (deriv w r) v) =
        fun r ↦ lorentzInner (lorentzCross (w r) (deriv w r)) v :=
      funext fun r ↦ (lorentzInner_lorentzCross_eq_det3 (w r) (deriv w r) v).symm
    rw [hfun]
    simpa only [lorentzInner_smul_left, neg_mul, mul_assoc] using
      hasDerivAt_lorentzInner_const hcr' (v := v)
  have hP_has : HasDerivAt (lorentzP γ w) 0 s := by
    have hcr := hasDerivAt_lorentzCross hw_d.hasDerivAt hdw_d.hasDerivAt
    have hPd := hasDerivAt_lorentzInner hcr hdγ_d.hasDerivAt
    have hfun : (fun r ↦ lorentzInner (lorentzCross (w r) (deriv w r)) (deriv γ r)) =
        lorentzP γ w := funext fun r ↦ (lorentzP_apply γ w r).symm
    rw [hfun] at hPd
    rwa [← hPd.deriv, hP'_zero s hs] at hPd
  have hy_has : HasDerivAt (fun r ↦ lorentzInner (w r) v) (lorentzInner (deriv w s) v) s :=
    hasDerivAt_lorentzInner_const hw_d.hasDerivAt (v := v)
  have hz_has : HasDerivAt (fun r ↦ lorentzInner (γ r) v)
      (-(δ * lorentzP γ w s * det3 (w s) (deriv w s) v)) s := by
    simpa only [hγv] using hasDerivAt_lorentzInner_const hγ_d.hasDerivAt (v := v)
  have hz'_has : HasDerivAt (fun r ↦ lorentzInner (deriv w r) v)
      (-(δ * (lorentzInner (w s) v + lorentzQ w s * det3 (w s) (deriv w s) v))) s := by
    simpa only [hw2v] using hasDerivAt_lorentzInner_const hdw_d.hasDerivAt (v := v)
  have hprod := ((hP_has.mul hz'_has).mul hy_has).add ((hD_has.const_mul δ).mul hz_has)
  have hd0 := deriv_eq_zero_of_eqOn_nhds hI hs hrel hprod
  simp only [Pi.mul_apply] at hd0
  have hd_simp : lorentzP γ w s *
      (-δ * lorentzInner (w s) v ^ 2 +
        (1 - α₃) * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2)) = 0 := by
    linear_combination hd0 + δ * lorentzP γ w s * det3 (w s) (deriv w s) v * hQy s hs +
      lorentzInner (deriv w s) v * hQz s hs +
      ((1 - α₃) * lorentzP γ w s * det3 (w s) (deriv w s) v ^ 2 +
        lorentzQ w s * lorentzInner (deriv w s) v * lorentzInner (γ s) v) * hδ_sq
  exact (mul_eq_zero.mp hd_simp).resolve_left (hP s hs)

private lemma lorentz_L1_orth_elim {γ w : ℝ → 𝕃³} {I : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hIne : I.Nonempty) (hδ : δ = 1 ∨ δ = -1)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0)
    (hstr : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv w s) = 0)
    (hP : ∀ s ∈ I, lorentzP γ w s ≠ 0)
    (hQz : ∀ s ∈ I, lorentzQ w s * lorentzInner (γ s) v =
      α₃ * lorentzP γ w s * lorentzInner (deriv w s) v)
    (hQy : ∀ s ∈ I, lorentzQ w s * lorentzInner (w s) v = -(α₃ * δ * det3 (w s) (deriv w s) v))
    (hv_sq : ∀ s ∈ I, lorentzInner v v = lorentzInner (w s) v ^ 2 +
      δ * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2))
    (hy_sq : ∀ s ∈ I, (2 - α₃) * lorentzInner (w s) v ^ 2 = (1 - α₃) * lorentzInner v v) :
    False := by
  have hδ_ne : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  obtain ⟨s₀, hs₀⟩ := hIne
  by_cases hα2 : α₃ = 2
  · have h := hy_sq s₀ hs₀
    rw [hα2] at h
    have hlt : lorentzInner v v < 0 := hv
    linarith only [h, hlt]
  · by_cases hα1 : α₃ = 1
    · have hy_all : ∀ s ∈ I, lorentzInner (w s) v = 0 := fun s hs ↦ by
        have h := hy_sq s hs
        rw [hα1] at h
        have hsq : lorentzInner (w s) v ^ 2 = 0 := by linarith only [h]
        exact sq_eq_zero_iff.mp hsq
      have hz'_s₀ : lorentzInner (deriv w s₀) v = 0 := by
        have hw_d := (hw.contDiffAt (hI.mem_nhds hs₀)).differentiableAt (by norm_num)
        exact deriv_eq_zero_of_eqOn_nhds hI hs₀ hy_all
          (hasDerivAt_lorentzInner_const hw_d.hasDerivAt)
      have hD_s₀ : det3 (w s₀) (deriv w s₀) v = 0 := by
        have h := hQy s₀ hs₀
        rw [hy_all s₀ hs₀, mul_zero, hα1, one_mul] at h
        exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hδ_ne
      have hv0 := hv_sq s₀ hs₀
      rw [hy_all s₀ hs₀, hz'_s₀, hD_s₀] at hv0
      have hlt : lorentzInner v v < 0 := hv
      linarith only [hv0, hlt]
    · have hy_ne : ∀ s ∈ I, lorentzInner (w s) v ≠ 0 := fun s hs hy0 ↦ by
        have h := hy_sq s hs
        rw [hy0, zero_pow two_ne_zero, mul_zero] at h
        have hlt : lorentzInner v v < 0 := hv
        have h1 : 1 - α₃ = 0 := (mul_eq_zero.mp h.symm).resolve_right hlt.ne
        exact hα1 (by linarith only [h1])
      have hz'_all : ∀ s ∈ I, lorentzInner (deriv w s) v = 0 := fun s hs ↦ by
        have hw_d := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
        have hd :=
          ((hasDerivAt_lorentzInner_const hw_d.hasDerivAt (v := v)).pow 2).const_mul (2 - α₃)
        have h0 := deriv_eq_zero_of_eqOn_nhds hI hs hy_sq hd
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h0
        have h1 : (2 * (2 - α₃) * lorentzInner (w s) v) * lorentzInner (deriv w s) v = 0 := by
          linear_combination h0
        exact (mul_eq_zero.mp h1).resolve_left
          (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hα2))) (hy_ne s hs))
      have hw2_eq : ∀ s ∈ I, lorentzInner (w s) v + lorentzQ w s * det3 (w s) (deriv w s) v = 0 :=
        fun s hs ↦ by
          have hdw_d := differentiableAt_deriv_of_contDiffOn_two hI (hw.of_le (by norm_num)) hs
          obtain ⟨_, hw2_exp, _⟩ :=
            lorentz_nonNull_frame_derivs hI hs (hw.of_le (by norm_num)) hδ hww hdw_sq (hstr s hs)
          have h0 := deriv_eq_zero_of_eqOn_nhds hI hs hz'_all
            (hasDerivAt_lorentzInner_const hdw_d.hasDerivAt)
          rw [hw2_exp, lorentzInner_smul_left, lorentzInner_add_left, lorentzInner_smul_left,
            lorentzInner_lorentzCross_eq_det3] at h0
          exact (mul_eq_zero.mp (neg_eq_zero.mp (by linarith only [h0]))).resolve_left hδ_ne
      have hQ_ne : ∀ s ∈ I, lorentzQ w s ≠ 0 := fun s hs hQ0 ↦ by
        have h := hw2_eq s hs
        rw [hQ0, zero_mul, add_zero] at h
        exact hy_ne s hs h
      have hz_all : ∀ s ∈ I, lorentzInner (γ s) v = 0 := fun s hs ↦ by
        have h := hQz s hs
        rw [hz'_all s hs, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (hQ_ne s hs)
      have hD_s₀ : det3 (w s₀) (deriv w s₀) v = 0 := by
        have hγ_d := (hγ.contDiffAt (hI.mem_nhds hs₀)).differentiableAt (by norm_num)
        obtain ⟨hγ_exp, _, _⟩ :=
          lorentz_nonNull_frame_derivs hI hs₀ (hw.of_le (by norm_num)) hδ hww hdw_sq (hstr s₀ hs₀)
        have h0 := deriv_eq_zero_of_eqOn_nhds hI hs₀ hz_all
          (hasDerivAt_lorentzInner_const hγ_d.hasDerivAt)
        rw [hγ_exp, hγw s₀ hs₀, zero_smul, zero_sub, lorentzInner_neg_left,
          lorentzInner_smul_left, lorentzInner_lorentzCross_eq_det3] at h0
        exact (mul_eq_zero.mp (neg_eq_zero.mp (by linarith only [h0]))).resolve_left
          (mul_ne_zero hδ_ne (hP s₀ hs₀))
      have hy0 := hw2_eq s₀ hs₀
      rw [hD_s₀, mul_zero, add_zero] at hy0
      exact hy_ne s₀ hs₀ hy0

/-- **Striction-frame nonexistence for `\label{L-1}`**: in the non-null ruling and striction
frame ($\langle w, w \rangle_L = 1$, $\langle w', w' \rangle_L = \delta \in \{1, -1\}$,
$\langle \gamma', w \rangle_L = 0$, $\langle \gamma', w' \rangle_L = 0$), no non-conical
($P \neq 0$) solution to Eq. (3) with $\alpha_3 \neq 0$ exists on $I \times J$. -/
theorem lorentz_L1_of_orth_and_striction {γ w : ℝ → 𝕃³} {I J : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hIne : I.Nonempty) (hJo : IsOpen J)
    (hJne : J.Nonempty) (hδ : δ = 1 ∨ δ = -1) (hα : α₃ ≠ 0)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0)
    (hstr : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv w s) = 0)
    (hP : ∀ s ∈ I, lorentzP γ w s ≠ 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) : False := by
  have heqs := lorentz_L1_orth_eqs hI hJo hJne hδ hα hγ hw hww hdw_sq hγw hstr hP hhalf haux
  have hv_sq : ∀ s ∈ I, lorentzInner v v = lorentzInner (w s) v ^ 2 +
      δ * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2) := fun s hs ↦
    lorentz_frame_inner_v_sq v hI hδ (hw.of_le (by norm_num)) hww hdw_sq hs
  have hrel_deriv : ∀ s ∈ I,
      -δ * lorentzInner (w s) v ^ 2 +
        (1 - α₃) * (lorentzInner (deriv w s) v ^ 2 - det3 (w s) (deriv w s) v ^ 2) = 0 :=
    fun s hs ↦ lorentz_L1_orth_rel_deriv hI hδ hγ hw hww hdw_sq hγw hstr hP
      (fun r hr ↦ (heqs r hr).1) (fun r hr ↦ (heqs r hr).2.1)
      (fun r hr ↦ (heqs r hr).2.2.1) (fun r hr ↦ (heqs r hr).2.2.2) hs
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hy_sq : ∀ s ∈ I,
      (2 - α₃) * lorentzInner (w s) v ^ 2 = (1 - α₃) * lorentzInner v v := fun s hs ↦ by
    linear_combination -(δ * hrel_deriv s hs) + (1 - α₃) * (hv_sq s hs).symm -
      lorentzInner (w s) v ^ 2 * hδ_sq
  exact lorentz_L1_orth_elim hv hI hIne hδ hγ hw hww hdw_sq hγw hstr hP
    (fun r hr ↦ (heqs r hr).2.1) (fun r hr ↦ (heqs r hr).2.2.1) hv_sq hy_sq

/-- **General non-orthogonality impossibility for `\label{L-1}`**: in the non-null unit-speed
ruling and striction frame ($\langle w, w \rangle_L = 1$, $\langle w', w' \rangle_L = \delta$,
$\langle \gamma', w' \rangle_L = 0$), even without assuming $\langle \gamma', w \rangle_L = 0$,
no non-conical ($P \neq 0$) solution to Eq. (3) exists whenever $\alpha_3 \neq 0$ and
$2\alpha_3 + 1 \neq 0$. -/
theorem lorentz_L1_noncylindrical_impossible {γ w : ℝ → 𝕃³} {I J : Set ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hIne : I.Nonempty) (hJo : IsOpen J)
    (hJne : J.Nonempty) (hδ : δ = 1 ∨ δ = -1) (hα : α₃ ≠ 0) (hα' : 2 * α₃ + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_sq : ∀ s ∈ I, lorentzInner (deriv w s) (deriv w s) = δ)
    (hstr : ∀ s ∈ I, lorentzInner (deriv γ s) (deriv w s) = 0)
    (hP : ∀ s ∈ I, lorentzP γ w s ≠ 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) : False := by
  by_cases hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0
  · exact lorentz_L1_of_orth_and_striction hv hI hIne hJo hJne hδ hα hγ hw hww hdw_sq
      hγw hstr hP hhalf haux
  · push Not at hγw
    obtain ⟨s₀, hs₀, hp₀_ne⟩ := hγw
    obtain ⟨t₀, t₁, t₂, t₃, ht₀, ht₁, ht₂, ht₃, h01, h02, h03, h12, h13, h23⟩ :=
      four_distinct_of_isOpen_nonempty hJo hJne
    have hpoly := lorentz_nonNull_poly_eq hI hδ hγ hw hww hdw_sq hstr hhalf haux
    have hA : ∀ s ∈ I,
        let p₀ := lorentzInner (deriv γ s) (w s)
        let P := lorentzP γ w s
        let P' := deriv (lorentzP γ w) s
        let Q := lorentzQ w s
        let y := lorentzInner (w s) v
        let z := lorentzInner (γ s) v
        let z' := lorentzInner (deriv w s) v
        let D := det3 (w s) (deriv w s) v
        (P ^ 2 * Q * z - α₃ * P ^ 3 * z' - P * p₀ * z = 0) ∧
          (-(P' * z) + P ^ 2 * Q * y + α₃ * δ * P ^ 2 * D - P * p₀ * y = 0) ∧
          (-(Q * z) - P' * y + α₃ * P * z' = 0) ∧
          (-(Q * y) - α₃ * δ * D = 0) := fun s hs ↦
      cubic_coeffs_zero ⟨t₀, t₁, t₂, t₃, ht₀, ht₁, ht₂, ht₃, h01, h02, h03, h12, h13, h23⟩
        (fun t ht ↦ hpoly s hs t ht)
    have hsys1 : ∀ s ∈ I,
        lorentzInner (deriv γ s) (w s) * lorentzInner (γ s) v +
          lorentzP γ w s * deriv (lorentzP γ w) s * lorentzInner (w s) v = 0 := fun s hs ↦ by
      obtain ⟨hA0, _, hA2, _⟩ := hA s hs
      have hmul : lorentzP γ w s * (lorentzInner (deriv γ s) (w s) * lorentzInner (γ s) v +
          lorentzP γ w s * deriv (lorentzP γ w) s * lorentzInner (w s) v) = 0 := by
        linear_combination -(hA0 + lorentzP γ w s ^ 2 * hA2)
      exact (mul_eq_zero.mp hmul).resolve_left (hP s hs)
    have hsys2 : ∀ s ∈ I,
        deriv (lorentzP γ w) s * lorentzInner (γ s) v +
          lorentzP γ w s * lorentzInner (deriv γ s) (w s) * lorentzInner (w s) v = 0 :=
      fun s hs ↦ by
        obtain ⟨_, hA1, _, hA3⟩ := hA s hs
        linear_combination -(hA1 + lorentzP γ w s ^ 2 * hA3)
    have hsq_eq : ∀ s ∈ I,
        lorentzInner (deriv γ s) (w s) *
          (lorentzInner (γ s) v ^ 2 - (lorentzP γ w s * lorentzInner (w s) v) ^ 2) = 0 :=
      fun s hs ↦ by
        linear_combination lorentzInner (γ s) v * hsys1 s hs -
          lorentzP γ w s * lorentzInner (w s) v * hsys2 s hs
    have hy₀_ne : lorentzInner (w s₀) v ≠ 0 := fun hy0 ↦ by
      have h0 := hsq_eq s₀ hs₀
      rw [hy0, mul_zero, zero_pow two_ne_zero, sub_zero] at h0
      have hz0 : lorentzInner (γ s₀) v = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hp₀_ne)
      have hpos : 0 < lorentzInner (γ s₀) v + t₀ * lorentzInner (w s₀) v := by
        have h1 := (mem_lorentzHalfSpace_iff v _).mp (hhalf ![s₀, t₀] hs₀ ht₀)
        simpa only [lorentzRuledSurface_apply, lorentzInner_add_left,
          lorentzInner_smul_left] using h1
      rw [hz0, hy0, mul_zero, add_zero] at hpos
      exact lt_irrefl 0 hpos
    have hε : ∃ ε₀ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧
        lorentzInner (γ s₀) v = ε₀ * lorentzP γ w s₀ * lorentzInner (w s₀) v := by
      have h0 := (mul_eq_zero.mp (hsq_eq s₀ hs₀)).resolve_left hp₀_ne
      rcases mul_eq_zero.mp (show (lorentzInner (γ s₀) v - lorentzP γ w s₀ *
          lorentzInner (w s₀) v) * (lorentzInner (γ s₀) v + lorentzP γ w s₀ *
          lorentzInner (w s₀) v) = 0 by linear_combination h0) with h | h
      · exact ⟨1, Or.inl rfl, by linarith only [h]⟩
      · exact ⟨-1, Or.inr rfl, by linarith only [h]⟩
    obtain ⟨ε₀, hε₀, hz₀_eq⟩ := hε
    have hε_sq : ε₀ ^ 2 = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
    have hε_ne : ε₀ ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
    have hsum_ne : lorentzInner (γ s₀) v + ε₀ * lorentzP γ w s₀ * lorentzInner (w s₀) v ≠ 0 := by
      rw [hz₀_eq, ← two_mul]
      exact mul_ne_zero two_ne_zero
        (mul_ne_zero (mul_ne_zero hε_ne (hP s₀ hs₀)) hy₀_ne)
    have hp₀_cont : ContinuousAt (fun s ↦ lorentzInner (deriv γ s) (w s)) s₀ := by
      have h1 : ContDiffOn ℝ 1 (fun s ↦ lorentzInner (deriv γ s) (w s)) I :=
        contDiffOn_lorentzInner (hγ.deriv_of_isOpen hI (by norm_num))
          (hw.of_le (by norm_num))
      exact h1.continuousOn.continuousAt (hI.mem_nhds hs₀)
    have hsum_cont : ContinuousAt
        (fun s ↦ lorentzInner (γ s) v + ε₀ * lorentzP γ w s * lorentzInner (w s) v) s₀ := by
      have hdγ : ContDiffOn ℝ 1 (deriv γ) I := hγ.deriv_of_isOpen hI (by norm_num)
      have hdw : ContDiffOn ℝ 2 (deriv w) I := hw.deriv_of_isOpen hI (by norm_num)
      have hP_cd : ContDiffOn ℝ 1 (lorentzP γ w) I :=
        contDiffOn_lorentzP_of_deriv (hw.of_le (by norm_num)) (hdw.of_le (by norm_num)) hdγ
      have hz_cd : ContDiffOn ℝ 1 (fun s ↦ lorentzInner (γ s) v) I :=
        contDiffOn_lorentzInner (hγ.of_le (by norm_num)) contDiffOn_const
      have hy_cd : ContDiffOn ℝ 1 (fun s ↦ lorentzInner (w s) v) I :=
        contDiffOn_lorentzInner (hw.of_le (by norm_num)) contDiffOn_const
      exact (hz_cd.add ((contDiffOn_const.mul hP_cd).mul hy_cd)).continuousOn.continuousAt
        (hI.mem_nhds hs₀)
    have hev : ∀ᶠ s in 𝓝 s₀,
        s ∈ I ∧ lorentzInner (deriv γ s) (w s) ≠ 0 ∧
          lorentzInner (γ s) v + ε₀ * lorentzP γ w s * lorentzInner (w s) v ≠ 0 :=
      Filter.Eventually.and (hI.mem_nhds hs₀)
        ((hp₀_cont.eventually_ne hp₀_ne).and (hsum_cont.eventually_ne hsum_ne))
    have hz_ev : ∀ᶠ s in 𝓝 s₀,
        lorentzInner (γ s) v = ε₀ * lorentzP γ w s * lorentzInner (w s) v := by
      filter_upwards [hev] with s ⟨hs, hp₀_s, hsum_s⟩
      have h0 := (mul_eq_zero.mp (hsq_eq s hs)).resolve_left hp₀_s
      have hfac : (lorentzInner (γ s) v - ε₀ * lorentzP γ w s * lorentzInner (w s) v) *
          (lorentzInner (γ s) v + ε₀ * lorentzP γ w s * lorentzInner (w s) v) = 0 := by
        have hid : (lorentzInner (γ s) v - ε₀ * lorentzP γ w s * lorentzInner (w s) v) *
            (lorentzInner (γ s) v + ε₀ * lorentzP γ w s * lorentzInner (w s) v) =
            (lorentzInner (γ s) v ^ 2 - (lorentzP γ w s * lorentzInner (w s) v) ^ 2) -
              (ε₀ ^ 2 - 1) * (lorentzP γ w s * lorentzInner (w s) v) ^ 2 := by ring
        rw [hid, h0, hε_sq]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_s)
    have hP'_s₀ : deriv (lorentzP γ w) s₀ = -(ε₀ * lorentzInner (deriv γ s₀) (w s₀)) := by
      have h1 := hsys1 s₀ hs₀
      rw [hz₀_eq] at h1
      have hmul : lorentzP γ w s₀ * lorentzInner (w s₀) v *
          (deriv (lorentzP γ w) s₀ + ε₀ * lorentzInner (deriv γ s₀) (w s₀)) = 0 := by
        linear_combination h1
      have hres := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (hP s₀ hs₀) hy₀_ne)
      linarith only [hres]
    have hγ_cd := hγ.contDiffAt (hI.mem_nhds hs₀)
    have hw_cd := hw.contDiffAt (hI.mem_nhds hs₀)
    have hγ_d := hγ_cd.differentiableAt (by norm_num)
    have hw_d := hw_cd.differentiableAt (by norm_num)
    have hdγ_d := differentiableAt_deriv_of_contDiffOn_two hI hγ hs₀
    have hdw_d := differentiableAt_deriv_of_contDiffOn_two hI (hw.of_le (by norm_num)) hs₀
    have hP_has : HasDerivAt (lorentzP γ w) (deriv (lorentzP γ w) s₀) s₀ := by
      have hcr := hasDerivAt_lorentzCross hw_d.hasDerivAt hdw_d.hasDerivAt
      have hPd := hasDerivAt_lorentzInner hcr hdγ_d.hasDerivAt
      have hfun : (fun r ↦ lorentzInner (lorentzCross (w r) (deriv w r)) (deriv γ r)) =
          lorentzP γ w := funext fun r ↦ (lorentzP_apply γ w r).symm
      rw [hfun] at hPd
      exact hPd.differentiableAt.hasDerivAt
    have hz_has := hasDerivAt_lorentzInner_const hγ_d.hasDerivAt (v := v)
    have hy_has := hasDerivAt_lorentzInner_const hw_d.hasDerivAt (v := v)
    have hprod :
        HasDerivAt (fun r ↦ lorentzInner (γ r) v)
          (ε₀ * deriv (lorentzP γ w) s₀ * lorentzInner (w s₀) v +
            ε₀ * lorentzP γ w s₀ * lorentzInner (deriv w s₀) v) s₀ :=
      ((hP_has.const_mul ε₀).mul hy_has).congr_of_eventuallyEq hz_ev
    have hz'_eq := hz_has.unique hprod
    obtain ⟨hγ_exp, _, _⟩ :=
      lorentz_nonNull_frame_derivs hI hs₀ (hw.of_le (by norm_num)) hδ hww hdw_sq (hstr s₀ hs₀)
    have hγv : lorentzInner (deriv γ s₀) v =
        lorentzInner (deriv γ s₀) (w s₀) * lorentzInner (w s₀) v -
          δ * lorentzP γ w s₀ * det3 (w s₀) (deriv w s₀) v := by
      conv_lhs => rw [hγ_exp]
      rw [lorentzInner_sub_left, lorentzInner_smul_left, lorentzInner_smul_left,
        lorentzInner_lorentzCross_eq_det3]
    rw [hγv, hP'_s₀] at hz'_eq
    obtain ⟨_, _, hA2, hA3⟩ := hA s₀ hs₀
    rw [hz₀_eq, hP'_s₀] at hA2
    have hfinal : (2 * α₃ + 1) * lorentzInner (deriv γ s₀) (w s₀) * lorentzInner (w s₀) v = 0 := by
      linear_combination α₃ * hz'_eq - lorentzP γ w s₀ * hA3 + ε₀ * hA2 -
        ((α₃ + 1) * lorentzInner (deriv γ s₀) (w s₀) * lorentzInner (w s₀) v -
          lorentzQ w s₀ * lorentzP γ w s₀ * lorentzInner (w s₀) v) * hε_sq
    rcases mul_eq_zero.mp hfinal with h | h
    · exact absurd (mul_eq_zero.mp h) (not_or.mpr ⟨hα', hp₀_ne⟩)
    · exact hy₀_ne h

end NonexistenceFrames

/-! ### 3. Reparametrization and Striction Shift Invariance -/

section ReparamShift

private lemma reparam_shift_pointwise
    {γ w : ℝ → 𝕃³} {φ lam : ℝ → ℝ} {I U : Set ℝ}
    (hI : IsOpen I) (hU : IsOpen U)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hφ : ContDiffOn ℝ 2 φ U) (hlam : ContDiffOn ℝ 2 lam U)
    (hφ_mem : ∀ u ∈ U, φ u ∈ I)
    {v : 𝕃³} (q : Fin 2 → ℝ) (hu : q 0 ∈ U) :
    let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
    let wt : ℝ → 𝕃³ := w ∘ φ
    let X := lorentzRuledSurface γ w
    let Xt := lorentzRuledSurface γt wt
    let u := q 0
    let t' := q 1
    let p : Fin 2 → ℝ := ![φ u, t' + lam u]
    let c := deriv φ u
    let μ := deriv lam u
    let Xs := PseudoEuclidean.coordPartial 0 X p
    let Xt0 := PseudoEuclidean.coordPartial 1 X p
    let Xss := PseudoEuclidean.secondPartial 0 0 X p
    let Xst := PseudoEuclidean.secondPartial 0 1 X p
    Xt q = X p ∧
      lorentzG Xt q = lorentzG X p ∧
      lorentzF Xt q = c * lorentzF X p + μ * lorentzG X p ∧
      lorentzMetricDisc Xt q = c ^ 2 * lorentzMetricDisc X p ∧
      (lorentzG Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 0 Xt q) -
        2 * lorentzF Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 1 Xt q) +
        lorentzE Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 1 1 Xt q) =
        c ^ 3 * (lorentzG X p * det3 Xs Xt0 Xss - 2 * lorentzF X p * det3 Xs Xt0 Xst +
          lorentzE X p * det3 Xs Xt0 (PseudoEuclidean.secondPartial 1 1 X p))) ∧
      det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q) v =
        c * det3 Xs Xt0 v := by
  dsimp only
  let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  let wt : ℝ → 𝕃³ := w ∘ φ
  let X := lorentzRuledSurface γ w
  let Xt := lorentzRuledSurface γt wt
  have hwt_cd : ContDiffOn ℝ 2 wt U := hw.comp hφ (fun u hu ↦ hφ_mem u hu)
  have hγt_cd : ContDiffOn ℝ 2 γt U :=
    (hγ.comp hφ (fun u hu ↦ hφ_mem u hu)).add (hlam.smul hwt_cd)
  let u := q 0
  let t' := q 1
  let s := φ u
  let t := t' + lam u
  let p : Fin 2 → ℝ := ![s, t]
  let c := deriv φ u
  let c' := deriv (deriv φ) u
  let μ := deriv lam u
  let μ' := deriv (deriv lam) u
  have hs : s ∈ I := hφ_mem u hu
  have hγ_cd := hγ.contDiffAt (hI.mem_nhds hs)
  have hw_cd := hw.contDiffAt (hI.mem_nhds hs)
  have hφ_cd := hφ.contDiffAt (hU.mem_nhds hu)
  have hlam_cd := hlam.contDiffAt (hU.mem_nhds hu)
  have hγt_cd_at := hγt_cd.contDiffAt (hU.mem_nhds hu)
  have hwt_cd_at := hwt_cd.contDiffAt (hU.mem_nhds hu)
  have hγ_d := hγ_cd.differentiableAt (by norm_num)
  have hw_d := hw_cd.differentiableAt (by norm_num)
  have hφ_d := hφ_cd.differentiableAt (by norm_num)
  have hlam_d := hlam_cd.differentiableAt (by norm_num)
  have hγt_d := hγt_cd_at.differentiableAt (by norm_num)
  have hwt_d := hwt_cd_at.differentiableAt (by norm_num)
  have hdγ_d := differentiableAt_deriv_of_contDiffOn_two hI hγ hs
  have hdw_d := differentiableAt_deriv_of_contDiffOn_two hI hw hs
  have hdφ_d := differentiableAt_deriv_of_contDiffOn_two hU hφ hu
  have hdlam_d := differentiableAt_deriv_of_contDiffOn_two hU hlam hu
  have hφ_ev : ∀ᶠ r in 𝓝 u, r ∈ U ∧ φ r ∈ I :=
    Filter.Eventually.and (hU.mem_nhds hu)
      (hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs))
  have hdwt_ev : (fun r ↦ deriv wt r) =ᶠ[𝓝 u] fun r ↦ deriv φ r • deriv w (φ r) := by
    filter_upwards [hφ_ev] with r ⟨hrU, hrI⟩
    have hwr := (hw.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by norm_num)
    have hφr := (hφ.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by norm_num)
    exact (hwr.hasDerivAt.scomp r hφr.hasDerivAt).deriv
  have hdwt_u : deriv wt u = c • deriv w s :=
    hdwt_ev.self_of_nhds
  have hdwt2_u : deriv (deriv wt) u = c' • deriv w s + c ^ 2 • deriv (deriv w) s := by
    have hd := hdφ_d.hasDerivAt.smul (hdw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
    have hd' := (hd.congr_of_eventuallyEq hdwt_ev).deriv
    rw [hd']
    ext k; simp [c, c', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdγt_ev : (fun r ↦ deriv γt r) =ᶠ[𝓝 u]
      fun r ↦ deriv φ r • deriv γ (φ r) + deriv lam r • w (φ r) +
        (lam r * deriv φ r) • deriv w (φ r) := by
    filter_upwards [hφ_ev] with r ⟨hrU, hrI⟩
    have hγr := (hγ.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by norm_num)
    have hwr := (hw.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by norm_num)
    have hφr := (hφ.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by norm_num)
    have hlamr := (hlam.contDiffAt (hU.mem_nhds hrU)).differentiableAt (by norm_num)
    have hd := (hγr.hasDerivAt.scomp r hφr.hasDerivAt).add
      (hlamr.hasDerivAt.smul (hwr.hasDerivAt.scomp r hφr.hasDerivAt))
    rw [show γt = (γ ∘ φ) + lam • (w ∘ φ) from rfl, hd.deriv]
    ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdγt_u : deriv γt u = c • deriv γ s + μ • w s + (lam u * c) • deriv w s :=
    hdγt_ev.self_of_nhds
  have hdγt2_u : deriv (deriv γt) u =
      c' • deriv γ s + c ^ 2 • deriv (deriv γ) s + μ' • w s +
        (2 * μ * c + lam u * c') • deriv w s + (lam u * c ^ 2) • deriv (deriv w) s := by
    have hd1 := hdφ_d.hasDerivAt.smul (hdγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
    have hd2 := hdlam_d.hasDerivAt.smul (hw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
    have hd3 := (hlam_d.hasDerivAt.mul hdφ_d.hasDerivAt).smul
      (hdw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
    have hd := ((hd1.add hd2).add hd3).congr_of_eventuallyEq hdγt_ev
    rw [hd.deriv]
    ext k; simp [c, c', μ, μ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hX_eq : Xt q = X p := by
    rw [fin2_eq_cons q]
    simp only [Xt, X, lorentzRuledSurface_apply, γt, wt, Function.comp_apply, p, s, t]
    ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hp0 : p 0 = s := rfl
  have hp1 : p 1 = t := rfl
  have hXs : PseudoEuclidean.coordPartial 0 X p = deriv γ s + t • deriv w s := by
    rw [coordPartial_lorentzRuledSurface (hp0 ▸ hγ_d) (hp0 ▸ hw_d) 0]; rfl
  have hXt0 : PseudoEuclidean.coordPartial 1 X p = w s := by
    rw [coordPartial_lorentzRuledSurface (hp0 ▸ hγ_d) (hp0 ▸ hw_d) 1]; rfl
  have hXss : PseudoEuclidean.secondPartial 0 0 X p =
      deriv (deriv γ) s + t • deriv (deriv w) s := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ_cd) (hp0 ▸ hw_cd) 0 0]; rfl
  have hXst : PseudoEuclidean.secondPartial 0 1 X p = deriv w s := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ_cd) (hp0 ▸ hw_cd) 0 1]; rfl
  have hXtt : PseudoEuclidean.secondPartial 1 1 X p = 0 := by
    rw [secondPartial_lorentzRuledSurface (hp0 ▸ hγ_cd) (hp0 ▸ hw_cd) 1 1]
  have hXtu : PseudoEuclidean.coordPartial 0 Xt q =
      c • PseudoEuclidean.coordPartial 0 X p + μ • PseudoEuclidean.coordPartial 1 X p := by
    rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 0]
    change deriv γt u + q 1 • deriv wt u = _
    simp only [hdγt_u, hdwt_u, hXs, hXt0]
    ext k; simp [t, t', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hXtt' : PseudoEuclidean.coordPartial 1 Xt q = PseudoEuclidean.coordPartial 1 X p := by
    rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 1]
    simp only [Fin.reduceEq, ↓reduceIte, wt, Function.comp_apply, hXt0, s, u]
  have hXtuu : PseudoEuclidean.secondPartial 0 0 Xt q =
      c ^ 2 • PseudoEuclidean.secondPartial 0 0 X p +
        (2 * μ * c) • PseudoEuclidean.secondPartial 0 1 X p +
        c' • PseudoEuclidean.coordPartial 0 X p + μ' • PseudoEuclidean.coordPartial 1 X p := by
    rw [secondPartial_lorentzRuledSurface hγt_cd_at hwt_cd_at 0 0]
    change deriv (deriv γt) u + q 1 • deriv (deriv wt) u = _
    simp only [hdγt2_u, hdwt2_u, hXss, hXst, hXs, hXt0]
    ext k; simp [t, t', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hXtut : PseudoEuclidean.secondPartial 0 1 Xt q =
      c • PseudoEuclidean.secondPartial 0 1 X p := by
    rw [secondPartial_lorentzRuledSurface hγt_cd_at hwt_cd_at 0 1]
    change deriv wt u = _
    simp only [hdwt_u, hXst]
  have hXttt : PseudoEuclidean.secondPartial 1 1 Xt q = 0 := by
    rw [secondPartial_lorentzRuledSurface hγt_cd_at hwt_cd_at 1 1]
  have hG_eq : lorentzG Xt q = lorentzG X p := by
    rw [lorentzG_def, lorentzG_def, hXtt']
  have hF_eq : lorentzF Xt q = c * lorentzF X p + μ * lorentzG X p := by
    rw [lorentzF_def, lorentzF_def, lorentzG_def, hXtu, hXtt', lorentzInner_add_left,
      lorentzInner_smul_left, lorentzInner_smul_left]
  have hE_eq : lorentzE Xt q = c ^ 2 * lorentzE X p + 2 * c * μ * lorentzF X p +
      μ ^ 2 * lorentzG X p := by
    rw [lorentzE_def, lorentzE_def, lorentzF_def, lorentzG_def, hXtu]
    simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right]
    rw [lorentzInner_comm (PseudoEuclidean.coordPartial 1 X p)
      (PseudoEuclidean.coordPartial 0 X p)]
    ring
  have hdisc_eq : lorentzMetricDisc Xt q = c ^ 2 * lorentzMetricDisc X p := by
    rw [lorentzMetricDisc_def, lorentzMetricDisc_def, hE_eq, hF_eq, hG_eq]
    ring
  have hdet_gen : ∀ Z : 𝕃³,
      det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q) Z =
        c * det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) Z :=
    fun Z ↦ by
      rw [hXtu, hXtt', det3_add_left, det3_smul_left, det3_smul_left, det3_self_left, mul_zero,
        add_zero]
  have hdet_uu :
      det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q)
        (PseudoEuclidean.secondPartial 0 0 Xt q) =
        c ^ 3 * det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 0 X p) +
        2 * c ^ 2 * μ * det3 (PseudoEuclidean.coordPartial 0 X p)
          (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) := by
    rw [hdet_gen, hXtuu, det3_add_right, det3_add_right, det3_add_right, det3_smul_right,
      det3_smul_right, det3_smul_right, det3_smul_right, det3_self_outer, det3_self_right,
      mul_zero, mul_zero, add_zero, add_zero]
    ring
  have hdet_ut :
      det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q)
        (PseudoEuclidean.secondPartial 0 1 Xt q) =
        c ^ 2 * det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 1 X p) := by
    rw [hdet_gen, hXtut, det3_smul_right]
    ring
  have hlhs :
      lorentzG Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 0 Xt q) -
        2 * lorentzF Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 1 Xt q) +
        lorentzE Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 1 1 Xt q) =
        c ^ 3 * (lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
          2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
          lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
            (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p)) := by
    rw [hG_eq, hF_eq, hdet_uu, hdet_ut, hXttt, hXtt, det3_zero_right, det3_zero_right]
    ring
  exact ⟨hX_eq, hG_eq, hF_eq, hdisc_eq, hlhs, hdet_gen v⟩

/-- **Reparametrization and striction-shift invariance** of Eq. (3) and spacelikeness: under
$(u, t') \mapsto (\varphi(u), t' + \lambda(u))$, setting
$\widetilde{\gamma}(u) = \gamma(\varphi(u)) + \lambda(u) w(\varphi(u))$ and
$\widetilde{w}(u) = w(\varphi(u))$, the metric satisfies $\widetilde{G} = G$,
$\widetilde{E}\widetilde{G} - \widetilde{F}^2 = \varphi'(u)^2 (EG - F^2)$, spacelikeness is
preserved whenever $\varphi'(u) \neq 0$, and Eq. (3) holds on $U \times J_1$. -/
theorem satisfiesLorentzAuxEqOn_ruled_reparam_shift
    {γ w : ℝ → 𝕃³} {φ lam : ℝ → ℝ} {I J U J₁ : Set ℝ} {α₃ : ℝ} {v : 𝕃³}
    (hI : IsOpen I) (hU : IsOpen U)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hφ : ContDiffOn ℝ 2 φ U) (hlam : ContDiffOn ℝ 2 lam U)
    (hφ_mem : ∀ u ∈ U, φ u ∈ I) (hφ' : ∀ u ∈ U, deriv φ u ≠ 0)
    (hshift_mem : ∀ u ∈ U, ∀ t' ∈ J₁, t' + lam u ∈ J)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
    let wt : ℝ → 𝕃³ := w ∘ φ
    let X := lorentzRuledSurface γ w
    let Xt := lorentzRuledSurface γt wt
    SatisfiesLorentzAuxEqOn (-1) α₃ v Xt {q | q 0 ∈ U ∧ q 1 ∈ J₁} ∧
      (∀ q : Fin 2 → ℝ, q 0 ∈ U → q 1 ∈ J₁ →
        lorentzG Xt q = lorentzG X ![φ (q 0), q 1 + lam (q 0)] ∧
        lorentzMetricDisc Xt q =
          deriv φ (q 0) ^ 2 * lorentzMetricDisc X ![φ (q 0), q 1 + lam (q 0)] ∧
        (IsSpacelikeSurfaceAt X ![φ (q 0), q 1 + lam (q 0)] → IsSpacelikeSurfaceAt Xt q)) := by
  dsimp only
  let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  let wt : ℝ → 𝕃³ := w ∘ φ
  let X := lorentzRuledSurface γ w
  let Xt := lorentzRuledSurface γt wt
  refine ⟨fun q hq ↦ ?_, fun q hq0 hq1 ↦ ?_⟩
  · obtain ⟨hX_eq, _, _, hdisc_eq, hlhs, hdet_v⟩ :=
      reparam_shift_pointwise hI hU hγ hw hφ hlam hφ_mem (v := v) q hq.1
    have hp_mem : ![φ (q 0), q 1 + lam (q 0)] ∈ {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} :=
      ⟨hφ_mem (q 0) hq.1, hshift_mem (q 0) hq.1 (q 1) hq.2⟩
    have haux_p :
        lorentzG X ![φ (q 0), q 1 + lam (q 0)] *
            det3 (PseudoEuclidean.coordPartial 0 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.coordPartial 1 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.secondPartial 0 0 X ![φ (q 0), q 1 + lam (q 0)]) -
          2 * lorentzF X ![φ (q 0), q 1 + lam (q 0)] *
            det3 (PseudoEuclidean.coordPartial 0 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.coordPartial 1 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.secondPartial 0 1 X ![φ (q 0), q 1 + lam (q 0)]) +
          lorentzE X ![φ (q 0), q 1 + lam (q 0)] *
            det3 (PseudoEuclidean.coordPartial 0 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.coordPartial 1 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.secondPartial 1 1 X ![φ (q 0), q 1 + lam (q 0)]) =
          -1 * α₃ *
              (lorentzMetricDisc X ![φ (q 0), q 1 + lam (q 0)] /
                lorentzInner (X ![φ (q 0), q 1 + lam (q 0)]) v) *
            det3 (PseudoEuclidean.coordPartial 0 X ![φ (q 0), q 1 + lam (q 0)])
              (PseudoEuclidean.coordPartial 1 X ![φ (q 0), q 1 + lam (q 0)]) v :=
      haux ![φ (q 0), q 1 + lam (q 0)] hp_mem
    change
      lorentzG Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 0 Xt q) -
        2 * lorentzF Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 0 1 Xt q) +
        lorentzE Xt q * det3 (PseudoEuclidean.coordPartial 0 Xt q)
          (PseudoEuclidean.coordPartial 1 Xt q) (PseudoEuclidean.secondPartial 1 1 Xt q) =
        -1 * α₃ * (lorentzMetricDisc Xt q / lorentzInner (Xt q) v) *
          det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q) v
    change Xt q = X ![φ (q 0), q 1 + lam (q 0)] at hX_eq
    change lorentzMetricDisc Xt q =
      deriv φ (q 0) ^ 2 * lorentzMetricDisc X ![φ (q 0), q 1 + lam (q 0)] at hdisc_eq
    change det3 (PseudoEuclidean.coordPartial 0 Xt q) (PseudoEuclidean.coordPartial 1 Xt q) v =
      deriv φ (q 0) * det3 (PseudoEuclidean.coordPartial 0 X ![φ (q 0), q 1 + lam (q 0)])
        (PseudoEuclidean.coordPartial 1 X ![φ (q 0), q 1 + lam (q 0)]) v at hdet_v
    rw [hlhs, haux_p, hX_eq, hdisc_eq, hdet_v]
    ring
  · obtain ⟨_, hG_eq, _, hdisc_eq, _, _⟩ :=
      reparam_shift_pointwise hI hU hγ hw hφ hlam hφ_mem (v := v) q hq0
    refine ⟨hG_eq, hdisc_eq, fun hsp ↦ ?_⟩
    have hdisc_pos : 0 < lorentzMetricDisc Xt q := by
      rw [hdisc_eq]
      exact mul_pos (sq_pos_of_ne_zero (hφ' (q 0) hq0)) hsp.1
    have hG_pos : 0 < lorentzG Xt q := by
      rw [hG_eq]
      have hEG : lorentzE X ![φ (q 0), q 1 + lam (q 0)] *
          lorentzG X ![φ (q 0), q 1 + lam (q 0)] =
          lorentzMetricDisc X ![φ (q 0), q 1 + lam (q 0)] +
            lorentzF X ![φ (q 0), q 1 + lam (q 0)] ^ 2 := by
        rw [lorentzMetricDisc_def]; ring
      have hEG_pos : 0 < lorentzE X ![φ (q 0), q 1 + lam (q 0)] *
          lorentzG X ![φ (q 0), q 1 + lam (q 0)] := by
        rw [hEG]; nlinarith [hsp.1, sq_nonneg (lorentzF X ![φ (q 0), q 1 + lam (q 0)])]
      exact pos_of_mul_pos_right hEG_pos hsp.2.le
    have hE_pos : 0 < lorentzE Xt q := by
      have hEG : lorentzE Xt q * lorentzG Xt q = lorentzMetricDisc Xt q + lorentzF Xt q ^ 2 := by
        rw [lorentzMetricDisc_def]; ring
      have hEG_pos : 0 < lorentzE Xt q * lorentzG Xt q := by
        rw [hEG]; nlinarith [hdisc_pos, sq_nonneg (lorentzF Xt q)]
      exact pos_of_mul_pos_left hEG_pos hG_pos.le
    exact ⟨hdisc_pos, hE_pos⟩

end ReparamShift

/-! ### 4. Repaired Theorem `\label{L-1}` -/

section TheoremL1

private lemma nonNull_local_ball {γ w : ℝ → 𝕃³} {I : Set ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hs₀ : s₀ ∈ I) (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hdw_nn : ∀ s ∈ I, deriv w s ≠ 0 → lorentzInner (deriv w s) (deriv w s) ≠ 0)
    (hPs₀ : lorentzP γ w s₀ ≠ 0) :
    ∃ (δ : ℝ) (I₀ : Set ℝ), (δ = 1 ∨ δ = -1) ∧ IsOpen I₀ ∧ s₀ ∈ I₀ ∧ I₀ ⊆ I ∧
      (∀ r ∈ I₀, 0 < δ * lorentzInner (deriv w r) (deriv w r)) ∧
      (∀ r ∈ I₀, lorentzP γ w r ≠ 0) := by
  have hdw₀_ne : deriv w s₀ ≠ 0 := fun h0 ↦ hPs₀ (by rw [lorentzP_def, h0, det3_zero_right])
  have hdw₀_sq_ne : lorentzInner (deriv w s₀) (deriv w s₀) ≠ 0 := hdw_nn s₀ hs₀ hdw₀_ne
  let δ : ℝ := if 0 < lorentzInner (deriv w s₀) (deriv w s₀) then 1 else -1
  have hδ : δ = 1 ∨ δ = -1 := by dsimp [δ]; split_ifs <;> simp
  have hpos₀ : 0 < δ * lorentzInner (deriv w s₀) (deriv w s₀) := by
    dsimp [δ]
    split_ifs with hlt
    · simpa using hlt
    · have hlt' : lorentzInner (deriv w s₀) (deriv w s₀) < 0 :=
        lt_of_le_of_ne (not_lt.mp hlt) hdw₀_sq_ne
      linarith only [hlt']
  have hdγ_cd : ContDiffOn ℝ 2 (deriv γ) I := hγ.deriv_of_isOpen hI (by norm_num)
  have hdw_cd : ContDiffOn ℝ 2 (deriv w) I := hw.deriv_of_isOpen hI (by norm_num)
  have hsq_cd : ContDiffOn ℝ 2 (fun r ↦ δ * lorentzInner (deriv w r) (deriv w r)) I :=
    contDiffOn_const.mul (contDiffOn_lorentzInner hdw_cd hdw_cd)
  have hP_cd : ContDiffOn ℝ 2 (lorentzP γ w) I :=
    contDiffOn_lorentzP_of_deriv (hw.of_le (by norm_num)) hdw_cd hdγ_cd
  have hsq_cont : ContinuousAt (fun r ↦ δ * lorentzInner (deriv w r) (deriv w r)) s₀ :=
    hsq_cd.continuousOn.continuousAt (hI.mem_nhds hs₀)
  have hP_cont : ContinuousAt (lorentzP γ w) s₀ :=
    hP_cd.continuousOn.continuousAt (hI.mem_nhds hs₀)
  have hsq_ev : ∀ᶠ r in 𝓝 s₀, 0 < δ * lorentzInner (deriv w r) (deriv w r) :=
    hsq_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos₀)
  have hP_ev : ∀ᶠ r in 𝓝 s₀, lorentzP γ w r ≠ 0 := hP_cont.eventually_ne hPs₀
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and (hI.mem_nhds hs₀) (hsq_ev.and hP_ev))
  exact ⟨δ, Metric.ball s₀ r₀, hδ, Metric.isOpen_ball, Metric.mem_ball_self hr₀,
    fun r hr ↦ (hr₀_sub hr).1, fun r hr ↦ (hr₀_sub hr).2.1, fun r hr ↦ (hr₀_sub hr).2.2⟩

private lemma arcLength_reparam_exists {w : ℝ → 𝕃³} {I I₀ : Set ℝ} {δ s₀ : ℝ}
    (hI : IsOpen I) (hI₀ : IsOpen I₀) (hs₀ : s₀ ∈ I₀) (hI₀_I : I₀ ⊆ I)
    (hw : ContDiffOn ℝ 3 w I)
    (hI₀_pos : ∀ r ∈ I₀, 0 < δ * lorentzInner (deriv w r) (deriv w r)) :
    ∃ (U : Set ℝ) (φ : ℝ → ℝ), IsOpen U ∧ (0 : ℝ) ∈ U ∧ ContDiffOn ℝ 3 φ U ∧
      (∀ u ∈ U, φ u ∈ I₀) ∧ (∀ u ∈ U, deriv φ u ≠ 0) ∧
      (∀ u ∈ U, deriv φ u ^ 2 * (δ * lorentzInner (deriv w (φ u)) (deriv w (φ u))) = 1) := by
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hI₀ s₀ hs₀
  let B : Set ℝ := Metric.ball s₀ r₁
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hs₀_B : s₀ ∈ B := Metric.mem_ball_self hr₁
  have hB_I : B ⊆ I := fun r hr ↦ hI₀_I (hr₁_sub hr)
  have hB_pos : ∀ r ∈ B, 0 < δ * lorentzInner (deriv w r) (deriv w r) :=
    fun r hr ↦ hI₀_pos r (hr₁_sub hr)
  have hdw_cd : ContDiffOn ℝ 2 (deriv w) I := hw.deriv_of_isOpen hI (by norm_num)
  have hsq_cd : ContDiffOn ℝ 2 (fun r ↦ δ * lorentzInner (deriv w r) (deriv w r)) I :=
    contDiffOn_const.mul (contDiffOn_lorentzInner hdw_cd hdw_cd)
  let g : ℝ → ℝ := fun r ↦ √(δ * lorentzInner (deriv w r) (deriv w r))
  let σ : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, g r
  have hg_cd : ContDiffOn ℝ 2 g B :=
    (hsq_cd.mono hB_I).sqrt fun r hr ↦ (hB_pos r hr).ne'
  have hg_pos : ∀ r ∈ B, 0 < g r := fun r hr ↦ Real.sqrt_pos.mpr (hB_pos r hr)
  have hσ_sd : ∀ s ∈ B, HasStrictDerivAt σ (g s) s := fun s hs ↦ by
    have hsub : uIcc s₀ s ⊆ B := fun x hx ↦ by
      have hs_lt : |s - s₀| < r₁ := by
        simpa only [B, Metric.mem_ball, Real.dist_eq] using hs
      rcases abs_sub_lt_iff.mp hs_lt with ⟨hs1, hs2⟩
      rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simpa only [B, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] using
          ⟨by linarith only [h1, h2, hs1, hs2], by linarith only [h1, h2, hs1, hs2]⟩
    have hii : IntervalIntegrable g volume s₀ s := (hg_cd.continuousOn.mono hsub).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter g (𝓝 s) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hB_open
        (fun x hx ↦ hg_cd.continuousOn.continuousAt (hB_open.mem_nhds hx)) s hs
    have hca : ContinuousAt g s := hg_cd.continuousOn.continuousAt (hB_open.mem_nhds hs)
    exact intervalIntegral.integral_hasStrictDerivAt_right hii hsm hca
  have hσ_cd : ContDiffOn ℝ 3 σ B := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hB_open (n := 2)).mpr
      ⟨fun s hs ↦ (hσ_sd s hs).hasDerivAt.differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
    exact hg_cd.congr fun s hs ↦ (hσ_sd s hs).hasDerivAt.deriv
  have hσ₀ : σ s₀ = 0 := intervalIntegral.integral_same
  have hg₀_ne : g s₀ ≠ 0 := (hg_pos s₀ hs₀_B).ne'
  have hσ_cd_at : ContDiffAt ℝ 3 σ s₀ := hσ_cd.contDiffAt (hB_open.mem_nhds hs₀_B)
  have hσ_fd : HasFDerivAt σ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (g s₀) hg₀_ne) : ℝ →L[ℝ] ℝ) s₀ :=
    (hσ_sd s₀ hs₀_B).hasDerivAt.hasFDerivAt_equiv hg₀_ne
  let φ : ℝ → ℝ := hσ_cd_at.localInverse hσ_fd (by norm_num)
  have hφ_at0 : φ 0 = s₀ := by
    simpa only [hσ₀] using hσ_cd_at.localInverse_apply_image hσ_fd (by norm_num)
  have hφ_cd_at : ContDiffAt ℝ 3 φ 0 := by
    simpa only [hσ₀] using hσ_cd_at.to_localInverse hσ_fd (by norm_num)
  have hσ_sfd := hσ_cd_at.hasStrictFDerivAt hσ_fd (by norm_num)
  have hφ_rinv : ∀ᶠ u in 𝓝 0, σ (φ u) = u := by
    change ∀ᶠ u in 𝓝 0, σ (hσ_sfd.localInverse σ _ s₀ u) = u
    simpa only [hσ₀] using hσ_sfd.eventually_right_inverse
  have hφ_mem_ev : ∀ᶠ u in 𝓝 0, φ u ∈ B :=
    hφ_cd_at.continuousAt.preimage_mem_nhds
      (by simpa only [hφ_at0] using hB_open.mem_nhds hs₀_B)
  have hφ_cd_ev : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ 3 φ u := hφ_cd_at.eventually (by simp)
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.Eventually.and hφ_cd_ev (hφ_mem_ev.and hφ_rinv))
  let U : Set ℝ := Metric.ball 0 rU
  have hU_open : IsOpen U := Metric.isOpen_ball
  have h0_U : (0 : ℝ) ∈ U := Metric.mem_ball_self hrU
  have hφ_cd_U : ContDiffOn ℝ 3 φ U := fun u hu ↦ (hrU_sub hu).1.contDiffWithinAt
  have hφ_B : ∀ u ∈ U, φ u ∈ B := fun u hu ↦ (hrU_sub hu).2.1
  have hφ_inv : ∀ u ∈ U, σ (φ u) = u := fun u hu ↦ (hrU_sub hu).2.2
  have hφ_deriv_mul : ∀ u ∈ U, g (φ u) * deriv φ u = 1 := fun u hu ↦ by
    have hφ_d : DifferentiableAt ℝ φ u := (hrU_sub hu).1.differentiableAt (by norm_num)
    have hcomp := (hσ_sd (φ u) (hφ_B u hu)).hasDerivAt.comp u hφ_d.hasDerivAt
    have hev_id : (σ ∘ φ) =ᶠ[𝓝 u] id := Filter.eventuallyEq_of_mem (hU_open.mem_nhds hu) hφ_inv
    exact (hcomp.congr_of_eventuallyEq hev_id.symm).unique (hasDerivAt_id u)
  have hφ'_ne : ∀ u ∈ U, deriv φ u ≠ 0 := fun u hu h0 ↦ by
    have h := hφ_deriv_mul u hu
    rw [h0, mul_zero] at h
    norm_num at h
  refine ⟨U, φ, hU_open, h0_U, hφ_cd_U, fun u hu ↦ hr₁_sub (hφ_B u hu), hφ'_ne, fun u hu ↦ ?_⟩
  have hmul := hφ_deriv_mul u hu
  have hsq : g (φ u) ^ 2 = δ * lorentzInner (deriv w (φ u)) (deriv w (φ u)) :=
    Real.sq_sqrt (hB_pos (φ u) (hφ_B u hu)).le
  rw [← hsq]
  linear_combination (g (φ u) * deriv φ u + 1) * hmul

private lemma striction_shift_ball {U J : Set ℝ} {lam : ℝ → ℝ}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) (hJo : IsOpen J) (hJne : J.Nonempty)
    (hlam : ContDiffOn ℝ 2 lam U) :
    ∃ (U₁ J₁ : Set ℝ), IsOpen U₁ ∧ U₁.Nonempty ∧ U₁ ⊆ U ∧ IsOpen J₁ ∧ J₁.Nonempty ∧
      ∀ u ∈ U₁, ∀ t' ∈ J₁, t' + lam u ∈ J := by
  obtain ⟨t₀, ht₀⟩ := hJne
  obtain ⟨rJ, hrJ, hrJ_sub⟩ := Metric.mem_nhds_iff.mp (hJo.mem_nhds ht₀)
  let J₁ : Set ℝ := Metric.ball (t₀ - lam 0) (rJ / 2)
  have hlam_cont0 : ContinuousAt lam 0 := hlam.continuousOn.continuousAt (hU.mem_nhds h0)
  have hlam_ev : ∀ᶠ u in 𝓝 0, u ∈ U ∧ dist (lam u) (lam 0) < rJ / 2 :=
    Filter.Eventually.and (hU.mem_nhds h0)
      (Metric.tendsto_nhds.mp hlam_cont0.tendsto (rJ / 2) (by linarith only [hrJ]))
  obtain ⟨rU1, hrU1, hrU1_sub⟩ := Metric.mem_nhds_iff.mp hlam_ev
  refine ⟨Metric.ball 0 rU1, J₁, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self hrU1⟩,
    fun u hu ↦ (hrU1_sub hu).1, Metric.isOpen_ball,
    ⟨t₀ - lam 0, Metric.mem_ball_self (by linarith only [hrJ])⟩, fun u hu t' ht' ↦ ?_⟩
  have h1 : |t' - (t₀ - lam 0)| < rJ / 2 := by
    simpa only [J₁, Metric.mem_ball, Real.dist_eq] using ht'
  have h2 : |lam u - lam 0| < rJ / 2 := by
    simpa only [Real.dist_eq] using (hrU1_sub hu).2
  have h3 : |(t' + lam u) - t₀| < rJ := by
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  exact hrJ_sub (by simpa only [Metric.mem_ball, Real.dist_eq] using h3)

private lemma unitSpeed_comp_deriv_sq {w : ℝ → 𝕃³} {I I₀ U : Set ℝ} {φ : ℝ → ℝ} {δ : ℝ}
    (hI : IsOpen I) (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w I) (hφ : ContDiffOn ℝ 3 φ U)
    (hφ_I₀ : ∀ u ∈ U, φ u ∈ I₀) (hI₀_I : I₀ ⊆ I)
    (hφ_unit : ∀ u ∈ U, deriv φ u ^ 2 * (δ * lorentzInner (deriv w (φ u)) (deriv w (φ u))) = 1)
    (hδ_sq : δ ^ 2 = 1) {u : ℝ} (hu : u ∈ U) :
    lorentzInner (deriv (w ∘ φ) u) (deriv (w ∘ φ) u) = δ := by
  have hwr := (hw.contDiffAt (hI.mem_nhds (hI₀_I (hφ_I₀ u hu)))).differentiableAt (by norm_num)
  have hφr := (hφ.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  have hdwt_u : deriv (w ∘ φ) u = deriv φ u • deriv w (φ u) :=
    (hwr.hasDerivAt.scomp u hφr.hasDerivAt).deriv
  rw [hdwt_u, lorentzInner_smul_left, lorentzInner_smul_right]
  linear_combination δ * hφ_unit u hu -
    (deriv φ u ^ 2 * lorentzInner (deriv w (φ u)) (deriv w (φ u))) * hδ_sq

private lemma striction_shift_deriv {γ₀ w₀ : ℝ → 𝕃³} {lam : ℝ → ℝ} {U : Set ℝ} {u : ℝ}
    (hU : IsOpen U) (hu : u ∈ U)
    (hγ₀ : ContDiffOn ℝ 2 γ₀ U) (hw₀ : ContDiffOn ℝ 2 w₀ U) (hlam : ContDiffOn ℝ 2 lam U) :
    deriv (fun r ↦ γ₀ r + lam r • w₀ r) u =
      deriv γ₀ u + deriv lam u • w₀ u + lam u • deriv w₀ u := by
  have hγ₀_d := (hγ₀.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  have hw₀_d := (hw₀.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  have hlam_d := (hlam.contDiffAt (hU.mem_nhds hu)).differentiableAt (by norm_num)
  have hd : HasDerivAt (γ₀ + lam • w₀)
      (deriv γ₀ u + (lam u • deriv w₀ u + deriv lam u • w₀ u)) u :=
    hγ₀_d.hasDerivAt.add (hlam_d.hasDerivAt.smul hw₀_d.hasDerivAt)
  rw [show (fun r ↦ γ₀ r + lam r • w₀ r) = γ₀ + lam • w₀ from rfl, hd.deriv]
  ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma striction_shift_orth {γ₀ w₀ : ℝ → 𝕃³} {U₁ : Set ℝ} {δ : ℝ}
    (hU₁ : IsOpen U₁) (hγ₀ : ContDiffOn ℝ 2 γ₀ U₁) (hw₀ : ContDiffOn ℝ 2 w₀ U₁)
    (hlam : ContDiffOn ℝ 2 (fun u ↦ -δ * lorentzInner (deriv γ₀ u) (deriv w₀ u)) U₁)
    (hw₀_ww : ∀ u ∈ U₁, lorentzInner (w₀ u) (w₀ u) = 1)
    (hdw₀_sq : ∀ u ∈ U₁, lorentzInner (deriv w₀ u) (deriv w₀ u) = δ)
    (hδ_sq : δ ^ 2 = 1) {u : ℝ} (hu : u ∈ U₁) :
    let lam : ℝ → ℝ := fun r ↦ -δ * lorentzInner (deriv γ₀ r) (deriv w₀ r)
    lorentzInner (deriv (fun r ↦ γ₀ r + lam r • w₀ r) u) (deriv w₀ u) = 0 := by
  dsimp only
  have hw₀_d := (hw₀.contDiffAt (hU₁.mem_nhds hu)).differentiableAt (by norm_num)
  have h01_t : lorentzInner (w₀ u) (deriv w₀ u) = 0 :=
    lorentzInner_w_deriv_eq_zero hU₁ hw₀_d hw₀_ww hu
  rw [striction_shift_deriv hU₁ hu hγ₀ hw₀ hlam, lorentzInner_add_left, lorentzInner_add_left,
    lorentzInner_smul_left, lorentzInner_smul_left, h01_t, hdw₀_sq u hu]
  linear_combination -lorentzInner (deriv γ₀ u) (deriv w₀ u) * hδ_sq

private lemma striction_shift_lorentzP_ne_zero {γ w : ℝ → 𝕃³} {φ lam : ℝ → ℝ}
    {I I₀ U₁ : Set ℝ}
    (hI : IsOpen I) (hU₁ : IsOpen U₁)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hφ : ContDiffOn ℝ 2 φ U₁) (hlam : ContDiffOn ℝ 2 lam U₁)
    (hφ_I₀ : ∀ u ∈ U₁, φ u ∈ I₀) (hI₀_I : I₀ ⊆ I)
    (hφ'_ne : ∀ u ∈ U₁, deriv φ u ≠ 0) (hP_I₀ : ∀ r ∈ I₀, lorentzP γ w r ≠ 0)
    {u : ℝ} (hu : u ∈ U₁) :
    lorentzP (fun r ↦ γ (φ r) + lam r • w (φ r)) (w ∘ φ) u ≠ 0 := by
  have hs := hφ_I₀ u hu
  have hγr := (hγ.contDiffAt (hI.mem_nhds (hI₀_I hs))).differentiableAt (by norm_num)
  have hwr := (hw.contDiffAt (hI.mem_nhds (hI₀_I hs))).differentiableAt (by norm_num)
  have hφr := (hφ.contDiffAt (hU₁.mem_nhds hu)).differentiableAt (by norm_num)
  have hγ0_cd : ContDiffOn ℝ 2 (γ ∘ φ) U₁ := hγ.comp hφ (fun r hr ↦ hI₀_I (hφ_I₀ r hr))
  have hwt_cd : ContDiffOn ℝ 2 (w ∘ φ) U₁ := hw.comp hφ (fun r hr ↦ hI₀_I (hφ_I₀ r hr))
  have hdγ0_u : deriv (γ ∘ φ) u = deriv φ u • deriv γ (φ u) :=
    (hγr.hasDerivAt.scomp u hφr.hasDerivAt).deriv
  have hdwt_u : deriv (w ∘ φ) u = deriv φ u • deriv w (φ u) :=
    (hwr.hasDerivAt.scomp u hφr.hasDerivAt).deriv
  have hdγt_u : deriv (fun r ↦ γ (φ r) + lam r • w (φ r)) u =
      deriv (γ ∘ φ) u + deriv lam u • (w ∘ φ) u + lam u • deriv (w ∘ φ) u :=
    striction_shift_deriv hU₁ hu hγ0_cd hwt_cd hlam
  have hP_eq : lorentzP (fun r ↦ γ (φ r) + lam r • w (φ r)) (w ∘ φ) u =
      deriv φ u ^ 2 * lorentzP γ w (φ u) := by
    rw [lorentzP_def, lorentzP_def, hdγt_u, det3_add_left, det3_add_left, det3_smul_left,
      det3_smul_left, det3_self_left, det3_self_outer, mul_zero, mul_zero, add_zero, add_zero,
      hdγ0_u, hdwt_u, det3_smul_left, det3_smul_right]
    change deriv φ u * (deriv φ u * det3 (deriv γ (φ u)) (w (φ u)) (deriv w (φ u))) = _
    ring
  rw [hP_eq]
  exact mul_ne_zero (pow_ne_zero 2 (hφ'_ne u hu)) (hP_I₀ (φ u) hs)

private lemma arcLength_striction_contradiction {γ w : ℝ → 𝕃³} {I I₀ J U : Set ℝ}
    {φ : ℝ → ℝ} {δ α₃ : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJo : IsOpen J) (hJne : J.Nonempty)
    (hU : IsOpen U) (h0_U : (0 : ℝ) ∈ U) (hδ : δ = 1 ∨ δ = -1) (hα : α₃ ≠ 0) (hα' : 2 * α₃ + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I) (hφ : ContDiffOn ℝ 3 φ U)
    (hφ_I₀ : ∀ u ∈ U, φ u ∈ I₀) (hI₀_I : I₀ ⊆ I)
    (hφ'_ne : ∀ u ∈ U, deriv φ u ≠ 0)
    (hφ_unit : ∀ u ∈ U, deriv φ u ^ 2 * (δ * lorentzInner (deriv w (φ u)) (deriv w (φ u))) = 1)
    (hP_I₀ : ∀ r ∈ I₀, lorentzP γ w r ≠ 0)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) : False := by
  have hδ_sq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  let wt : ℝ → 𝕃³ := w ∘ φ
  let γ0 : ℝ → 𝕃³ := γ ∘ φ
  have hwt_cd : ContDiffOn ℝ 3 wt U := hw.comp hφ (fun u hu ↦ hI₀_I (hφ_I₀ u hu))
  have hγ0_cd : ContDiffOn ℝ 3 γ0 U := hγ.comp hφ (fun u hu ↦ hI₀_I (hφ_I₀ u hu))
  let lam : ℝ → ℝ := fun u ↦ -δ * lorentzInner (deriv γ0 u) (deriv wt u)
  have hlam_cd : ContDiffOn ℝ 2 lam U :=
    contDiffOn_const.mul (contDiffOn_lorentzInner (hγ0_cd.deriv_of_isOpen hU (by norm_num))
      (hwt_cd.deriv_of_isOpen hU (by norm_num)))
  let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  have hγt_cd : ContDiffOn ℝ 2 γt U :=
    (hγ0_cd.of_le (by norm_num)).add (hlam_cd.smul (hwt_cd.of_le (by norm_num)))
  obtain ⟨U₁, J₁, hU₁_open, hU₁_ne, hU₁_U, hJ₁_open, hJ₁_ne, hshift_mem⟩ :=
    striction_shift_ball hU h0_U hJo hJne hlam_cd
  have hwt_ww : ∀ u ∈ U₁, lorentzInner (wt u) (wt u) = 1 := fun u hu ↦
    hww (φ u) (hI₀_I (hφ_I₀ u (hU₁_U hu)))
  have hdwt_sq : ∀ u ∈ U₁, lorentzInner (deriv wt u) (deriv wt u) = δ := fun u hu ↦
    unitSpeed_comp_deriv_sq hI hU hw hφ hφ_I₀ hI₀_I hφ_unit hδ_sq (hU₁_U hu)
  have hstr_t : ∀ u ∈ U₁, lorentzInner (deriv γt u) (deriv wt u) = 0 := fun u hu ↦
    striction_shift_orth hU₁_open ((hγ0_cd.mono hU₁_U).of_le (by norm_num))
      ((hwt_cd.mono hU₁_U).of_le (by norm_num)) (hlam_cd.mono hU₁_U) hwt_ww hdwt_sq hδ_sq hu
  have hP_t : ∀ u ∈ U₁, lorentzP γt wt u ≠ 0 := fun u hu ↦
    striction_shift_lorentzP_ne_zero hI hU₁_open (hγ.of_le (by norm_num)) (hw.of_le (by norm_num))
      ((hφ.mono hU₁_U).of_le (by norm_num)) (hlam_cd.mono hU₁_U)
      (fun r hr ↦ hφ_I₀ r (hU₁_U hr)) hI₀_I (fun r hr ↦ hφ'_ne r (hU₁_U hr)) hP_I₀ hu
  have hhalf_t : ∀ q : Fin 2 → ℝ, q 0 ∈ U₁ → q 1 ∈ J₁ →
      lorentzRuledSurface γt wt q ∈ lorentzHalfSpace v := fun q hq0 hq1 ↦ by
    have hX_eq : lorentzRuledSurface γt wt q =
        lorentzRuledSurface γ w ![φ (q 0), q 1 + lam (q 0)] := by
      rw [fin2_eq_cons q]
      simp only [lorentzRuledSurface_apply, γt, wt, Function.comp_apply]
      ext k; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hX_eq]
    exact hhalf ![φ (q 0), q 1 + lam (q 0)] (hI₀_I (hφ_I₀ (q 0) (hU₁_U hq0)))
      (hshift_mem (q 0) hq0 (q 1) hq1)
  have haux_t := (satisfiesLorentzAuxEqOn_ruled_reparam_shift hI hU₁_open
    (hγ.of_le (by norm_num)) (hw.of_le (by norm_num))
    ((hφ.mono hU₁_U).of_le (by norm_num)) (hlam_cd.mono hU₁_U)
    (fun u hu ↦ hI₀_I (hφ_I₀ u (hU₁_U hu))) (fun u hu ↦ hφ'_ne u (hU₁_U hu))
    hshift_mem haux).1
  exact lorentz_L1_noncylindrical_impossible hv hU₁_open hU₁_ne hJ₁_open hJ₁_ne hδ hα hα'
    (hγt_cd.mono hU₁_U) (hwt_cd.mono hU₁_U) hwt_ww hdwt_sq hstr_t hP_t hhalf_t haux_t

/-- **Non-conical contradiction for `\label{L-1}`**: for any $C^3$ ruled surface
$X(s, t) = \gamma(s) + t w(s)$ on open $I \times J$ ($J$ nonempty) with $\langle w, w \rangle_L = 1$
and $w'$ non-null wherever nonzero, if $X$ lies in $\mathbb{L}^3_+(\vec{v})$ for timelike
$\vec{v}$ and satisfies Eq. (3) with $\alpha_3 \neq 0$ and $2\alpha_3 + 1 \neq 0$, then
$P(s_0) \neq 0$ at some $s_0 \in I$ is impossible. -/
theorem lorentz_L1_impossible_of_lorentzP_ne_zero {γ w : ℝ → 𝕃³} {I J : Set ℝ} {α₃ : ℝ}
    {v : 𝕃³} (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJo : IsOpen J) (hJne : J.Nonempty)
    (hα : α₃ ≠ 0) (hα' : 2 * α₃ + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_nn : ∀ s ∈ I, deriv w s ≠ 0 → lorentzInner (deriv w s) (deriv w s) ≠ 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hP_ex : ∃ s₀ ∈ I, lorentzP γ w s₀ ≠ 0) : False := by
  obtain ⟨s₀, hs₀, hPs₀⟩ := hP_ex
  obtain ⟨δ, I₀, hδ, hI₀_open, hs₀_I₀, hI₀_I, hI₀_pos, hI₀_P⟩ :=
    nonNull_local_ball hI hs₀ hγ hw hdw_nn hPs₀
  obtain ⟨U, φ, hU_open, h0_U, hφ_cd_U, hφ_I₀, hφ'_ne, hφ_unit⟩ :=
    arcLength_reparam_exists hI hI₀_open hs₀_I₀ hI₀_I hw hI₀_pos
  exact arcLength_striction_contradiction hv hI hJo hJne hU_open h0_U hδ hα hα' hγ hw hφ_cd_U
    hφ_I₀ hI₀_I hφ'_ne hφ_unit hI₀_P hww hhalf haux

/-- **Repaired Theorem `\label{L-1}` (auxiliary Eq. (3) form)**: for any $C^3$ ruled surface
$X(s, t) = \gamma(s) + t w(s)$ on open $I \times J$ ($J$ nonempty) with $\langle w, w \rangle_L = 1$
and $w'$ non-null wherever nonzero, if $X$ lies in $\mathbb{L}^3_+(\vec{v})$ for timelike
$\vec{v}$ and satisfies Eq. (3) with $\alpha_3 \neq 0$ and $2\alpha_3 + 1 \neq 0$, then either
$w$ is cylindrical on $I$ or $P(s) = (\gamma'(s), w(s), w'(s)) = 0$ identically on $I$. -/
theorem lorentz_L1_repaired {γ w : ℝ → 𝕃³} {I J : Set ℝ} {α₃ : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJo : IsOpen J) (hJne : J.Nonempty)
    (hα : α₃ ≠ 0) (hα' : 2 * α₃ + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_nn : ∀ s ∈ I, deriv w s ≠ 0 → lorentzInner (deriv w s) (deriv w s) ≠ 0)
    (hhalf : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsLorentzCylindricalOn w I ∨ ∀ s ∈ I, lorentzP γ w s = 0 := by
  by_cases hcyl : IsLorentzCylindricalOn w I
  · exact Or.inl hcyl
  · right
    intro s hs
    by_contra hPs
    exact lorentz_L1_impossible_of_lorentzP_ne_zero hv hI hJo hJne hα hα' hγ hw hww hdw_nn
      hhalf haux ⟨s, hs, hPs⟩

/-- **Non-conical contradiction for `IsAlphaSingularMaximalOn α`**: under
`IsAlphaSingularMaximalOn α` with $\alpha \neq 0$ and $4\alpha + 1 \neq 0$ (corresponding to
$\alpha_3 = 2\alpha$ in Eq. (3)), $P(s_0) \neq 0$ at any $s_0 \in I$ is impossible. -/
theorem lorentz_L1_isAlphaSingularMaximal_of_lorentzP_ne_zero {γ w : ℝ → 𝕃³} {I J : Set ℝ}
    {α : ℝ} {v : 𝕃³} (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJo : IsOpen J)
    (hJne : J.Nonempty) (hα : α ≠ 0) (hα' : 4 * α + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_nn : ∀ s ∈ I, deriv w s ≠ 0 → lorentzInner (deriv w s) (deriv w s) ≠ 0)
    (hmax : IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J})
    (hP_ex : ∃ s₀ ∈ I, lorentzP γ w s₀ ≠ 0) : False := by
  have hbr := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v
    (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  exact lorentz_L1_impossible_of_lorentzP_ne_zero hv hI hJo hJne (mul_ne_zero two_ne_zero hα)
    (fun h ↦ hα' (by linear_combination h)) hγ hw hww hdw_nn
    (fun p hp0 hp1 ↦ (hbr.1 p ⟨hp0, hp1⟩).2) hbr.2 hP_ex

/-- **Repaired Theorem `\label{L-1}` (`IsAlphaSingularMaximalOn α` form)**: for any $C^3$ ruled
surface $X(s, t) = \gamma(s) + t w(s)$ on open $I \times J$ ($J$ nonempty) with
$\langle w, w \rangle_L = 1$ and $w'$ non-null wherever nonzero, if $X$ is $\alpha$-singular
maximal with respect to timelike $\vec{v}$ for $\alpha \neq 0$ and $4\alpha + 1 \neq 0$, then
either $w$ is cylindrical on $I$ or $P(s) = (\gamma'(s), w(s), w'(s)) = 0$ identically on $I$. -/
theorem lorentz_L1_isAlphaSingularMaximal {γ w : ℝ → 𝕃³} {I J : Set ℝ} {α : ℝ} {v : 𝕃³}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJo : IsOpen J) (hJne : J.Nonempty)
    (hα : α ≠ 0) (hα' : 4 * α + 1 ≠ 0)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hdw_nn : ∀ s ∈ I, deriv w s ≠ 0 → lorentzInner (deriv w s) (deriv w s) ≠ 0)
    (hmax : IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ w)
      {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsLorentzCylindricalOn w I ∨ ∀ s ∈ I, lorentzP γ w s = 0 := by
  have hbr := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v
    (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  exact lorentz_L1_repaired hv hI hJo hJne (mul_ne_zero two_ne_zero hα)
    (fun h ↦ hα' (by linear_combination h)) hγ hw hww hdw_nn
    (fun p hp0 hp1 ↦ (hbr.1 p ⟨hp0, hp1⟩).2) hbr.2

end TheoremL1

end Papers.arxiv_2308_05499

end
