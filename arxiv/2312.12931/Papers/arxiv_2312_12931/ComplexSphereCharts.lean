module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.ComplexTwoSphere
public import Papers.arxiv_2312_12931.OmegaLaplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex Radial Charts and Euclidean Laplacian $\Delta_{\mathbb{C}^3}$

Chart-level differential calculus for $\Delta_{\mathbb{C}^3}$ and the radial projection
$(\zeta(\mathbf{z}), \omega(\mathbf{z})) = S^{-1}(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$
supporting Section 5.3 (`l.1090–1108`) of Annika Moucha, *Spectral synthesis of the invariant
Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2312_12931.complexSecondPartial`, `complexLaplacian3`,
  `complexSecondPartial_mul`, `complexSecondPartial_comp_linear`, `complexLaplacian3_comp_neg`.
* `Papers.arxiv_2312_12931.hasFDerivAt_complexLength`,
  `Papers.arxiv_2312_12931.complexLaplacian3_complexLength_pow`.
* `Papers.arxiv_2312_12931.radialZeta`, `radialOmega`, `radialChart00Domain`,
  `complexSphereToOmega_div_complexLength_of_mem`, `complexLaplacian3_radialZeta`,
  `complexLaplacian3_radialOmega`, `complexSecondPartial_comp_pair`.

## Source correspondence

* Section 5.3 (`l.1090–1108`) coordinate and radial chart calculus.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-- Second complex coordinate derivative $\frac{\partial^2 f}{\partial z_k^2}(\mathbf{z})$ on
`Fin d → ℂ`. -/
def complexSecondPartial {d : ℕ} (k : Fin d) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  fderiv ℂ (fun w : Fin d → ℂ ↦ fderiv ℂ f w (Pi.single k 1)) z (Pi.single k 1)

theorem complexSecondPartial_def {d : ℕ} (k : Fin d) (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    complexSecondPartial k f z =
      fderiv ℂ (fun w : Fin d → ℂ ↦ fderiv ℂ f w (Pi.single k 1)) z (Pi.single k 1) := by
  rw [complexSecondPartial]

/-- Complex Euclidean Laplacian $\Delta_{\mathbb{C}^3} f(\mathbf{z}) = \sum_{k=1}^3
\frac{\partial^2 f}{\partial z_k^2}(\mathbf{z})$ (`l.1102`). -/
def complexLaplacian3 (f : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  ∑ k : Fin 3, complexSecondPartial k f z

theorem complexLaplacian3_def (f : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) :
    complexLaplacian3 f z = ∑ k : Fin 3, complexSecondPartial k f z := by rw [complexLaplacian3]

private lemma hasFDerivAt_div_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {f' g' : E →L[ℂ] ℂ} {z : E}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hg0 : g z ≠ 0) :
    HasFDerivAt (fun w ↦ f w / g w)
      ((g z)⁻¹ • f' + (-(f z * (g z ^ 2)⁻¹)) • g') z := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) ((-(g z ^ 2)⁻¹) • g') z := by
    have hc := (hasFDerivAt_inv hg0).comp z hg
    refine hc.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have heq : (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ := funext fun w ↦ div_eq_mul_inv _ _
  rw [heq]
  refine (hf.mul hinv).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_complexLength {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    HasFDerivAt complexLength
      (∑ k : Fin 3, (z k / complexLength z) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) z := by
  have h0 : HasFDerivAt (fun w : Fin 3 → ℂ ↦ w 0 ^ 2)
      ((2 * z 0) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0) z := by
    simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ)
      0).hasFDerivAt.pow 2).congr_fderiv (by simp [pow_one])
  have h1 : HasFDerivAt (fun w : Fin 3 → ℂ ↦ w 1 ^ 2)
      ((2 * z 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1) z := by
    simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ)
      1).hasFDerivAt.pow 2).congr_fderiv (by simp [pow_one])
  have h2 : HasFDerivAt (fun w : Fin 3 → ℂ ↦ w 2 ^ 2)
      ((2 * z 2) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2) z := by
    simpa using ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ)
      2).hasFDerivAt.pow 2).congr_fderiv (by simp [pow_one])
  have hsq : HasFDerivAt (fun w : Fin 3 → ℂ ↦ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
      (∑ k : Fin 3, (2 * z k) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) z := by
    refine ((h0.add h1).add h2).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_three]
  have hcp := hsq.cpow (hasFDerivAt_const ((2 : ℂ)⁻¹) z) (mem_complexNormSqDomain_iff.mp hz)
  have heq : (fun w : Fin 3 → ℂ ↦ (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ^ (2 : ℂ)⁻¹) =
      complexLength := by
    ext w; rw [complexLength_def]
  rw [heq] at hcp
  refine hcp.congr_fderiv ?_
  have hr0 : complexLength z ≠ 0 := complexLength_ne_zero hz
  have hhalf : ((2 : ℂ)⁻¹ - 1 : ℂ) = -((2 : ℂ)⁻¹) := by ring
  have hcpow : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ ((2 : ℂ)⁻¹ - 1) = (complexLength z)⁻¹ := by
    rw [hhalf, Complex.cpow_neg, complexLength_def]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply,
    smul_eq_mul, hcpow, mul_zero, add_zero, Fin.sum_univ_three]
  ring

theorem hasFDerivAt_complexLength_zpow (n : ℤ) {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    HasFDerivAt (fun w : Fin 3 → ℂ ↦ complexLength w ^ n)
      (∑ k : Fin 3, ((n : ℂ) * complexLength z ^ (n - 2) * z k) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) z := by
  have hr0 := complexLength_ne_zero hz
  have hd := ((hasDerivAt_zpow n (complexLength z) (Or.inl hr0)).hasFDerivAt).comp z
    (hasFDerivAt_complexLength hz)
  refine hd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - 1 = (n - 2) + 1 by omega, zpow_add_one₀ hr0]
  field_simp [hr0]

theorem complexSecondPartial_complexLength_pow (m : ℕ) (k : Fin 3) {z : Fin 3 → ℂ}
    (hz : z ∈ complexNormSqDomain) :
    complexSecondPartial k (fun w : Fin 3 → ℂ ↦ complexLength w ^ m) z =
      (m : ℂ) * ((m : ℂ) - 2) * complexLength z ^ ((m : ℤ) - 4) * z k ^ 2 +
        (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) := by
  have hev : (fun w : Fin 3 → ℂ ↦
      fderiv ℂ (fun u ↦ complexLength u ^ m) w (Pi.single k 1)) =ᶠ[𝓝 z]
      fun w ↦ (m : ℂ) * complexLength w ^ ((m : ℤ) - 2) * w k := by
    filter_upwards [isOpen_complexNormSqDomain.mem_nhds hz] with w hw
    have hd := hasFDerivAt_complexLength_zpow (m : ℤ) hw
    simp only [zpow_natCast] at hd
    rw [hd.fderiv]; simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [complexSecondPartial_def, hev.fderiv_eq]
  have hprod := ((hasFDerivAt_complexLength_zpow ((m : ℤ) - 2) hz).const_mul (m : ℂ)).mul
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k).hasFDerivAt
  have hfd : fderiv ℂ (fun w : Fin 3 → ℂ ↦
      (m : ℂ) * complexLength w ^ ((m : ℤ) - 2) * w k) z = _ := hprod.fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [show ((m : ℤ) - 2 - 2) = (m : ℤ) - 4 by omega]
  ring

theorem complexLaplacian3_complexLength_pow (m : ℕ) {z : Fin 3 → ℂ}
    (hz : z ∈ complexNormSqDomain) :
    complexLaplacian3 (fun w : Fin 3 → ℂ ↦ complexLength w ^ m) z =
      (m : ℂ) * ((m : ℂ) + 1) * complexLength z ^ ((m : ℤ) - 2) := by
  rw [complexLaplacian3_def]
  simp_rw [complexSecondPartial_complexLength_pow m _ hz, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : (∑ k : Fin 3, z k ^ 2) = complexLength z ^ 2 := by
    rw [Fin.sum_univ_three, complexLength_sq hz]
  have hr0 := complexLength_ne_zero hz
  rw [hsq, mul_assoc, ← zpow_natCast (complexLength z) 2, ← zpow_add₀ hr0,
    show (m : ℤ) - 4 + (2 : ℕ) = (m : ℤ) - 2 by omega]
  ring

theorem complexSecondPartial_mul {f g : (Fin 3 → ℂ) → ℂ} {U : Set (Fin 3 → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) (k : Fin 3)
    {z : Fin 3 → ℂ} (hz : z ∈ U) :
    complexSecondPartial k (fun w ↦ f w * g w) z =
      complexSecondPartial k f z * g z +
        2 * (fderiv ℂ f z (Pi.single k 1) * fderiv ℂ g z (Pi.single k 1)) +
        f z * complexSecondPartial k g z := by
  have hev : (fun w ↦ fderiv ℂ (fun u ↦ f u * g u) w (Pi.single k 1)) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℂ f w (Pi.single k 1) * g w + f w * fderiv ℂ g w (Pi.single k 1) := by
    filter_upwards [hU.mem_nhds hx_of_hz] with w hw
    have hfw := hf.differentiableAt (hU.mem_nhds hw)
    have hgw := hg.differentiableAt (hU.mem_nhds hw)
    have hfd : fderiv ℂ (fun u ↦ f u * g u) w = _ := (hfw.hasFDerivAt.mul hgw.hasFDerivAt).fderiv
    rw [hfd]; simp; ring
  have hfc := hf.contDiffOn_of_finiteDimensional (n := 2) hU
  have hgc := hg.contDiffOn_of_finiteDimensional (n := 2) hU
  have hf1 : DifferentiableAt ℂ (fun w ↦ fderiv ℂ f w (Pi.single k 1)) z :=
    (((hfc.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hz)).clm_apply (differentiableAt_const _)
  have hg1 : DifferentiableAt ℂ (fun w ↦ fderiv ℂ g w (Pi.single k 1)) z :=
    (((hgc.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hz)).clm_apply (differentiableAt_const _)
  have hfz := hf.differentiableAt (hU.mem_nhds hz)
  have hgz := hg.differentiableAt (hU.mem_nhds hz)
  have hfd : fderiv ℂ (fun w ↦ fderiv ℂ f w (Pi.single k 1) * g w +
      f w * fderiv ℂ g w (Pi.single k 1)) z = _ :=
    ((hf1.hasFDerivAt.mul hgz.hasFDerivAt).add (hfz.hasFDerivAt.mul hg1.hasFDerivAt)).fderiv
  rw [complexSecondPartial_def, hev.fderiv_eq, hfd]
  simp only [add_apply, smul_apply, smul_eq_mul, ← complexSecondPartial_def]
  ring
where
  hx_of_hz : z ∈ U := hz

theorem complexSecondPartial_comp_linear {f : (Fin 3 → ℂ) → ℂ} (L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ))
    {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : Fin 3 → ℂ}
    (hz : L z ∈ U) (k : Fin 3) (c : ℂ) (hLk : L (Pi.single k 1) = c • Pi.single k 1) :
    complexSecondPartial k (fun w ↦ f (L w)) z = c ^ 2 * complexSecondPartial k f (L z) := by
  have hev : (fun w ↦ fderiv ℂ (fun u ↦ f (L u)) w (Pi.single k 1)) =ᶠ[𝓝 z]
      fun w ↦ c * fderiv ℂ f (L w) (Pi.single k 1) := by
    filter_upwards [(hU.preimage L.continuous).mem_nhds hz] with w hw
    have hfw := (hf.differentiableAt (hU.mem_nhds hw)).hasFDerivAt
    have hfd : fderiv ℂ (fun u ↦ f (L u)) w = _ := (hfw.comp w L.hasFDerivAt).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, hLk, _root_.map_smul, smul_eq_mul]
  have hfc := hf.contDiffOn_of_finiteDimensional (n := 2) hU
  have hf1 : DifferentiableAt ℂ (fun u ↦ fderiv ℂ f u (Pi.single k 1)) (L z) :=
    (((hfc.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hz)).clm_apply (differentiableAt_const _)
  have hfd : fderiv ℂ (fun w ↦ c * fderiv ℂ f (L w) (Pi.single k 1)) z = _ :=
    ((hf1.hasFDerivAt.comp z L.hasFDerivAt).const_mul c).fderiv
  rw [complexSecondPartial_def, hev.fderiv_eq, hfd]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hLk, _root_.map_smul,
    complexSecondPartial_def]
  ring

theorem complexLaplacian3_comp_neg {f : (Fin 3 → ℂ) → ℂ} {U : Set (Fin 3 → ℂ)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : Fin 3 → ℂ} (hz : -z ∈ U) :
    complexLaplacian3 (fun w ↦ f (-w)) z = complexLaplacian3 f (-z) := by
  let L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) := -ContinuousLinearMap.id ℂ (Fin 3 → ℂ)
  have hLk : ∀ k : Fin 3, L (Pi.single k 1) = (-1 : ℂ) • Pi.single k 1 := fun k ↦ by
    simp [L]
  rw [complexLaplacian3_def, complexLaplacian3_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := complexSecondPartial_comp_linear L hU hf hz k (-1) (hLk k)
  simpa [L, neg_sq] using h

/-- First coordinate $\zeta(\mathbf{z}) = (z_1 + i z_2)/(|\mathbf{z}|_{\mathbb{C}} - z_3)$ of
the radial chart $S^{-1}(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$. -/
def radialZeta (z : Fin 3 → ℂ) : ℂ :=
  (z 0 + Complex.I * z 1) / (complexLength z - z 2)

theorem radialZeta_def (z : Fin 3 → ℂ) :
    radialZeta z = (z 0 + Complex.I * z 1) / (complexLength z - z 2) := by rw [radialZeta]

/-- Second coordinate $\omega(\mathbf{z}) = -(z_1 - i z_2)/(|\mathbf{z}|_{\mathbb{C}} - z_3)$ of
the radial chart $S^{-1}(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$. -/
def radialOmega (z : Fin 3 → ℂ) : ℂ :=
  -(z 0 - Complex.I * z 1) / (complexLength z - z 2)

theorem radialOmega_def (z : Fin 3 → ℂ) :
    radialOmega z = -(z 0 - Complex.I * z 1) / (complexLength z - z 2) := by rw [radialOmega]

/-- Open dense chart domain $\{\mathbf{z} \in \mathrm{complexNormSqDomain} \mid
z_3 \ne |\mathbf{z}|_{\mathbb{C}}\}$ on which $S^{-1}(\mathbf{z}/|\mathbf{z}|_{\mathbb{C}})$
lands in the affine $(0, 0)$ chart of $\Omega$. -/
def radialChart00Domain : Set (Fin 3 → ℂ) :=
  complexNormSqDomain ∩ {z : Fin 3 → ℂ | z 2 ≠ complexLength z}

theorem radialChart00Domain_def :
    radialChart00Domain = complexNormSqDomain ∩ {z : Fin 3 → ℂ | z 2 ≠ complexLength z} := by
  rw [radialChart00Domain]

theorem mem_radialChart00Domain_iff {z : Fin 3 → ℂ} :
    z ∈ radialChart00Domain ↔ z ∈ complexNormSqDomain ∧ z 2 ≠ complexLength z := by
  rw [radialChart00Domain_def]; rfl

theorem isOpen_radialChart00Domain : IsOpen radialChart00Domain := by
  have hc : ContinuousOn (fun z : Fin 3 → ℂ ↦ z 2 - complexLength z) complexNormSqDomain :=
    (continuous_apply 2).continuousOn.sub differentiableOn_complexLength.continuousOn
  have ho : IsOpen (complexNormSqDomain ∩ (fun z : Fin 3 → ℂ ↦ z 2 - complexLength z) ⁻¹'
      {w : ℂ | w ≠ 0}) :=
    hc.isOpen_inter_preimage isOpen_complexNormSqDomain (isOpen_ne (x := (0 : ℂ)))
  simpa only [radialChart00Domain_def, Set.preimage_ofPred_eq, sub_ne_zero] using ho

theorem radial_sub_ne_zero {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    complexLength z - z 2 ≠ 0 :=
  sub_ne_zero.mpr (mem_radialChart00Domain_iff.mp hz).2.symm

theorem radialZeta_mul_radialOmega {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    radialZeta z * radialOmega z = -(complexLength z + z 2) / (complexLength z - z 2) := by
  have hden := radial_sub_ne_zero hz
  have hnum : (z 0 + Complex.I * z 1) * -(z 0 - Complex.I * z 1) = -(z 0 ^ 2 + z 1 ^ 2) := by
    calc _ = -(z 0 ^ 2 - Complex.I ^ 2 * z 1 ^ 2) := by ring
      _ = -(z 0 ^ 2 + z 1 ^ 2) := by rw [Complex.I_sq]; ring
  have hsq : -(z 0 ^ 2 + z 1 ^ 2) = -((complexLength z - z 2) * (complexLength z + z 2)) := by
    linear_combination complexLength_sq (mem_radialChart00Domain_iff.mp hz).1
  rw [radialZeta_def, radialOmega_def, div_mul_div_comm, hnum, hsq]
  field_simp [hden]

theorem one_sub_radialZeta_mul_radialOmega {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    1 - radialZeta z * radialOmega z = 2 * complexLength z / (complexLength z - z 2) := by
  have hden := radial_sub_ne_zero hz
  rw [radialZeta_mul_radialOmega hz]
  field_simp [hden]; ring

theorem radialZeta_mul_radialOmega_mem_affineOmegaSet {z : Fin 3 → ℂ}
    (hz : z ∈ radialChart00Domain) : (radialZeta z, radialOmega z) ∈ affineOmegaSet := by
  rw [mem_affineOmegaSet_iff]
  intro h1
  have h0 : 1 - radialZeta z * radialOmega z = 0 := by rw [h1, sub_self]
  rw [one_sub_radialZeta_mul_radialOmega hz, div_eq_zero_iff] at h0
  rcases h0 with hnum | hden
  · rcases mul_eq_zero.mp hnum with h2 | hlen
    · exact two_ne_zero h2
    · exact complexLength_ne_zero (mem_radialChart00Domain_iff.mp hz).1 hlen
  · exact radial_sub_ne_zero hz hden

theorem complexSphereToOmega_div_complexLength_of_mem {z : Fin 3 → ℂ}
    (hz : z ∈ radialChart00Domain) :
    complexSphereToOmega
        (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
          (div_complexLength_mem_complexTwoSphereSet (mem_radialChart00Domain_iff.mp hz).1)) =
      chart00Fun (radialZeta z, radialOmega z) := by
  have hz' := mem_radialChart00Domain_iff.mp hz
  have hr := complexLength_ne_zero hz'.1
  have hden := radial_sub_ne_zero hz
  have hne1 : ((ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
      (div_complexLength_mem_complexTwoSphereSet hz'.1) : ComplexTwoSphere) : Fin 3 → ℂ) 2 ≠
      1 := by
    simp only [ComplexTwoSphere.val_mk]
    intro h1
    exact hz'.2 ((div_eq_one_iff_eq hr).mp h1)
  rw [complexSphereToOmega_of_ne_one hne1,
    chart00Fun_apply (radialZeta_mul_radialOmega_mem_affineOmegaSet hz)]
  refine OmegaDomain.ext ?_
  rw [val_coeProdOmega, val_coeProdOmega]
  simp only [ComplexTwoSphere.val_mk]
  congr 1 <;> congr 1
  · rw [radialZeta_def]; field_simp [hr, hden]
  · rw [radialOmega_def]; field_simp [hr, hden]

private def radialZetaPartial (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(1 - radialZeta z ^ 2) / (2 * complexLength z),
    Complex.I * (1 + radialZeta z ^ 2) / (2 * complexLength z),
    radialZeta z / complexLength z]

private def radialOmegaPartial (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(radialOmega z ^ 2 - 1) / (2 * complexLength z),
    Complex.I * (1 + radialOmega z ^ 2) / (2 * complexLength z),
    radialOmega z / complexLength z]

private lemma hasFDerivAt_radialZeta {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    HasFDerivAt radialZeta
      (∑ k : Fin 3, (radialZetaPartial z k) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) z := by
  have hz' := mem_radialChart00Domain_iff.mp hz
  have hr := complexLength_ne_zero hz'.1
  have hden := radial_sub_ne_zero hz
  have hnum : HasFDerivAt (fun w : Fin 3 → ℂ ↦ w 0 + Complex.I * w 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0 +
        Complex.I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0).hasFDerivAt.add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt.const_mul
        Complex.I)
  have hdenF : HasFDerivAt (fun w : Fin 3 → ℂ ↦ complexLength w - w 2)
      ((∑ k : Fin 3, (z k / complexLength z) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2) z :=
    (hasFDerivAt_complexLength hz'.1).sub
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).hasFDerivAt
  have heq : radialZeta = fun w : Fin 3 → ℂ ↦ (w 0 + Complex.I * w 1) / (complexLength w - w 2) :=
    funext radialZeta_def
  rw [heq]
  refine (hasFDerivAt_div_local hnum hdenF hden).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Fin.sum_univ_three, smul_eq_mul, radialZetaPartial, radialZeta_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsq : complexLength z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := complexLength_sq hz'.1
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hi2]; ring
  field_simp [hr, hden]
  ring_nf
  rw [hi3, hi2, hsq]
  ring

private def tauZeroCLM : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => -(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0)
    | 1 => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1
    | 2 => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2

private lemma tauZeroCLM_apply (z : Fin 3 → ℂ) :
    tauZeroCLM z = ![-z 0, z 1, z 2] := by
  ext i; fin_cases i <;> simp [tauZeroCLM]

private lemma complexLength_tauZeroCLM (z : Fin 3 → ℂ) :
    complexLength (tauZeroCLM z) = complexLength z := by
  rw [complexLength_def, complexLength_def, tauZeroCLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]

private lemma tauZeroCLM_mem {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    tauZeroCLM z ∈ radialChart00Domain := by
  refine ⟨?_, ?_⟩
  · rw [mem_complexNormSqDomain_iff, tauZeroCLM_apply]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq] using
      mem_complexNormSqDomain_iff.mp hz.1
  · change (tauZeroCLM z) 2 ≠ complexLength (tauZeroCLM z)
    rw [complexLength_tauZeroCLM, tauZeroCLM_apply]
    exact hz.2

private lemma radialZeta_tauZero (z : Fin 3 → ℂ) :
    radialZeta (tauZeroCLM z) = radialOmega z := by
  rw [radialZeta_def, radialOmega_def, complexLength_tauZeroCLM, tauZeroCLM_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma hasFDerivAt_radialOmega {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    HasFDerivAt radialOmega
      (∑ k : Fin 3, (radialOmegaPartial z k) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) k) z := by
  have hcomp := (hasFDerivAt_radialZeta (tauZeroCLM_mem hz)).comp z tauZeroCLM.hasFDerivAt
  have heq : radialZeta ∘ tauZeroCLM = radialOmega := funext radialZeta_tauZero
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  have hlen := complexLength_tauZeroCLM z
  ext v
  simp only [ContinuousLinearMap.comp_apply, tauZeroCLM_apply, radialZetaPartial,
    radialOmegaPartial, Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
  rw [show ![-z 0, z 1, z 2] = tauZeroCLM z from (tauZeroCLM_apply z).symm,
    hlen, radialZeta_tauZero]
  ring

private lemma fderiv_radialZeta_single {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain)
    (k : Fin 3) : fderiv ℂ radialZeta z (Pi.single k 1) = radialZetaPartial z k := by
  rw [(hasFDerivAt_radialZeta hz).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

private lemma fderiv_radialOmega_single {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain)
    (k : Fin 3) : fderiv ℂ radialOmega z (Pi.single k 1) = radialOmegaPartial z k := by
  rw [(hasFDerivAt_radialOmega hz).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

theorem differentiableOn_radialZeta : DifferentiableOn ℂ radialZeta radialChart00Domain :=
  fun _ hz ↦ (hasFDerivAt_radialZeta hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_radialOmega : DifferentiableOn ℂ radialOmega radialChart00Domain :=
  fun _ hz ↦ (hasFDerivAt_radialOmega hz).differentiableAt.differentiableWithinAt

private lemma sum_mul_radialZetaPartial {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    ∑ k : Fin 3, z k * radialZetaPartial z k = 0 := by
  have hr := complexLength_ne_zero hz.1
  have hden := radial_sub_ne_zero hz
  have hsq := complexLength_sq hz.1
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hi2]; ring
  rw [Fin.sum_univ_three]
  simp only [radialZetaPartial, radialZeta_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hr, hden]
  ring_nf
  rw [hi3, hi2, hsq]
  ring

private lemma sum_mul_radialOmegaPartial {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    ∑ k : Fin 3, z k * radialOmegaPartial z k = 0 := by
  have hz' := tauZeroCLM_mem hz
  have h := sum_mul_radialZetaPartial hz'
  have hlen := complexLength_tauZeroCLM z
  rw [Fin.sum_univ_three] at h ⊢
  simp only [tauZeroCLM_apply, radialZetaPartial, radialOmegaPartial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h ⊢
  rw [show ![-z 0, z 1, z 2] = tauZeroCLM z from (tauZeroCLM_apply z).symm,
    hlen, radialZeta_tauZero] at h
  linear_combination h

private lemma sum_sq_radialZetaPartial {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    ∑ k : Fin 3, radialZetaPartial z k ^ 2 = 0 := by
  have hr := complexLength_ne_zero hz.1
  rw [Fin.sum_univ_three]
  simp only [radialZetaPartial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hr]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 + radialZeta z ^ 2) ^ 2 * hi

private lemma sum_sq_radialOmegaPartial {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    ∑ k : Fin 3, radialOmegaPartial z k ^ 2 = 0 := by
  have hr := complexLength_ne_zero hz.1
  rw [Fin.sum_univ_three]
  simp only [radialOmegaPartial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hr]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 + radialOmega z ^ 2) ^ 2 * hi

private lemma sum_radialZetaPartial_mul_radialOmegaPartial {z : Fin 3 → ℂ}
    (hz : z ∈ radialChart00Domain) :
    ∑ k : Fin 3, radialZetaPartial z k * radialOmegaPartial z k =
      -(1 - radialZeta z * radialOmega z) ^ 2 / (2 * complexLength z ^ 2) := by
  have hr := complexLength_ne_zero hz.1
  rw [Fin.sum_univ_three]
  simp only [radialZetaPartial, radialOmegaPartial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hr]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((1 + radialZeta z ^ 2) * (1 + radialOmega z ^ 2)) * hi

theorem complexLaplacian3_radialZeta {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    complexLaplacian3 radialZeta z = 0 := by
  have hz' := mem_radialChart00Domain_iff.mp hz
  have hr := complexLength_ne_zero hz'.1
  have hsc := fun k : Fin 3 ↦ show (fun w : Fin 3 → ℂ ↦
      fderiv ℂ radialZeta w (Pi.single k 1)) =ᶠ[𝓝 z] fun w ↦ radialZetaPartial w k by
    filter_upwards [isOpen_radialChart00Domain.mem_nhds hz] with w hw
    exact fderiv_radialZeta_single hw k
  have hd0 := hasFDerivAt_div_local
    ((hasFDerivAt_const (1 : ℂ) z).sub ((hasFDerivAt_radialZeta hz).pow 2))
    ((hasFDerivAt_complexLength hz'.1).const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hr)
  have hd1 := hasFDerivAt_div_local
    (((hasFDerivAt_const (1 : ℂ) z).add ((hasFDerivAt_radialZeta hz).pow 2)).const_mul
      Complex.I)
    ((hasFDerivAt_complexLength hz'.1).const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hr)
  have hd2 := hasFDerivAt_div_local
    (hasFDerivAt_radialZeta hz) (hasFDerivAt_complexLength hz'.1) hr
  have heq0 : (fun w : Fin 3 → ℂ ↦ radialZetaPartial w 0) =
      fun w ↦ (1 - radialZeta w ^ 2) / (2 * complexLength w) := rfl
  have heq1 : (fun w : Fin 3 → ℂ ↦ radialZetaPartial w 1) =
      fun w ↦ Complex.I * (1 + radialZeta w ^ 2) / (2 * complexLength w) := rfl
  have heq2 : (fun w : Fin 3 → ℂ ↦ radialZetaPartial w 2) =
      fun w ↦ radialZeta w / complexLength w := rfl
  have h0 : complexSecondPartial 0 radialZeta z =
      -((radialZeta z * (1 - radialZeta z ^ 2) +
        (1 - radialZeta z ^ 2) * (z 0 / complexLength z)) / (2 * complexLength z ^ 2)) := by
    have hfd0 : fderiv ℂ (fun w : Fin 3 → ℂ ↦ (1 - radialZeta w ^ 2) / (2 * complexLength w)) z =
        _ := hd0.fderiv
    rw [complexSecondPartial_def, (hsc 0).fderiv_eq, heq0, hfd0]
    simp [Fin.sum_univ_three, radialZetaPartial]
    field_simp [hr]; ring
  have h1 : complexSecondPartial 1 radialZeta z =
      -((radialZeta z * (1 + radialZeta z ^ 2) +
        Complex.I * (1 + radialZeta z ^ 2) * (z 1 / complexLength z)) /
        (2 * complexLength z ^ 2)) := by
    have hfd1 : fderiv ℂ
        (fun w : Fin 3 → ℂ ↦ Complex.I * (1 + radialZeta w ^ 2) / (2 * complexLength w)) z =
        _ := hd1.fderiv
    rw [complexSecondPartial_def, (hsc 1).fderiv_eq, heq1, hfd1]
    simp [Fin.sum_univ_three, radialZetaPartial]
    field_simp [hr]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : complexSecondPartial 2 radialZeta z =
      (2 * radialZeta z - 2 * radialZeta z * (z 2 / complexLength z)) /
        (2 * complexLength z ^ 2) := by
    have hfd2 : fderiv ℂ (fun w : Fin 3 → ℂ ↦ radialZeta w / complexLength w) z = _ := hd2.fderiv
    rw [complexSecondPartial_def, (hsc 2).fderiv_eq, heq2, hfd2]
    simp [Fin.sum_univ_three, radialZetaPartial]
    field_simp [hr]; ring
  have hsum_euler : z 0 * (1 - radialZeta z ^ 2) +
      Complex.I * z 1 * (1 + radialZeta z ^ 2) + 2 * z 2 * radialZeta z = 0 := by
    have he := sum_mul_radialZetaPartial hz
    rw [Fin.sum_univ_three] at he
    simp only [radialZetaPartial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he
    have hmul := congrArg (· * (2 * complexLength z)) he
    field_simp [hr] at hmul
    linear_combination hmul
  rw [complexLaplacian3_def, Fin.sum_univ_three, h0, h1, h2]
  field_simp [hr]
  linear_combination -hsum_euler

theorem complexLaplacian3_radialOmega {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain) :
    complexLaplacian3 radialOmega z = 0 := by
  have heq : radialOmega = fun w ↦ radialZeta (tauZeroCLM w) :=
    (funext radialZeta_tauZero).symm
  have hL0 : tauZeroCLM (Pi.single 0 1) = (-1 : ℂ) • Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [tauZeroCLM]
  have hL1 : tauZeroCLM (Pi.single 1 1) = (1 : ℂ) • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [tauZeroCLM]
  have hL2 : tauZeroCLM (Pi.single 2 1) = (1 : ℂ) • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [tauZeroCLM]
  rw [heq, complexLaplacian3_def, Fin.sum_univ_three,
    complexSecondPartial_comp_linear tauZeroCLM isOpen_radialChart00Domain
      differentiableOn_radialZeta (tauZeroCLM_mem hz) 0 (-1) hL0,
    complexSecondPartial_comp_linear tauZeroCLM isOpen_radialChart00Domain
      differentiableOn_radialZeta (tauZeroCLM_mem hz) 1 1 hL1,
    complexSecondPartial_comp_linear tauZeroCLM isOpen_radialChart00Domain
      differentiableOn_radialZeta (tauZeroCLM_mem hz) 2 1 hL2]
  have hlap := complexLaplacian3_radialZeta (tauZeroCLM_mem hz)
  rw [complexLaplacian3_def, Fin.sum_univ_three] at hlap
  linear_combination hlap

theorem complexLaplacian3_comp_pair {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain)
    {g : ℂ × ℂ → ℂ} (hg : DifferentiableOn ℂ g affineOmegaSet) :
    complexLaplacian3 (fun w ↦ g (radialZeta w, radialOmega w)) z =
      -(1 - radialZeta z * radialOmega z) ^ 2 *
        mixedPartialZW g (radialZeta z, radialOmega z) / complexLength z ^ 2 := by
  have hsec : ∀ k : Fin 3,
      complexSecondPartial k (fun w ↦ g (radialZeta w, radialOmega w)) z =
        fderiv ℂ (partialZ g) (radialZeta z, radialOmega z) (1, 0) *
          radialZetaPartial z k ^ 2 +
          2 * mixedPartialZW g (radialZeta z, radialOmega z) *
            (radialZetaPartial z k * radialOmegaPartial z k) +
          fderiv ℂ (partialW g) (radialZeta z, radialOmega z) (0, 1) *
            radialOmegaPartial z k ^ 2 +
          partialZ g (radialZeta z, radialOmega z) * complexSecondPartial k radialZeta z +
          partialW g (radialZeta z, radialOmega z) * complexSecondPartial k radialOmega z := by
    intro k
    let uv : (Fin 3 → ℂ) → ℂ × ℂ := fun w ↦ (radialZeta w, radialOmega w)
    have huv_diff : DifferentiableOn ℂ uv radialChart00Domain :=
      differentiableOn_radialZeta.prodMk differentiableOn_radialOmega
    have huv : ∀ w ∈ radialChart00Domain, uv w ∈ affineOmegaSet :=
      fun _ hw ↦ radialZeta_mul_radialOmega_mem_affineOmegaSet hw
    have hev : (fun w ↦ fderiv ℂ (fun y ↦ g (uv y)) w (Pi.single k 1)) =ᶠ[𝓝 z]
        fun w ↦ partialZ g (uv w) * fderiv ℂ radialZeta w (Pi.single k 1) +
          partialW g (uv w) * fderiv ℂ radialOmega w (Pi.single k 1) := by
      filter_upwards [isOpen_radialChart00Domain.mem_nhds hz] with w hw
      have hgw := (hg.differentiableAt (isOpen_affineOmegaSet.mem_nhds (huv w hw))).hasFDerivAt
      have huw := (differentiableOn_radialZeta.differentiableAt
        (isOpen_radialChart00Domain.mem_nhds hw)).hasFDerivAt
      have hvw := (differentiableOn_radialOmega.differentiableAt
        (isOpen_radialChart00Domain.mem_nhds hw)).hasFDerivAt
      have hcomp := (hgw.comp w (huw.prodMk hvw)).fderiv
      change fderiv ℂ (g ∘ uv) w (Pi.single k 1) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      have hsplit : (fderiv ℂ radialZeta w (Pi.single k 1),
          fderiv ℂ radialOmega w (Pi.single k 1)) =
          fderiv ℂ radialZeta w (Pi.single k 1) • (1, 0) +
            fderiv ℂ radialOmega w (Pi.single k 1) • (0, 1) := by
        ext <;> simp
      rw [hsplit, _root_.map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul,
        partialZ_def, partialW_def]
      ring
    have huc := differentiableOn_radialZeta.contDiffOn_of_finiteDimensional (n := 2)
      isOpen_radialChart00Domain
    have hvc := differentiableOn_radialOmega.contDiffOn_of_finiteDimensional (n := 2)
      isOpen_radialChart00Domain
    have huk_diff : DifferentiableAt ℂ (fun w ↦ fderiv ℂ radialZeta w (Pi.single k 1)) z :=
      (((huc.fderiv_of_isOpen isOpen_radialChart00Domain (m := 1)
        (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_radialChart00Domain.mem_nhds hz)).clm_apply (differentiableAt_const _)
    have hvk_diff : DifferentiableAt ℂ (fun w ↦ fderiv ℂ radialOmega w (Pi.single k 1)) z :=
      (((hvc.fderiv_of_isOpen isOpen_radialChart00Domain (m := 1)
        (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_radialChart00Domain.mem_nhds hz)).clm_apply (differentiableAt_const _)
    have hpz_diff : DifferentiableAt ℂ (partialZ g) (uv z) :=
      (differentiableOn_partialZ isOpen_affineOmegaSet hg).differentiableAt
        (isOpen_affineOmegaSet.mem_nhds (huv z hz))
    have hpw_diff : DifferentiableAt ℂ (partialW g) (uv z) :=
      (differentiableOn_partialW isOpen_affineOmegaSet hg).differentiableAt
        (isOpen_affineOmegaSet.mem_nhds (huv z hz))
    have huv_at : DifferentiableAt ℂ uv z :=
      huv_diff.differentiableAt (isOpen_radialChart00Domain.mem_nhds hz)
    have ht1 := (hpz_diff.hasFDerivAt.comp z huv_at.hasFDerivAt).mul huk_diff.hasFDerivAt
    have ht2 := (hpw_diff.hasFDerivAt.comp z huv_at.hasFDerivAt).mul hvk_diff.hasFDerivAt
    have hfd : fderiv ℂ (fun w ↦ partialZ g (uv w) * fderiv ℂ radialZeta w (Pi.single k 1) +
        partialW g (uv w) * fderiv ℂ radialOmega w (Pi.single k 1)) z = _ := (ht1.add ht2).fderiv
    rw [complexSecondPartial_def, hev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      ← complexSecondPartial_def]
    have huveq : fderiv ℂ uv z (Pi.single k 1) =
        fderiv ℂ radialZeta z (Pi.single k 1) • (1, 0) +
          fderiv ℂ radialOmega z (Pi.single k 1) • (0, 1) := by
      have hd := ((differentiableOn_radialZeta.differentiableAt
        (isOpen_radialChart00Domain.mem_nhds hz)).hasFDerivAt.prodMk
        (differentiableOn_radialOmega.differentiableAt
          (isOpen_radialChart00Domain.mem_nhds hz)).hasFDerivAt).fderiv
      rw [hd, ContinuousLinearMap.prod_apply]; ext <;> simp
    rw [huveq, _root_.map_add, _root_.map_smul, _root_.map_smul, _root_.map_add, _root_.map_smul,
      _root_.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mixedPartialZW_eq_comm isOpen_affineOmegaSet hg (huv z hz), ← mixedPartialZW_def,
      fderiv_radialZeta_single hz, fderiv_radialOmega_single hz]
    dsimp only [Function.comp_apply, uv]
    ring
  rw [complexLaplacian3_def]
  simp_rw [hsec, Finset.sum_add_distrib, ← Finset.mul_sum, ← complexLaplacian3_def,
    sum_sq_radialZetaPartial hz, sum_sq_radialOmegaPartial hz,
    sum_radialZetaPartial_mul_radialOmegaPartial hz,
    complexLaplacian3_radialZeta hz, complexLaplacian3_radialOmega hz]
  ring

theorem radial_chain_cross_eq_zero {z : Fin 3 → ℂ} (hz : z ∈ radialChart00Domain)
    {g : ℂ × ℂ → ℂ} (hg : DifferentiableOn ℂ g affineOmegaSet) (m : ℕ) :
    ∑ k : Fin 3,
      fderiv ℂ (fun w : Fin 3 → ℂ ↦ complexLength w ^ m) z (Pi.single k 1) *
        fderiv ℂ (fun w ↦ g (radialZeta w, radialOmega w)) z (Pi.single k 1) = 0 := by
  have hfd_len : ∀ k : Fin 3,
      fderiv ℂ (fun w : Fin 3 → ℂ ↦ complexLength w ^ m) z (Pi.single k 1) =
        (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * z k := fun k ↦ by
    have hd := hasFDerivAt_complexLength_zpow (m : ℤ) hz.1
    simp only [zpow_natCast] at hd
    rw [hd.fderiv]; simp [Pi.single_apply, Finset.sum_ite_eq']
  have hfd_H : ∀ k : Fin 3,
      fderiv ℂ (fun w ↦ g (radialZeta w, radialOmega w)) z (Pi.single k 1) =
        partialZ g (radialZeta z, radialOmega z) * radialZetaPartial z k +
          partialW g (radialZeta z, radialOmega z) * radialOmegaPartial z k := fun k ↦ by
    have hgz := (hg.differentiableAt (isOpen_affineOmegaSet.mem_nhds
      (radialZeta_mul_radialOmega_mem_affineOmegaSet hz))).hasFDerivAt
    have huz := (hasFDerivAt_radialZeta hz).differentiableAt.hasFDerivAt
    have hvz := (hasFDerivAt_radialOmega hz).differentiableAt.hasFDerivAt
    change fderiv ℂ (g ∘ fun w ↦ (radialZeta w, radialOmega w)) z (Pi.single k 1) = _
    rw [(hgz.comp z (huz.prodMk hvz)).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply]
    have hsplit : (fderiv ℂ radialZeta z (Pi.single k 1),
        fderiv ℂ radialOmega z (Pi.single k 1)) =
        radialZetaPartial z k • (1, 0) + radialOmegaPartial z k • (0, 1) := by
      rw [fderiv_radialZeta_single hz, fderiv_radialOmega_single hz]; ext <;> simp
    rw [hsplit, _root_.map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul,
      partialZ_def, partialW_def]
    ring
  simp_rw [hfd_len, hfd_H, mul_add, Finset.sum_add_distrib]
  have hZ : ∑ k : Fin 3, (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * z k *
      (partialZ g (radialZeta z, radialOmega z) * radialZetaPartial z k) = 0 := by
    have ht : ∀ k : Fin 3, (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * z k *
        (partialZ g (radialZeta z, radialOmega z) * radialZetaPartial z k) =
        ((m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * partialZ g (radialZeta z, radialOmega z)) *
          (z k * radialZetaPartial z k) := fun _ ↦ by ring
    simp_rw [ht, ← Finset.mul_sum, sum_mul_radialZetaPartial hz, mul_zero]
  have hW : ∑ k : Fin 3, (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * z k *
      (partialW g (radialZeta z, radialOmega z) * radialOmegaPartial z k) = 0 := by
    have ht : ∀ k : Fin 3, (m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * z k *
        (partialW g (radialZeta z, radialOmega z) * radialOmegaPartial z k) =
        ((m : ℂ) * complexLength z ^ ((m : ℤ) - 2) * partialW g (radialZeta z, radialOmega z)) *
          (z k * radialOmegaPartial z k) := fun _ ↦ by ring
    simp_rw [ht, ← Finset.mul_sum, sum_mul_radialOmegaPartial hz, mul_zero]
  rw [hZ, hW, add_zero]

end

end Papers.arxiv_2312_12931

end
