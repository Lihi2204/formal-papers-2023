module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.CollectiveVlasovPoisson
public import Papers.arxiv_2308_02733.StabilityAndDataDriven
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Functional Derivatives of $\mathcal{H}_{0,1,2}$ and Weak Liouville Correspondence

Formalizes the integration-by-parts identification of the Scovel-Weinstein variational
derivatives (`swDerivPsi`, `swDerivN`, `momTaylorExtract ∘ swDerivS`) of
`vlasovPoissonSingleParticleHam` at smooth fields $(\psi, n, \bm{P}_0, \mathbb{S}_0)$ with
the explicit collective functional derivatives `functionalDeriv*` from Section 5 (lines 525, 544,
568) of J. W. Burby, *"Variable-moment fluid closures with Hamiltonian structure"*
(`arXiv:2308.02733v1`), together with the weak Liouville pairing correspondence for smooth
solutions of `HoldsCanonicalVlasovEq`. All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».swDeriv_vlasovPoisson_m0_eq_functionalDeriv`: recovers
  `(functionalDerivN0, functionalDerivPsi0)` at $m_0 = 0$ (line 525).
* `Papers.«arxiv-2308.02733».swDeriv_vlasovPoisson_m1_m2_eq_functionalDeriv`: recovers
  `(functionalDerivN1, functionalDerivPsi1, functionalDerivP01, functionalDerivS02)` at
  $m_0 \in \{1, 2\}$ (lines 544, 568).
* `Papers.«arxiv-2308.02733».canonicalVlasov_implies_weak_liouville`: shows that smooth decaying
  solutions of `HoldsCanonicalVlasovEq` satisfy
  $\int \partial_t f\,Q\,dz = \int f\,\{Q, h_{\mathrm{VP}}\}\,dz$.

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 524–569): functional derivatives of
  $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$ and weak Vlasov-Poisson correspondence.

## Formalization notes

None in Section 5, lines 524–569.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem configGrad_eq {N : ℕ} (ψ : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    configGrad ψ q i = spatialPartial i ψ q := rfl

private theorem spatialDiv_eq {N : ℕ} (u : VecField N) (q : ConfigSpace N) :
    spatialDiv u q = ∑ i : Fin N, spatialPartial i (u i) q := rfl

private theorem functionalDerivPsi0_eq {N : ℕ} (m : ℝ) (ψ n : ScalarField N) (q : ConfigSpace N) :
    functionalDerivPsi0 m ψ n q = -m⁻¹ * spatialDiv (fun i x ↦ n x * spatialPartial i ψ x) q :=
  rfl

private theorem functionalDerivN0_eq {N : ℕ} (m e : ℝ) (Vhat : ScalarField N → ScalarField N)
    (ψ n : ScalarField N) (q : ConfigSpace N) : functionalDerivN0 m e Vhat ψ n q =
      (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q := rfl

private theorem functionalDerivPsi1_eq {N : ℕ} (m : ℝ) (ψ n : ScalarField N) (P₀ : VecField N)
    (q : ConfigSpace N) : functionalDerivPsi1 m ψ n P₀ q =
      m⁻¹ * spatialDiv (fun i x ↦ P₀ i x - n x * spatialPartial i ψ x) q := rfl

private theorem functionalDerivN1_eq {N : ℕ} (m e : ℝ) (Vhat : ScalarField N → ScalarField N)
    (ψ n : ScalarField N) (q : ConfigSpace N) : functionalDerivN1 m e Vhat ψ n q =
      (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q := rfl

private theorem functionalDerivP01_eq {N : ℕ} (m : ℝ) (ψ : ScalarField N) (i : Fin N)
    (q : ConfigSpace N) : functionalDerivP01 m ψ i q = -m⁻¹ * spatialPartial i ψ q := rfl

private theorem functionalDerivS02_eq {N : ℕ} (m : ℝ) (i j : Fin N) (q : ConfigSpace N) :
    functionalDerivS02 m i j q = if i = j then 1 / (2 * m) else 0 := rfl

private theorem half_mul_inv (m : ℝ) : (1 / 2 : ℝ) * m⁻¹ = 1 / (2 * m) := by
  by_cases hm : m = 0 <;> [simp [hm]; field_simp [hm]]

private theorem sum_Icc_one_one (f : Finset.Icc 1 1 → ℝ) :
    (∑ k : Finset.Icc 1 1, f k) = f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ :=
  Fintype.sum_eq_single (⟨1, by simp⟩ : Finset.Icc 1 1) fun k hk ↦
    False.elim (hk (Subtype.ext (by have := Finset.mem_Icc.mp k.2; change k.1 = 1; omega)))

private theorem sum_Icc_one_two (f : Finset.Icc 1 2 → ℝ) :
    (∑ k : Finset.Icc 1 2, f k) =
      f ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ +
        f ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  let k1 : Finset.Icc 1 2 := ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let k2 : Finset.Icc 1 2 := ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hne : k1 ≠ k2 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have huniv : (Finset.univ : Finset (Finset.Icc 1 2)) = {k1, k2} := by
    ext ⟨k, hk⟩
    have := Finset.mem_Icc.mp hk
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, k1,
      k2, true_iff]
    omega
  rw [huniv, Finset.sum_pair hne]

private theorem integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ x, (∑ i ∈ s, g i x) ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem ibp_pairing_spatialGrad {N : ℕ} (F : VecField N) (σ : ConfigSpaceFunc N)
    (hF : ∀ i, Differentiable ℝ (F i))
    (hInt1 : ∀ i, Integrable (fun q : ConfigSpace N ↦ spatialPartial i (F i) q * σ q))
    (hInt2 : ∀ i, Integrable (fun q : ConfigSpace N ↦ F i q * spatialPartial i σ q))
    (hInt_prod : ∀ i, Integrable (fun q : ConfigSpace N ↦ F i q * σ q)) :
    (∫ q : ConfigSpace N, ∑ i : Fin N, F i q * spatialPartial i σ q) =
      -∫ q : ConfigSpace N, spatialDiv F q * σ q := by
  have hibp (i : Fin N) :
      (∫ q : ConfigSpace N, F i q * spatialPartial i σ q) =
        -∫ q : ConfigSpace N, spatialPartial i (F i) q * σ q := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hInt1 i) (hInt2 i) (hInt_prod i)
      (fun q _ ↦ hF i q) (fun q _ ↦ σ.differentiable q)
  rw [integral_sum_finset Finset.univ fun i _ ↦ hInt2 i]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_sum_finset Finset.univ fun i _ ↦ hInt1 i]
  congr 2; funext q
  simp only [spatialDiv_eq, Finset.sum_mul]

/-- For $m_0 = 0$, the variational derivatives `(swDerivPsi, swDerivN)` of
`vlasovPoissonHamiltonian` at a smooth density $n$ recover
`(functionalDerivPsi0, functionalDerivN0)` (line 525). -/
theorem swDeriv_vlasovPoisson_m0_eq_functionalDeriv {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ : ConfigSpaceFunc N) (V : ConfigSpaceFunc N)
    (n_fun : ScalarField N) (hV : ∀ q, V q = Vhat n_fun q)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (hn_diff : Differentiable ℝ n_fun) (δψ : ConfigSpaceFunc N)
    (hInt1 : ∀ i, Integrable (fun q : ConfigSpace N ↦
      spatialPartial i (fun x ↦ n_fun x * spatialPartial i ψ x) q * δψ q))
    (hInt2 : ∀ i, Integrable (fun q : ConfigSpace N ↦
      (n_fun q * spatialPartial i ψ q) * spatialPartial i δψ q))
    (hInt_prod : ∀ i, Integrable (fun q : ConfigSpace N ↦
      (n_fun q * spatialPartial i ψ q) * δψ q)) :
    let h := vlasovPoissonSingleParticleHam m e V
    (∀ q, swDerivN ψ h q = functionalDerivN0 m e Vhat ψ n_fun q) ∧
      swDerivPsi ψ (scalarFieldToDual n_fun hn) (0 : Module.Dual ℝ (isostaticPhaseSubalgebra N))
          h δψ =
        ∫ q : ConfigSpace N, functionalDerivPsi0 m ψ n_fun q * δψ q := by
  refine ⟨fun q ↦ by
    simp [vlasovPoissonSingleParticleHam_def, functionalDerivN0_eq, configGrad_eq, hV q], ?_⟩
  rw [swDerivPsi_apply, vlasovPoissonSingleParticleHam_def, add_lie,
    show ⁅(e • pullbackConfig V : PhaseSpaceFunc N), pullbackConfig δψ⁆ = 0 from by
      ext z; simp [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply],
    add_zero, scovelWeinsteinPhaseMap_apply, LinearMap.zero_apply, add_zero,
    scalarFieldToDual_apply]
  have hintegrand : (fun q : ConfigSpace N ↦ n_fun q * zeroSectionRestrictLM N
      (⁅kineticEnergyFunc m, pullbackConfig δψ⁆.compDiffeo (tauShift ψ)) q) =
      fun q ↦ m⁻¹ * ∑ i : Fin N, (n_fun q * spatialPartial i ψ q) * spatialPartial i δψ q :=
    funext fun q ↦ by
      rw [zeroSectionRestrictLM_apply, PhaseSpaceFunc.compDiffeo_apply, tauShift_apply,
        lie_kineticEnergyFunc_pullbackConfig, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply, Pi.zero_apply, configGrad_eq]
      ring
  rw [hintegrand, integral_const_mul,
    ibp_pairing_spatialGrad (fun i x ↦ n_fun x * spatialPartial i ψ x) δψ
      (fun i q ↦ (hn_diff q).mul ((ψ.contDiff_configGrad_apply i).differentiable (by simp) q))
      hInt1 hInt2 hInt_prod, ← integral_neg, ← integral_const_mul]
  congr 1; funext q; rw [functionalDerivPsi0_eq]; ring

private theorem partialP_swDerivS_eq {N : ℕ} (ψ : ConfigSpaceFunc N) (h : PhaseSpaceFunc N)
    (q' p' : ConfigSpace N) (i : Fin N) :
    partialP ((swDerivS ψ h : isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) (q', p') i =
      partialP h (q', p' - configGrad ψ q') i := by
  have hs : (((swDerivS ψ h : isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) :
      PhaseSpace N → ℝ) = fun z ↦ h (z.1, z.2 - configGrad ψ z.1) -
      h (z.1, -configGrad ψ z.1) := funext fun z ↦ swDerivS_coe_apply ψ h z
  rw [partialP_eq]
  have hd : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
      h (w.1, w.2 - configGrad ψ w.1)) (q', p') :=
    (h.smooth.comp (contDiff_fst.prodMk
      (contDiff_snd.sub (ψ.contDiff_configGrad.comp contDiff_fst)))).differentiable (by simp) _
  have hdc : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ h (w.1, -configGrad ψ w.1)) (q', p') :=
    (h.smooth.comp (contDiff_fst.prodMk
      (ψ.contDiff_configGrad.neg.comp contDiff_fst))).differentiable (by simp) _
  rw [hs, fderiv_fun_sub hd hdc, sub_apply]
  have hc0 : fderiv ℝ (fun w : PhaseSpace N ↦ h (w.1, -configGrad ψ w.1)) (q', p')
      (0, Pi.single i 1) = 0 := by
    change fderiv ℝ ((fun x : ConfigSpace N ↦ h (x, -configGrad ψ x)) ∘ Prod.fst) (q', p')
      (0, Pi.single i 1) = 0
    rw [fderiv_comp (q', p') ((h.smooth.comp (contDiff_id.prodMk
        ψ.contDiff_configGrad.neg)).differentiable (by simp) q') differentiableAt_fst,
      ContinuousLinearMap.comp_apply, fderiv_fst]; simp
  have hshift : fderiv ℝ (fun w : PhaseSpace N ↦ h (w.1, w.2 - configGrad ψ w.1)) (q', p')
      (0, Pi.single i 1) = partialP h (q', p' - configGrad ψ q') i := by
    have hemb := hasFDerivAt_prodMk_right (𝕜 := ℝ) q' p'
    have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
      (fderiv_comp p' hd hemb.differentiableAt)
    rw [ContinuousLinearMap.comp_apply, hemb.fderiv, ContinuousLinearMap.inr_apply] at h1
    rw [← h1]
    have hsub' : HasFDerivAt (fun p : ConfigSpace N ↦ p - configGrad ψ q')
        (ContinuousLinearMap.id ℝ (ConfigSpace N)) p' :=
      (hasFDerivAt_id p').sub_const _
    have hf_diff : DifferentiableAt ℝ (fun p : ConfigSpace N ↦ h (q', p)) (p' - configGrad ψ q') :=
      (h.differentiable _).comp _ (hasFDerivAt_prodMk_right q' _).differentiableAt
    change fderiv ℝ ((fun p : ConfigSpace N ↦ h (q', p)) ∘ fun p ↦ p - configGrad ψ q') p'
        (Pi.single i 1) = _
    rw [fderiv_comp p' hf_diff hsub'.differentiableAt, hsub'.fderiv, ContinuousLinearMap.comp_id]
    have h2 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
      (fderiv_comp (p' - configGrad ψ q') (h.differentiable _)
        (hasFDerivAt_prodMk_right q' (p' - configGrad ψ q')).differentiableAt)
    rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right q' _).fderiv,
      ContinuousLinearMap.inr_apply, ← partialP_eq] at h2
    exact h2
  rw [hc0, sub_zero, hshift]

private theorem partialP_lie_kineticEnergyFunc_pullbackConfig {N : ℕ} (m : ℝ)
    (δψ : ConfigSpaceFunc N) (w : PhaseSpace N) (i : Fin N) :
    partialP (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
        PhaseSpaceFunc N) w i = -m⁻¹ * spatialPartial i δψ w.1 := by
  have hfn : ((⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
        PhaseSpaceFunc N) : PhaseSpace N → ℝ) =
      fun z ↦ -m⁻¹ * ∑ j : Fin N, z.2 j * spatialPartial j δψ z.1 :=
    funext fun z ↦ lie_kineticEnergyFunc_pullbackConfig m δψ z
  rw [partialP_eq, hfn]
  have hd : DifferentiableAt ℝ (fun z : PhaseSpace N ↦
      -m⁻¹ * ∑ j : Fin N, z.2 j * spatialPartial j δψ z.1) w :=
    ((contDiff_const.mul (ContDiff.sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff.comp
        contDiff_snd).mul ((δψ.contDiff_configGrad_apply j).comp
          contDiff_fst))).differentiable (by simp)) _
  have hcomp := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
    (fderiv_comp w.2 hd (hasFDerivAt_prodMk_right w.1 w.2).differentiableAt)
  rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right w.1 w.2).fderiv,
    ContinuousLinearMap.inr_apply] at hcomp
  rw [← hcomp]
  let L : ConfigSpace N →L[ℝ] ℝ :=
    -m⁻¹ • ∑ j : Fin N, (spatialPartial j δψ w.1) • ContinuousLinearMap.proj j
  have hL_eq : ((fun z : PhaseSpace N ↦
      -m⁻¹ * ∑ j : Fin N, z.2 j * spatialPartial j δψ z.1) ∘ Prod.mk w.1) = L := by
    ext p
    simp only [L, Function.comp_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL_eq, L.fderiv]; simp [L, Pi.single_apply]

/-- For $m_0 \in \{1, 2\}$, `swDerivN`, `swDerivPsi`, and `momTaylorExtract` of
`vlasovPoissonSingleParticleHam` recover `functionalDerivN1`, `functionalDerivPsi1`,
`functionalDerivP01`, and `functionalDerivS02` (lines 544, 568). -/
theorem swDeriv_vlasovPoisson_m1_m2_eq_functionalDeriv {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ : ConfigSpaceFunc N) (V : ConfigSpaceFunc N)
    (n_fun : ScalarField N) (hV : ∀ q, V q = Vhat n_fun q)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (hn_diff : Differentiable ℝ n_fun) (P₀ : VecField N) (hP₀_diff : ∀ i, Differentiable ℝ (P₀ i))
    (S₀ : MatField N) (hS : IsSymmetricMat S₀)
    (hμ1 : ∀ (C : SmoothComomentVec N 1 1) (d : Finset.Icc 1 1),
      Integrable (tensorContraction (momentVec1 P₀ d).val (C d).val))
    (hμ2 : ∀ (C : SmoothComomentVec N 1 2) (d : Finset.Icc 1 2),
      Integrable (tensorContraction (momentVec2 P₀ S₀ hS d).val (C d).val))
    (δψ : ConfigSpaceFunc N)
    (hInt1 : ∀ i, Integrable (fun q : ConfigSpace N ↦
      spatialPartial i (fun x ↦ P₀ i x - n_fun x * spatialPartial i ψ x) q * δψ q))
    (hInt2 : ∀ i, Integrable (fun q : ConfigSpace N ↦
      (P₀ i q - n_fun q * spatialPartial i ψ q) * spatialPartial i δψ q))
    (hInt_prod : ∀ i, Integrable (fun q : ConfigSpace N ↦
      (P₀ i q - n_fun q * spatialPartial i ψ q) * δψ q)) :
    let h := vlasovPoissonSingleParticleHam m e V
    (∀ q, swDerivN ψ h q = functionalDerivN1 m e Vhat ψ n_fun q) ∧
    (swDerivPsi ψ (scalarFieldToDual n_fun hn) (piDualMap 1 (momentVecToDual (momentVec1 P₀) hμ1))
        h δψ = ∫ q : ConfigSpace N, functionalDerivPsi1 m ψ n_fun P₀ q * δψ q) ∧
    (swDerivPsi ψ (scalarFieldToDual n_fun hn)
        (piDualMap 2 (momentVecToDual (momentVec2 P₀ S₀ hS) hμ2)) h δψ =
      ∫ q : ConfigSpace N, functionalDerivPsi1 m ψ n_fun P₀ q * δψ q) ∧
    (∀ (idx : Fin 1 → Fin N) q,
      momTaylorExtract 1 (swDerivS ψ h) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ idx q =
        functionalDerivP01 m ψ (idx 0) q) ∧
    (∀ (idx : Fin 2 → Fin N) q,
      momTaylorExtract 2 (swDerivS ψ h) ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ idx q =
        functionalDerivS02 m (idx 0) (idx 1) q) := by
  intro h
  have hV_lie : ⁅(e • pullbackConfig V : PhaseSpaceFunc N), pullbackConfig δψ⁆ = 0 := by
    ext z; simp [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply]
  have hlie :
      ⁅h, pullbackConfig δψ⁆ = ⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ := by
    dsimp only [h]; rw [vlasovPoissonSingleParticleHam_def, add_lie, hV_lie, add_zero]
  have hS_partial1 (i : Fin N) (q : ConfigSpace N) :
      partialP ((swDerivS ψ h : isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) (q, 0) i =
        functionalDerivP01 m ψ i q := by
    rw [partialP_swDerivS_eq]
    dsimp only [h]
    rw [vlasovPoissonSingleParticleHam_def, PhaseSpaceFunc.coe_add, partialP_add,
      PhaseSpaceFunc.coe_smul, partialP_smul, partialP_pullbackConfig]
    simp only [Pi.add_apply, Pi.zero_apply, smul_zero, add_zero,
      partialP_kineticEnergyFunc, zero_sub, Pi.neg_apply, functionalDerivP01_eq, configGrad_eq]
    ring
  have hm1_psi :
      swDerivPsi ψ (scalarFieldToDual n_fun hn)
          (piDualMap 1 (momentVecToDual (momentVec1 P₀) hμ1)) h δψ =
        ∫ q : ConfigSpace N, functionalDerivPsi1 m ψ n_fun P₀ q * δψ q := by
    have hInt_p := integrable_inv_fac_contraction ψ
      ⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆
      (momentVec1 P₀) hμ1 ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
    have hInt_n : Integrable (fun q : ConfigSpace N ↦
        n_fun q * ⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆
          (q, -configGrad ψ q)) :=
      hn (ConfigSpaceFunc.ofContDiff _
        (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆.smooth.comp
          (contDiff_id.prodMk ψ.contDiff_configGrad.neg)))
    rw [swDerivPsi_apply, hlie, ← gammaMomentMap_def, gammaMomentMap_smooth_apply, sum_Icc_one_one,
      ← integral_const_mul, ← integral_add hInt_n hInt_p]
    have hcongr : (fun q : ConfigSpace N ↦
        n_fun q * (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
            PhaseSpaceFunc N) (q, -configGrad ψ q) +
          ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
            (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
            (fun idx q' ↦ momIteratedPartial 1
              (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
                PhaseSpaceFunc N) idx
              (q', -configGrad ψ q')) q) =
        fun q ↦ -m⁻¹ * ∑ i : Fin N,
          (P₀ i q - n_fun q * spatialPartial i ψ q) * spatialPartial i δψ q := by
      funext q
      rw [tensorContraction_eq, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm]
      have hp1 (i : Fin N) (q' : ConfigSpace N) :
          partialP (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
              PhaseSpaceFunc N) (q', -configGrad ψ q') i =
            -m⁻¹ * spatialPartial i δψ q' :=
        partialP_lie_kineticEnergyFunc_pullbackConfig m δψ (q', -configGrad ψ q') i
      have hfunU (j : Fin N) (a : Fin 1) :
          (Equiv.funUnique (Fin 1) (Fin N)).symm j a = j := rfl
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hfunU,
        momentVec1_val, Fin.cast_zero, momIteratedPartial_succ,
        momIteratedPartial_zero, hp1, lie_kineticEnergyFunc_pullbackConfig, Pi.neg_apply,
        configGrad_eq]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, integral_const_mul, ibp_pairing_spatialGrad
      (fun i x ↦ P₀ i x - n_fun x * spatialPartial i ψ x) δψ (fun i q ↦ (hP₀_diff i q).sub
        ((hn_diff q).mul ((ψ.contDiff_configGrad_apply i).differentiable (by simp) q)))
      hInt1 hInt2 hInt_prod, mul_neg, neg_mul, neg_neg, ← integral_const_mul]
    congr 1; funext q; rw [functionalDerivPsi1_eq]; ring
  refine ⟨fun q ↦ by
    dsimp only [h]
    rw [swDerivN_apply, vlasovPoissonSingleParticleHam_def, PhaseSpaceFunc.coe_add,
      PhaseSpaceFunc.coe_smul, Pi.add_apply, Pi.smul_apply, kineticEnergyFunc_apply,
      pullbackConfig_apply, smul_eq_mul]
    dsimp only
    rw [hV q, functionalDerivN1_eq]
    simp only [Pi.neg_apply, neg_sq, configGrad_eq], hm1_psi, ?_, fun idx q ↦ ?_, fun idx q ↦ ?_⟩
  · have h_m1_eq : swDerivPsi ψ (scalarFieldToDual n_fun hn)
        (piDualMap 2 (momentVecToDual (momentVec2 P₀ S₀ hS) hμ2)) h δψ =
        swDerivPsi ψ (scalarFieldToDual n_fun hn)
          (piDualMap 1 (momentVecToDual (momentVec1 P₀) hμ1)) h δψ := by
      rw [swDerivPsi_apply, swDerivPsi_apply, hlie, ← gammaMomentMap_def, ← gammaMomentMap_def,
        gammaMomentMap_smooth_apply, gammaMomentMap_smooth_apply, sum_Icc_one_two,
        sum_Icc_one_one]
      have hp2 (idx : Fin 2 → Fin N) (q' : ConfigSpace N) :
          momIteratedPartial 2
              (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
                PhaseSpaceFunc N) idx (q', -configGrad ψ q') = 0 := by
        rw [momIteratedPartial_succ, momIteratedPartial_succ, momIteratedPartial_zero]
        have hfun : (fun w : PhaseSpace N ↦
            partialP (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
              PhaseSpaceFunc N) w (idx 0)) =
            fun w ↦ -m⁻¹ * spatialPartial (idx 0) δψ w.1 :=
          funext fun w ↦ partialP_lie_kineticEnergyFunc_pullbackConfig m δψ w (idx 0)
        rw [hfun, partialP_eq]
        change fderiv ℝ ((fun x : ConfigSpace N ↦
            -m⁻¹ * spatialPartial (idx 0) δψ x) ∘ Prod.fst) (q', -configGrad ψ q')
          (0, Pi.single ((idx ∘ Fin.succ) 0) 1) = 0
        rw [fderiv_comp (q', -configGrad ψ q') ((contDiff_const.mul
            (δψ.contDiff_configGrad_apply (idx 0))).differentiable (by simp) q')
            differentiableAt_fst,
          ContinuousLinearMap.comp_apply, fderiv_fst]; simp
      have hdeg2_zero :
          tensorContraction
              (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
              (fun idx q' ↦ momIteratedPartial 2
                (⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig δψ⁆ :
                  PhaseSpaceFunc N) idx
                (q', -configGrad ψ q')) = fun _ ↦ 0 := by
        funext q; rw [tensorContraction_eq]
        simp only [hp2, mul_zero, Finset.sum_const_zero]
      have hdeg1_eq :
          (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val =
            (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val := by
        funext idx q; simp only [momentVec2_one_val, momentVec1_val]; rfl
      rw [hdeg2_zero, integral_zero, mul_zero, add_zero, hdeg1_eq]
    rw [h_m1_eq, hm1_psi]
  · rw [momTaylorExtract_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      momIteratedPartial_succ, momIteratedPartial_zero]
    exact hS_partial1 (idx 0) q
  · rw [momTaylorExtract_apply, Nat.factorial_two, Nat.cast_two, momIteratedPartial_succ,
      momIteratedPartial_succ, momIteratedPartial_zero]
    have hfun : (fun w : PhaseSpace N ↦
        partialP ((swDerivS ψ h : isostaticPhaseSubalgebra N) : PhaseSpaceFunc N) w (idx 0)) =
        fun w ↦ -m⁻¹ * spatialPartial (idx 0) ψ w.1 + m⁻¹ * w.2 (idx 0) := by
      funext ⟨q', p'⟩
      rw [partialP_swDerivS_eq]
      dsimp only [h]
      rw [vlasovPoissonSingleParticleHam_def, PhaseSpaceFunc.coe_add, partialP_add,
        PhaseSpaceFunc.coe_smul, partialP_smul, partialP_pullbackConfig]
      simp only [Pi.add_apply, Pi.zero_apply, smul_zero, add_zero,
        partialP_kineticEnergyFunc, Pi.sub_apply, configGrad_eq]
      ring
    rw [hfun, partialP_eq]
    have hd1 : DifferentiableAt ℝ (fun w : PhaseSpace N ↦
        -m⁻¹ * spatialPartial (idx 0) ψ w.1) (q, 0) :=
      ((contDiff_const.mul ((ψ.contDiff_configGrad_apply (idx 0)).comp
        contDiff_fst)).differentiable (by simp)) _
    let L : PhaseSpace N →L[ℝ] ℝ :=
      m⁻¹ • (ContinuousLinearMap.proj (idx 0)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hd2 : DifferentiableAt ℝ (fun w : PhaseSpace N ↦ m⁻¹ * w.2 (idx 0)) (q, 0) :=
      L.differentiableAt
    rw [fderiv_fun_add hd1 hd2, add_apply]
    have h10 : fderiv ℝ (fun w : PhaseSpace N ↦ -m⁻¹ * spatialPartial (idx 0) ψ w.1) (q, 0)
        (0, Pi.single (idx 1) 1) = 0 := by
      change fderiv ℝ ((fun x : ConfigSpace N ↦ -m⁻¹ * spatialPartial (idx 0) ψ x) ∘ Prod.fst)
        (q, 0) (0, Pi.single (idx 1) 1) = 0
      rw [fderiv_comp (q, 0) ((contDiff_const.mul
          (ψ.contDiff_configGrad_apply (idx 0))).differentiable (by simp) q) differentiableAt_fst,
        ContinuousLinearMap.comp_apply, fderiv_fst]; simp
    have h20 : fderiv ℝ (fun w : PhaseSpace N ↦ m⁻¹ * w.2 (idx 0)) (q, 0)
        (0, Pi.single (idx 1) 1) = if idx 0 = idx 1 then m⁻¹ else 0 := by
      change fderiv ℝ L (q, 0) (0, Pi.single (idx 1) 1) = _
      rw [L.fderiv]; simp [L, Pi.single_apply]
    have hidx1 : (idx ∘ Fin.succ) 0 = idx 1 := rfl
    rw [hidx1, h10, zero_add, h20, functionalDerivS02_eq]
    split_ifs <;> [(rw [← one_div]; exact half_mul_inv m); simp]

/-- Smooth density correspondence: for a smooth decaying density $f(t, q, p)$ solving
`HoldsCanonicalVlasovEq` with potential $V(t) = \hat{V}(n(t))$, its weak pairing derivative
$\int \partial_t f(t)\,Q\,dz$ equals $\int f(t)\,\{Q, \frac{1}{2m}|p|^2 + e\,\pi^* V(t)\}\,dz$. -/
theorem canonicalVlasov_implies_weak_liouville {N : ℕ} (m e : ℝ)
    (f : ℝ → PhaseSpace N → ℝ) (V : ℝ → ConfigSpaceFunc N)
    (hf_smooth : ∀ t, ContDiff ℝ 1 (f t))
    (hvlasov : HoldsCanonicalVlasovEq m e f (fun t q ↦ V t q))
    (Q : PhaseSpaceFunc N) (t : ℝ)
    (hIntQ : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      f t z * (m⁻¹ * z.2 i * Q z)))
    (hdq_f : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)))
    (hdq_Q : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      f t z * (m⁻¹ * z.2 i * partialQ Q z i)))
    (hIntP : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      f t z * (e * spatialPartial i (V t) z.1 * Q z)))
    (hdp_f : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z)))
    (hdp_Q : ∀ i : Fin N, Integrable (fun z : PhaseSpace N ↦
      f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i))) :
    (∫ z : PhaseSpace N, timePartial f t z * Q z) =
      ∫ z : PhaseSpace N, f t z * ⁅Q, vlasovPoissonSingleParticleHam m e (V t)⁆ z := by
  have h_eq : ∀ z : PhaseSpace N,
      timePartial f t z * Q z =
        -(∑ i : Fin N, partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)) +
          ∑ i : Fin N, partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z) := by
    intro z
    have hv := hvlasov t z
    have hv' : timePartial f t z =
        -(m⁻¹ * ∑ i : Fin N, z.2 i * partialQ (f t) z i) +
          e * ∑ i : Fin N, spatialPartial i (V t) z.1 * partialP (f t) z i := by linarith
    rw [hv', add_mul, neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_ibpQ (i : Fin N) :
      (∫ z : PhaseSpace N, partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)) =
        -∫ z : PhaseSpace N, f t z * (m⁻¹ * z.2 i * partialQ Q z i) := by
    have hL_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hdq_f i
    have hR_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        f t z * (m⁻¹ * z.2 i * partialQ Q z i)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hdq_Q i
    have hP_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        f t z * (m⁻¹ * z.2 i * Q z)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hIntQ i
    have hae : ∀ᵐ p : ConfigSpace N,
        (∫ q : ConfigSpace N, partialQ (f t) (q, p) i * (m⁻¹ * p i * Q (q, p))) =
          -∫ q : ConfigSpace N, f t (q, p) * (m⁻¹ * p i * partialQ Q (q, p) i) := by
      filter_upwards [hL_int.prod_left_ae, hR_int.prod_left_ae, hP_int.prod_left_ae]
        with p hpL hpR hpP
      have hdf : ∀ q : ConfigSpace N, DifferentiableAt ℝ (fun q' ↦ f t (q', p)) q := fun q ↦
        ((hf_smooth t).differentiable one_ne_zero (q, p)).comp q
          (hasFDerivAt_prodMk_left q p).differentiableAt
      have hdg : ∀ q : ConfigSpace N,
          DifferentiableAt ℝ (fun q' ↦ m⁻¹ * p i * Q (q', p)) q := fun q ↦
        ((Q.differentiable (q, p)).comp q
          (hasFDerivAt_prodMk_left q p).differentiableAt).const_mul (m⁻¹ * p i)
      have hderiv1 (q : ConfigSpace N) :
          fderiv ℝ (fun q' ↦ f t (q', p)) q (Pi.single i 1) * (m⁻¹ * p i * Q (q, p)) =
            partialQ (f t) (q, p) i * (m⁻¹ * p i * Q (q, p)) := by
        have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
          (fderiv_comp q ((hf_smooth t).differentiable one_ne_zero (q, p))
            (hasFDerivAt_prodMk_left q p).differentiableAt)
        rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_left q p).fderiv,
          ContinuousLinearMap.inl_apply, ← partialQ_eq] at h1
        change (fderiv ℝ (f t ∘ fun e : ConfigSpace N ↦ (e, p)) q) (Pi.single i 1) * _ = _
        rw [h1]
      have hderiv2 (q : ConfigSpace N) :
          f t (q, p) * fderiv ℝ (fun q' ↦ m⁻¹ * p i * Q (q', p)) q (Pi.single i 1) =
            f t (q, p) * (m⁻¹ * p i * partialQ Q (q, p) i) := by
        congr 1
        have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
          (fderiv_comp q (Q.differentiable (q, p))
            (hasFDerivAt_prodMk_left q p).differentiableAt)
        rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_left q p).fderiv,
          ContinuousLinearMap.inl_apply, ← partialQ_eq] at h1
        have hconst : (fun q' : ConfigSpace N ↦ m⁻¹ * p i * Q (q', p)) =
            fun q' ↦ (m⁻¹ * p i) * (Q ∘ fun e : ConfigSpace N ↦ (e, p)) q' := rfl
        have hd_comp : DifferentiableAt ℝ (Q ∘ fun e : ConfigSpace N ↦ (e, p)) q :=
          (Q.differentiable (q, p)).comp q (hasFDerivAt_prodMk_left q p).differentiableAt
        rw [hconst, fderiv_const_mul hd_comp, smul_apply, smul_eq_mul, h1]
      have hibp_raw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure (ConfigSpace N))) (v := Pi.single i 1)
        (hpL.congr (Filter.Eventually.of_forall fun q ↦ (hderiv1 q).symm))
        (hpR.congr (Filter.Eventually.of_forall fun q ↦ (hderiv2 q).symm))
        hpP (fun q _ ↦ hdf q) (fun q _ ↦ hdg q)
      have hibp : (∫ x : ConfigSpace N, fderiv ℝ (fun q' ↦ f t (q', p)) x (Pi.single i 1) *
            (m⁻¹ * p i * Q (x, p))) =
          -∫ x : ConfigSpace N, f t (x, p) *
            fderiv ℝ (fun q' ↦ m⁻¹ * p i * Q (q', p)) x (Pi.single i 1) := by linarith
      rw [integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (hderiv1 q).symm), hibp]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ hderiv2 q)
    rw [show (∫ z : PhaseSpace N, partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)) =
        ∫ z : ConfigSpace N × ConfigSpace N, partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)
          ∂(volume.prod volume) by rw [Measure.volume_eq_prod],
      integral_prod_symm _ hL_int, integral_congr_ae hae, integral_neg,
      show (∫ z : PhaseSpace N, f t z * (m⁻¹ * z.2 i * partialQ Q z i)) =
        ∫ z : ConfigSpace N × ConfigSpace N, f t z * (m⁻¹ * z.2 i * partialQ Q z i)
          ∂(volume.prod volume) by rw [Measure.volume_eq_prod],
      integral_prod_symm _ hR_int]
  have h_ibpP (i : Fin N) :
      (∫ z : PhaseSpace N, partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z)) =
        -∫ z : PhaseSpace N, f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i) := by
    have hL_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hdp_f i
    have hR_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hdp_Q i
    have hP_int : Integrable (fun z : ConfigSpace N × ConfigSpace N ↦
        f t z * (e * spatialPartial i (V t) z.1 * Q z)) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hIntP i
    have hae : ∀ᵐ q : ConfigSpace N,
        (∫ p : ConfigSpace N,
            partialP (f t) (q, p) i * (e * spatialPartial i (V t) q * Q (q, p))) =
          -∫ p : ConfigSpace N,
            f t (q, p) * (e * spatialPartial i (V t) q * partialP Q (q, p) i) := by
      filter_upwards [hL_int.prod_right_ae, hR_int.prod_right_ae, hP_int.prod_right_ae]
        with q hqL hqR hqP
      have hdf : ∀ p : ConfigSpace N, DifferentiableAt ℝ (fun p' ↦ f t (q, p')) p := fun p ↦
        ((hf_smooth t).differentiable one_ne_zero (q, p)).comp p
          (hasFDerivAt_prodMk_right q p).differentiableAt
      have hdg : ∀ p : ConfigSpace N,
          DifferentiableAt ℝ (fun p' ↦ e * spatialPartial i (V t) q * Q (q, p')) p := fun p ↦
        ((Q.differentiable (q, p)).comp p
          (hasFDerivAt_prodMk_right q p).differentiableAt).const_mul (e * spatialPartial i (V t) q)
      have hderiv1 (p : ConfigSpace N) :
          fderiv ℝ (fun p' ↦ f t (q, p')) p (Pi.single i 1) *
              (e * spatialPartial i (V t) q * Q (q, p)) =
            partialP (f t) (q, p) i * (e * spatialPartial i (V t) q * Q (q, p)) := by
        have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
          (fderiv_comp p ((hf_smooth t).differentiable one_ne_zero (q, p))
            (hasFDerivAt_prodMk_right q p).differentiableAt)
        rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right q p).fderiv,
          ContinuousLinearMap.inr_apply, ← partialP_eq] at h1
        change (fderiv ℝ (f t ∘ Prod.mk q) p) (Pi.single i 1) * _ = _
        rw [h1]
      have hderiv2 (p : ConfigSpace N) :
          f t (q, p) * fderiv ℝ (fun p' ↦ e * spatialPartial i (V t) q * Q (q, p')) p
              (Pi.single i 1) =
            f t (q, p) * (e * spatialPartial i (V t) q * partialP Q (q, p) i) := by
        congr 1
        have h1 := congrArg (fun M : ConfigSpace N →L[ℝ] ℝ ↦ M (Pi.single i 1))
          (fderiv_comp p (Q.differentiable (q, p))
            (hasFDerivAt_prodMk_right q p).differentiableAt)
        rw [ContinuousLinearMap.comp_apply, (hasFDerivAt_prodMk_right q p).fderiv,
          ContinuousLinearMap.inr_apply, ← partialP_eq] at h1
        have hconst : (fun p' : ConfigSpace N ↦ e * spatialPartial i (V t) q * Q (q, p')) =
            fun p' ↦ (e * spatialPartial i (V t) q) * (Q ∘ Prod.mk q) p' := rfl
        have hd_comp : DifferentiableAt ℝ (Q ∘ Prod.mk q) p :=
          (Q.differentiable (q, p)).comp p (hasFDerivAt_prodMk_right q p).differentiableAt
        rw [hconst, fderiv_const_mul hd_comp, smul_apply, smul_eq_mul, h1]
      have hibp_raw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := (volume : Measure (ConfigSpace N))) (v := Pi.single i 1)
        (hqL.congr (Filter.Eventually.of_forall fun p ↦ (hderiv1 p).symm))
        (hqR.congr (Filter.Eventually.of_forall fun p ↦ (hderiv2 p).symm))
        hqP (fun p _ ↦ hdf p) (fun p _ ↦ hdg p)
      have hibp : (∫ x : ConfigSpace N, fderiv ℝ (fun p' ↦ f t (q, p')) x (Pi.single i 1) *
            (e * spatialPartial i (V t) q * Q (q, x))) =
          -∫ x : ConfigSpace N, f t (q, x) *
            fderiv ℝ (fun p' ↦ e * spatialPartial i (V t) q * Q (q, p')) x (Pi.single i 1) := by
        linarith
      rw [integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hderiv1 p).symm), hibp]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hderiv2 p)
    rw [show (∫ z : PhaseSpace N,
          partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z)) =
        ∫ z : ConfigSpace N × ConfigSpace N,
          partialP (f t) z i * (e * spatialPartial i (V t) z.1 * Q z) ∂(volume.prod volume) by
          rw [Measure.volume_eq_prod],
      integral_prod _ hL_int, integral_congr_ae hae, integral_neg,
      show (∫ z : PhaseSpace N,
          f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i)) =
        ∫ z : ConfigSpace N × ConfigSpace N,
          f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i) ∂(volume.prod volume) by
          rw [Measure.volume_eq_prod],
      integral_prod _ hR_int]
  have hRHS : ∀ z : PhaseSpace N, f t z * ⁅Q, vlasovPoissonSingleParticleHam m e (V t)⁆ z =
      ∑ i : Fin N, (f t z * (m⁻¹ * z.2 i * partialQ Q z i) -
        f t z * (e * spatialPartial i (V t) z.1 * partialP Q z i)) := by
    intro z
    rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply, pairing_eq_sum, pairing_eq_sum]
    have hP (i : Fin N) :
        partialP (vlasovPoissonSingleParticleHam m e (V t)) z i = m⁻¹ * z.2 i := by
      rw [vlasovPoissonSingleParticleHam_def, PhaseSpaceFunc.coe_add, partialP_add,
        PhaseSpaceFunc.coe_smul, partialP_smul]
      simp [partialP_pullbackConfig, partialP_kineticEnergyFunc]
    have hQ (i : Fin N) : partialQ (vlasovPoissonSingleParticleHam m e (V t)) z i =
        e * spatialPartial i (V t) z.1 := by
      rw [vlasovPoissonSingleParticleHam_def, PhaseSpaceFunc.coe_add, partialQ_add,
        PhaseSpaceFunc.coe_smul, partialQ_smul]
      simp [partialQ_kineticEnergyFunc, partialQ_pullbackConfig, configGrad_eq]
    simp_rw [hP, hQ, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hInt_q : Integrable (fun z : PhaseSpace N ↦
      -∑ i : Fin N, partialQ (f t) z i * (m⁻¹ * z.2 i * Q z)) :=
    (integrable_sum_finset Finset.univ fun i _ ↦ hdq_f i).neg
  rw [integral_congr_ae (Filter.Eventually.of_forall h_eq),
    integral_add hInt_q (integrable_sum_finset Finset.univ fun i _ ↦ hdp_f i),
    integral_neg, integral_sum_finset Finset.univ fun i _ ↦ hdq_f i,
    integral_sum_finset Finset.univ fun i _ ↦ hdp_f i]
  simp_rw [h_ibpQ, h_ibpP, Finset.sum_neg_distrib, neg_neg]
  rw [← integral_sum_finset Finset.univ fun i _ ↦ hdq_Q i,
    ← integral_sum_finset Finset.univ fun i _ ↦ hdp_Q i, ← sub_eq_add_neg,
    ← integral_sub (integrable_sum_finset Finset.univ fun i _ ↦ hdq_Q i)
      (integrable_sum_finset Finset.univ fun i _ ↦ hdp_Q i)]
  congr 1; funext z; rw [hRHS z, Finset.sum_sub_distrib]

end Papers.arxiv_2308_02733

end
