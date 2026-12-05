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

public import Papers.arxiv_2308_02733.ExactMomentReduction
public import Papers.arxiv_2308_02733.ClosureBracketSpecializations
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# Vlasov-Poisson Collectivisation and Collective Hamiltonians ($\mathcal{H}_0, \mathcal{H}_1,
\mathcal{H}_2$)

Formalizes Section 5 (Eq. `509` and lines 512–568) of J. W. Burby, *"Variable-moment fluid
closures with Hamiltonian structure"* (`arXiv:2308.02733v1`): the kinetic energy observable
$\frac{1}{2m}|p|^2$, the physical Vlasov-Poisson Hamiltonian $\mathcal{H}(f)$ (Eq. `514`), its
pullbacks $\Gamma_{m_0}^* \mathcal{H}$ recovering the collective Hamiltonians
$\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$, domain-restricted and finite-rank variational
derivatives of $\mathcal{H}(f)$ and $\Gamma_{m_0}^* \mathcal{H}$, and the Vlasov-Poisson
collectivisation theorem (`gammaMomentMap_collectivisation_vlasovPoisson`). All theorems are proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».kineticEnergyFunc`,
  `Papers.«arxiv-2308.02733».vlasovPoissonSingleParticleHam`,
  `Papers.«arxiv-2308.02733».vlasovPoissonHamiltonian`: kinetic observable
  $\frac{1}{2m}|p|^2$, single-particle Hamiltonian $\frac{1}{2m}|p|^2 + e\,V(q)$, and the
  physical Vlasov-Poisson Hamiltonian $\mathcal{H}(f)$ on $C^*(P)$.
* `Papers.«arxiv-2308.02733».gammaMomentMap_pullback_vlasovPoisson_m0`,
  `Papers.«arxiv-2308.02733».gammaMomentMap_pullback_vlasovPoisson_m1`,
  `Papers.«arxiv-2308.02733».gammaMomentMap_pullback_vlasovPoisson_m2`: exact recovery of the
  collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$ by pulling $\mathcal{H}$
  back along $\Gamma_{m_0}$.
* `Papers.«arxiv-2308.02733».hasPhaseVariationalDerivOn_vlasovPoisson`,
  `Papers.«arxiv-2308.02733».hasPhaseVariationalDeriv_vlasovPoisson_finiteRank`,
  `Papers.«arxiv-2308.02733».hasClosureVariationalDerivOn_vlasovPoissonPullback`: variational
  derivatives of $\mathcal{H}$ and $\Gamma_{m_0}^*\mathcal{H}$.
* `Papers.«arxiv-2308.02733».gammaMomentMap_collectivisation_vlasovPoisson`,
  `Papers.«arxiv-2308.02733».gammaMomentMap_collectivisation_vlasovPoisson_weak`: collectivisation
  producing weak Vlasov-Poisson trajectories from collective Hamiltonian flows on $P_{m_0}$.

## Source correspondence

* Section 5 (`\label{sec:exact_reduction}`, lines 506–568): collectivisation (Eq. `509`), physical
  Vlasov-Poisson Hamiltonian $\mathcal{H}(f)$ (Eq. (12)), and collective Hamiltonians
  $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem configGrad_eq {N : ℕ} (ψ : ConfigSpace N → ℝ) (q : ConfigSpace N) (i : Fin N) :
    configGrad ψ q i = spatialPartial i ψ q := rfl

private theorem hamiltonianDensity0_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (q : ConfigSpace N) :
    hamiltonianDensity0 m e Vhat ψ n q =
      (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) * n q +
        (1 / 2) * e * Vhat n q * n q := rfl

private theorem hamiltonianDensity1_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ : VecField N)
    (q : ConfigSpace N) :
    hamiltonianDensity1 m e Vhat ψ n P₀ q =
      (1 / (2 * m * n q)) * (∑ i : Fin N, (P₀ i q - n q * spatialPartial i ψ q) ^ 2) -
        (1 / (2 * m * n q)) * (∑ i : Fin N, (P₀ i q) ^ 2) +
        (1 / 2) * e * Vhat n q * n q := rfl

private theorem hamiltonianDensity2_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ : VecField N)
    (S₀ : MatField N) (q : ConfigSpace N) :
    hamiltonianDensity2 m e Vhat ψ n P₀ S₀ q =
      (1 / (2 * m)) * (∑ i : Fin N, S₀ i i q) -
        m⁻¹ * (∑ i : Fin N, P₀ i q * spatialPartial i ψ q) +
        (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) * n q +
        (1 / 2) * e * Vhat n q * n q := rfl

private theorem sum_fin_two {N : ℕ} (f : (Fin 2 → Fin N) → ℝ) :
    (∑ idx : Fin 2 → Fin N, f idx) = ∑ i : Fin N, ∑ j : Fin N, f ![i, j] := by
  let e : Fin N × Fin N ≃ (Fin 2 → Fin N) :=
    ⟨fun p ↦ ![p.1, p.2], fun idx ↦ (idx 0, idx 1), fun _ ↦ rfl,
      fun idx ↦ funext fun a ↦ by fin_cases a <;> rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; rfl

private theorem sum_Icc_one_one (f : Finset.Icc 1 1 → ℝ) :
    (∑ k : Finset.Icc 1 1, f k) = f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ :=
  Fintype.sum_eq_single (⟨1, by simp⟩ : Finset.Icc 1 1) fun k hk ↦
    False.elim (hk (Subtype.ext (by have := Finset.mem_Icc.mp k.2; change k.1 = 1; omega)))

private theorem sum_Icc_one_two (f : Finset.Icc 1 2 → ℝ) :
    (∑ k : Finset.Icc 1 2, f k) =
      f ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ +
        f ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  let e : Fin 2 ≃ Finset.Icc 1 2 :=
    ⟨![⟨1, by simp⟩, ⟨2, by simp⟩], fun k ↦ if k.1 = 1 then 0 else 1,
      fun a ↦ by fin_cases a <;> rfl, fun k ↦ by
        ext; have hk := Finset.mem_Icc.mp k.2; by_cases h1 : k.1 = 1 <;> simp [h1]; omega⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private theorem two_mul_one_div_two_mul (m : ℝ) : 2 * (1 / (2 * m)) = m⁻¹ := by
  by_cases hm : m = 0 <;> [simp [hm]; field_simp [hm]]

private theorem half_mul_inv (m : ℝ) : (1 / 2 : ℝ) * m⁻¹ = 1 / (2 * m) := by
  by_cases hm : m = 0 <;> [simp [hm]; field_simp [hm]]

private theorem configFunc_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ConfigSpaceFunc N) (q : ConfigSpace N) :
    (∑ i ∈ s, f i) q = ∑ i ∈ s, f i q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) q + (∑ i ∈ s, f i) q = _
    rw [ih]

/-! ### Kinetic Energy Observable and Physical Vlasov-Poisson Hamiltonian -/

/-- Degree-2 smooth comoment $\frac{1}{2m} \delta^{ij} e_i \otimes e_j \in \mathcal{C}_2^2$. -/
def kineticComoment {N : ℕ} (m : ℝ) : SmoothComoment N 2 where
  val idx _ := if idx 0 = idx 1 then 1 / (2 * m) else 0
  isSymmetric σ idx := funext fun _ ↦ by
    have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by omega
      simp [Function.comp_apply, h0, h1]
    · have h0' : σ 0 = 1 := by omega
      have h1 : σ 1 = 0 := by omega
      simp only [Function.comp_apply, h0', h1, eq_comm]
  smooth _ := contDiff_const

@[simp] theorem kineticComoment_apply {N : ℕ} (m : ℝ) (idx : Fin 2 → Fin N)
    (q : ConfigSpace N) :
    kineticComoment m idx q = if idx 0 = idx 1 then 1 / (2 * m) else 0 := by rfl

/-- Single-particle kinetic energy observable $T(q, p) = \frac{1}{2m}|p|^2 \in C(P)$. -/
def kineticEnergyFunc {N : ℕ} (m : ℝ) : PhaseSpaceFunc N :=
  homogMomPoly (kineticComoment m)

@[simp] theorem kineticEnergyFunc_apply {N : ℕ} (m : ℝ) (z : PhaseSpace N) :
    kineticEnergyFunc m z = (1 / (2 * m)) * ∑ i : Fin N, (z.2 i) ^ 2 := by
  rw [kineticEnergyFunc, homogMomPoly_apply, sum_fin_two]
  have hinner (i : Fin N) :
      (∑ j : Fin N, (∏ a : Fin 2, z.2 (![i, j] a)) * kineticComoment m ![i, j] z.1) =
        (1 / (2 * m)) * (z.2 i) ^ 2 := by
    rw [Finset.sum_eq_single i
      (fun j _ hij ↦ by
        rw [kineticComoment_apply]
        split_ifs with h
        · exact absurd (by simpa using h) hij.symm
        · exact mul_zero _)
      (fun hi ↦ absurd (mem_univ i) hi),
      Fin.prod_univ_two, kineticComoment_apply]
    split_ifs with h
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · exact absurd rfl h
  simp_rw [hinner, ← Finset.mul_sum]

@[simp] theorem partialQ_kineticEnergyFunc {N : ℕ} (m : ℝ) (z : PhaseSpace N) (j : Fin N) :
    partialQ (kineticEnergyFunc m) z j = 0 := by
  rw [kineticEnergyFunc, partialQ_homogMomPoly]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hsp : spatialPartial j ((kineticComoment m).val idx) z.1 = 0 := by
    rw [spatialPartial_eq]
    change fderiv ℝ (fun _ : ConfigSpace N ↦
      if idx 0 = idx 1 then 1 / (2 * m) else 0) z.1 (Pi.single j 1) = 0
    simp
  rw [hsp, mul_zero]

@[simp] theorem partialP_kineticEnergyFunc {N : ℕ} (m : ℝ) (z : PhaseSpace N) (j : Fin N) :
    partialP (kineticEnergyFunc m) z j = m⁻¹ * z.2 j := by
  rw [kineticEnergyFunc, partialP_homogMomPoly_succ, homogMomPoly_apply,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm]
  have hterm (i : Fin N) :
      (∏ a : Fin 1, z.2 ((Equiv.funUnique (Fin 1) (Fin N)).symm i a)) *
          contractComomentFirst (kineticComoment m) j ((Equiv.funUnique (Fin 1) (Fin N)).symm i)
            z.1 =
        if j = i then (1 / (2 * m)) * z.2 j else 0 := by
    rw [Fintype.prod_unique, contractComomentFirst_apply, kineticComoment_apply]
    change z.2 i * (if j = i then 1 / (2 * m) else 0) = _
    split_ifs with h
    · subst h; ring
    · exact mul_zero _
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  push_cast; rw [← mul_assoc, two_mul_one_div_two_mul]

theorem lie_kineticEnergyFunc_pullbackConfig {N : ℕ} (m : ℝ) (σ : ConfigSpaceFunc N)
    (z : PhaseSpace N) :
    ⁅(kineticEnergyFunc m : PhaseSpaceFunc N), pullbackConfig σ⁆ z =
      -m⁻¹ * ∑ i : Fin N, z.2 i * spatialPartial i σ z.1 := by
  rw [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply]
  have hq : partialQ (kineticEnergyFunc m) z = 0 := funext fun j ↦ partialQ_kineticEnergyFunc m z j
  have hp : partialP (kineticEnergyFunc m) z = fun j ↦ m⁻¹ * z.2 j :=
    funext fun j ↦ partialP_kineticEnergyFunc m z j
  rw [hq, partialP_pullbackConfig, pairing_zero_left, zero_sub, hp, pairing_eq_sum,
    partialQ_pullbackConfig]
  simp_rw [configGrad_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Single-particle Vlasov-Poisson Hamiltonian $\frac{1}{2m}|p|^2 + e\,V(q) \in C(P)$. -/
def vlasovPoissonSingleParticleHam {N : ℕ} (m e : ℝ) (V : ConfigSpaceFunc N) :
    PhaseSpaceFunc N :=
  kineticEnergyFunc m + e • pullbackConfig V

theorem vlasovPoissonSingleParticleHam_def {N : ℕ} (m e : ℝ) (V : ConfigSpaceFunc N) :
    vlasovPoissonSingleParticleHam m e V = kineticEnergyFunc m + e • pullbackConfig V := by rfl

@[simp] theorem vlasovPoissonSingleParticleHam_apply {N : ℕ} (m e : ℝ)
    (V : ConfigSpaceFunc N) (z : PhaseSpace N) :
    vlasovPoissonSingleParticleHam m e V z =
      (1 / (2 * m)) * (∑ i : Fin N, (z.2 i) ^ 2) + e * V z.1 := by
  simp [vlasovPoissonSingleParticleHam_def]

/-- Physical Vlasov-Poisson Hamiltonian $\mathcal{H}(f) = \langle f, \frac{1}{2m}|p|^2 \rangle
+ \frac{1}{2} e \langle \pi_* f, \hat{V}(\pi_* f) \rangle$ (line 514) on the domain $D$ of $\hat{V}$
(returning `0` outside $D$). -/
def vlasovPoissonHamiltonian {N : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))}
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) : ℝ :=
  @dite ℝ (pushforwardConfigProj N f ∈ D) (Classical.propDecidable _)
    (fun hmem ↦ f (kineticEnergyFunc m) +
      (1 / 2) * e * (pushforwardConfigProj N f) (Vhat ⟨pushforwardConfigProj N f, hmem⟩))
    (fun _ ↦ 0)

@[simp] theorem vlasovPoissonHamiltonian_apply_of_mem {N : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))}
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N) {f : Module.Dual ℝ (PhaseSpaceFunc N)}
    (hmem : pushforwardConfigProj N f ∈ D) :
    vlasovPoissonHamiltonian m e Vhat f =
      f (kineticEnergyFunc m) +
        (1 / 2) * e * (pushforwardConfigProj N f) (Vhat ⟨pushforwardConfigProj N f, hmem⟩) := by
  classical
  rw [vlasovPoissonHamiltonian]
  split_ifs with h
  · rfl
  · exact absurd hmem h

private theorem vlasovPoissonHamiltonian_apply_eq {N : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))}
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N) {f : Module.Dual ℝ (PhaseSpaceFunc N)}
    {ν : Module.Dual ℝ (ConfigSpaceFunc N)} (hν : pushforwardConfigProj N f = ν)
    (hmem : ν ∈ D) :
    vlasovPoissonHamiltonian m e Vhat f =
      f (kineticEnergyFunc m) + (1 / 2) * e * ν (Vhat ⟨ν, hmem⟩) := by
  have hfmem : pushforwardConfigProj N f ∈ D := hν ▸ hmem
  rw [vlasovPoissonHamiltonian_apply_of_mem _ _ _ hfmem]
  subst hν; rfl

/-! ### Collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$ as Pullbacks Along
$\Gamma_{m_0}$ (Lines 521, 540, 564) -/

/-- Pullback of $\mathcal{H}$ along $\Gamma_0$ recovers $\int \mathcal{H}_0(\psi, n)\,dq$
(line 521). -/
theorem gammaMomentMap_pullback_vlasovPoisson_m0 {N : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (Vhat_fn : ScalarField N → ScalarField N) (ψ : ConfigSpaceFunc N) (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (hn_mem : scalarFieldToDual n_fun hn ∈ D)
    (hV_eq : ∀ q, Vhat_fn n_fun q = Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q)
    (μ : MomentDual N 1 0) :
    gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)
        (ψ, scalarFieldToDual n_fun hn, μ) =
      ∫ q : ConfigSpace N, hamiltonianDensity0 m e Vhat_fn ψ n_fun q := by
  have hμ0 : μ = 0 := by
    ext C; exact (congrArg μ (Subsingleton.elim C 0)).trans (map_zero μ)
  have hInt1 : Integrable (fun q : ConfigSpace N ↦
      n_fun q * kineticEnergyFunc m (q, -configGrad ψ q)) :=
    hn (ConfigSpaceFunc.ofContDiff _
      ((kineticEnergyFunc m).smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg)))
  have hInt2 : Integrable (fun q : ConfigSpace N ↦
      (1 / 2) * e * (n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q)) :=
    (hn (Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩)).const_mul _
  change vlasovPoissonHamiltonian m e Vhat (gammaMomentMap 0 ψ (scalarFieldToDual n_fun hn) μ) = _
  rw [vlasovPoissonHamiltonian_apply_eq m e Vhat
      (pushforwardConfigProj_gammaMomentMap ψ (scalarFieldToDual n_fun hn) μ) hn_mem,
    hμ0, gammaMomentMap_apply, LinearMap.zero_apply, add_zero, scalarFieldToDual_apply,
    scalarFieldToDual_apply]
  simp_rw [ConfigSpaceFunc.ofContDiff_apply]
  rw [← integral_const_mul, ← integral_add hInt1 hInt2]
  congr 1; funext q
  rw [hamiltonianDensity0_eq, hV_eq q]
  simp only [kineticEnergyFunc_apply, Pi.neg_apply, neg_sq, configGrad_eq]; ring

/-- Pullback of $\mathcal{H}$ along $\Gamma_1$ recovers $\int \mathcal{H}_1(\psi, n, \bm{P}_0)\,dq$
(line 540), assuming support compatibility $\bm{P}_0(q) = 0$ wherever $n(q) = 0$ (which holds for
compactly supported $n$ and $\bm{P}_0$ with $\mathrm{supp}\,\bm{P}_0 \subseteq \mathrm{supp}\,n$).
-/
theorem gammaMomentMap_pullback_vlasovPoisson_m1 {N : ℕ} (m e : ℝ) (hm : m ≠ 0)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (Vhat_fn : ScalarField N → ScalarField N) (ψ : ConfigSpaceFunc N) (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (hn_mem : scalarFieldToDual n_fun hn ∈ D)
    (hV_eq : ∀ q, Vhat_fn n_fun q = Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q) (P₀ : VecField N)
    (hP₀_supp : ∀ q, n_fun q = 0 → ∀ i, P₀ i q = 0)
    (hμ : ∀ (C : SmoothComomentVec N 1 1) (d : Finset.Icc 1 1),
      Integrable (tensorContraction (momentVec1 P₀ d).val (C d).val)) :
    gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)
        (ψ, scalarFieldToDual n_fun hn, momentVecToDual (momentVec1 P₀) hμ) =
      ∫ q : ConfigSpace N, hamiltonianDensity1 m e Vhat_fn ψ n_fun P₀ q := by
  have hInt_n : Integrable (fun q : ConfigSpace N ↦
      n_fun q * kineticEnergyFunc m (q, -configGrad ψ q)) :=
    hn (ConfigSpaceFunc.ofContDiff _
      ((kineticEnergyFunc m).smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg)))
  have hInt_p : Integrable (fun q : ConfigSpace N ↦
      ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
        (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
        (fun jdx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) jdx (q', -configGrad ψ q')) q) :=
    integrable_inv_fac_contraction ψ (kineticEnergyFunc m) (momentVec1 P₀) hμ
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  have hInt_v : Integrable (fun q : ConfigSpace N ↦
      (1 / 2) * e * (n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q)) :=
    (hn (Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩)).const_mul _
  have hInt_np : Integrable (fun q : ConfigSpace N ↦
      n_fun q * kineticEnergyFunc m (q, -configGrad ψ q) +
        ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
          (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
          (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
            (q', -configGrad ψ q')) q) := hInt_n.add hInt_p
  change vlasovPoissonHamiltonian m e Vhat
    (gammaMomentMap 1 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec1 P₀) hμ)) = _
  rw [vlasovPoissonHamiltonian_apply_eq m e Vhat
      (pushforwardConfigProj_gammaMomentMap ψ (scalarFieldToDual n_fun hn) _) hn_mem,
    gammaMomentMap_smooth_apply, sum_Icc_one_one, scalarFieldToDual_apply]
  dsimp only
  have hsum : ((∫ q : ConfigSpace N, n_fun q * kineticEnergyFunc m (q, -configGrad ψ q)) +
      ((1 : ℕ).factorial : ℝ)⁻¹ * (∫ q : ConfigSpace N, tensorContraction
        (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
        (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
          (q', -configGrad ψ q')) q)) +
      (1 / 2) * e * (∫ q : ConfigSpace N, n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q) =
      ∫ q : ConfigSpace N,
        (n_fun q * kineticEnergyFunc m (q, -configGrad ψ q) +
          ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
            (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
            (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
              (q', -configGrad ψ q')) q) +
          (1 / 2) * e * (n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q) := by
    rw [integral_add hInt_np hInt_v, integral_add hInt_n hInt_p,
      integral_const_mul, integral_const_mul]
  rw [hsum]
  congr 1; funext q
  have hP_sum :
      (∑ i : Fin N, (momentVec1 P₀ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val
          ((Equiv.funUnique (Fin 1) (Fin N)).symm i) q *
        momIteratedPartial 1 (kineticEnergyFunc m) ((Equiv.funUnique (Fin 1) (Fin N)).symm i)
          (q, -configGrad ψ q)) =
        -m⁻¹ * ∑ i : Fin N, P₀ i q * spatialPartial i ψ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [momentVec1_val, momIteratedPartial_succ, momIteratedPartial_zero,
      partialP_kineticEnergyFunc]
    change P₀ i q * (m⁻¹ * (-spatialPartial i ψ q)) = _
    ring
  rw [tensorContraction_eq, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hP_sum, kineticEnergyFunc_apply]
  by_cases hnq : n_fun q = 0
  · have hP0 : ∀ i, P₀ i q = 0 := hP₀_supp q hnq
    simp [hamiltonianDensity1_eq, hnq, hP0]
  · rw [hamiltonianDensity1_eq_simplified m e hm Vhat_fn ψ n_fun P₀ q hnq, hV_eq q]
    simp only [Pi.neg_apply, neg_sq, configGrad_eq]; ring

/-- Pullback of $\mathcal{H}$ along $\Gamma_2$ recovers
$\int \mathcal{H}_2(\psi, n, \bm{P}_0, \mathbb{S}_0)\,dq$ (line 564). -/
theorem gammaMomentMap_pullback_vlasovPoisson_m2 {N : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (Vhat_fn : ScalarField N → ScalarField N) (ψ : ConfigSpaceFunc N) (n_fun : ScalarField N)
    (hn : ∀ g : ConfigSpaceFunc N, Integrable (fun q : ConfigSpace N ↦ n_fun q * g q))
    (hn_mem : scalarFieldToDual n_fun hn ∈ D)
    (hV_eq : ∀ q, Vhat_fn n_fun q = Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q)
    (P₀ : VecField N) (S₀ : MatField N) (hS : IsSymmetricMat S₀)
    (hμ : ∀ (C : SmoothComomentVec N 1 2) (d : Finset.Icc 1 2),
      Integrable (tensorContraction (momentVec2 P₀ S₀ hS d).val (C d).val)) :
    gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)
        (ψ, scalarFieldToDual n_fun hn, momentVecToDual (momentVec2 P₀ S₀ hS) hμ) =
      ∫ q : ConfigSpace N, hamiltonianDensity2 m e Vhat_fn ψ n_fun P₀ S₀ q := by
  have hInt_n : Integrable (fun q : ConfigSpace N ↦
      n_fun q * kineticEnergyFunc m (q, -configGrad ψ q)) :=
    hn (ConfigSpaceFunc.ofContDiff _
      ((kineticEnergyFunc m).smooth.comp (contDiff_id.prodMk ψ.contDiff_configGrad.neg)))
  have hInt_1 : Integrable (fun q : ConfigSpace N ↦
      ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
        (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun jdx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) jdx (q', -configGrad ψ q')) q) :=
    integrable_inv_fac_contraction ψ (kineticEnergyFunc m) (momentVec2 P₀ S₀ hS) hμ
      ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hInt_2 : Integrable (fun q : ConfigSpace N ↦
      ((2 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
        (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun jdx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) jdx (q', -configGrad ψ q')) q) :=
    integrable_inv_fac_contraction ψ (kineticEnergyFunc m) (momentVec2 P₀ S₀ hS) hμ
      ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hInt_v : Integrable (fun q : ConfigSpace N ↦
      (1 / 2) * e * (n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q)) :=
    (hn (Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩)).const_mul _
  have hInt_12 : Integrable (fun q : ConfigSpace N ↦
      ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
        (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
          (q', -configGrad ψ q')) q +
      ((2 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
        (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun idx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) idx
          (q', -configGrad ψ q')) q) := hInt_1.add hInt_2
  have hInt_n12 : Integrable (fun q : ConfigSpace N ↦
      n_fun q * kineticEnergyFunc m (q, -configGrad ψ q) +
        (((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
          (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
          (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
            (q', -configGrad ψ q')) q +
        ((2 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
          (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
          (fun idx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) idx
            (q', -configGrad ψ q')) q)) := hInt_n.add hInt_12
  change vlasovPoissonHamiltonian m e Vhat
    (gammaMomentMap 2 ψ (scalarFieldToDual n_fun hn) (momentVecToDual (momentVec2 P₀ S₀ hS) hμ)) = _
  rw [vlasovPoissonHamiltonian_apply_eq m e Vhat
      (pushforwardConfigProj_gammaMomentMap ψ (scalarFieldToDual n_fun hn) _) hn_mem,
    gammaMomentMap_smooth_apply, sum_Icc_one_two, scalarFieldToDual_apply]
  dsimp only
  have hsum : ((∫ q : ConfigSpace N, n_fun q * kineticEnergyFunc m (q, -configGrad ψ q)) +
      (((1 : ℕ).factorial : ℝ)⁻¹ * (∫ q : ConfigSpace N, tensorContraction
        (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
          (q', -configGrad ψ q')) q) +
      ((2 : ℕ).factorial : ℝ)⁻¹ * (∫ q : ConfigSpace N, tensorContraction
        (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
        (fun idx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) idx
          (q', -configGrad ψ q')) q))) +
      (1 / 2) * e * (∫ q : ConfigSpace N, n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q) =
      ∫ q : ConfigSpace N,
        (n_fun q * kineticEnergyFunc m (q, -configGrad ψ q) +
          (((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
            (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
            (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx
              (q', -configGrad ψ q')) q +
          ((2 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
            (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
            (fun idx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) idx
              (q', -configGrad ψ q')) q)) +
          (1 / 2) * e * (n_fun q * Vhat ⟨scalarFieldToDual n_fun hn, hn_mem⟩ q) := by
    rw [integral_add hInt_n12 hInt_v, integral_add hInt_n hInt_12, integral_add hInt_1 hInt_2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsum]
  congr 1; funext q
  have hp2 (idx : Fin 2 → Fin N) (q' : ConfigSpace N) :
      momIteratedPartial 2 (kineticEnergyFunc m) idx (q', -configGrad ψ q') =
        if idx 0 = idx 1 then m⁻¹ else 0 := by
    rw [momIteratedPartial_succ, momIteratedPartial_succ, momIteratedPartial_zero]
    have hfun : (fun w : PhaseSpace N ↦ partialP (kineticEnergyFunc m) w (idx 0)) =
        fun w ↦ m⁻¹ * w.2 (idx 0) := funext fun w ↦ partialP_kineticEnergyFunc m w (idx 0)
    rw [hfun, partialP_eq]
    let L : PhaseSpace N →L[ℝ] ℝ :=
      m⁻¹ • (ContinuousLinearMap.proj (idx 0)).comp (ContinuousLinearMap.snd ℝ _ _)
    change fderiv ℝ L (q', -configGrad ψ q') (0, Pi.single (idx 1) 1) = _
    rw [L.fderiv]; simp [L, Pi.single_apply]
  have hT1 : ((1 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
      (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
      (fun idx q' ↦ momIteratedPartial 1 (kineticEnergyFunc m) idx (q', -configGrad ψ q')) q =
      -m⁻¹ * ∑ i : Fin N, P₀ i q * spatialPartial i ψ q := by
    rw [tensorContraction_eq, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm,
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [momentVec2_one_val, momIteratedPartial_succ, momIteratedPartial_zero,
      partialP_kineticEnergyFunc]
    change P₀ i q * (m⁻¹ * (-spatialPartial i ψ q)) = _
    ring
  have hT2 : ((2 : ℕ).factorial : ℝ)⁻¹ * tensorContraction
      (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val
      (fun idx q' ↦ momIteratedPartial 2 (kineticEnergyFunc m) idx (q', -configGrad ψ q')) q =
      (1 / (2 * m)) * ∑ i : Fin N, S₀ i i q := by
    rw [tensorContraction_eq, sum_fin_two, Nat.factorial_two, Nat.cast_two]
    have hinner (i : Fin N) :
        (∑ j : Fin N,
          (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val ![i, j] q *
            momIteratedPartial 2 (kineticEnergyFunc m) ![i, j] (q, -configGrad ψ q)) =
          S₀ i i q * m⁻¹ := by
      rw [Finset.sum_eq_single i
        (fun j _ hij ↦ by
          rw [hp2, momentVec2_two_val]
          split_ifs with h
          · exact absurd (by simpa using h) hij.symm
          · exact mul_zero _)
        (fun hi ↦ absurd (mem_univ i) hi),
        hp2, momentVec2_two_val]
      split_ifs with h
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact absurd rfl h
    simp_rw [hinner, ← Finset.sum_mul]; rw [← half_mul_inv m, one_div]; ring
  rw [hT1, hT2, kineticEnergyFunc_apply, hamiltonianDensity2_eq, hV_eq q]
  simp only [Pi.neg_apply, neg_sq, configGrad_eq]; ring

/-! ### Variational Derivatives of $\mathcal{H}(f)$ and $\Gamma_{m_0}^* \mathcal{H}$ -/

/-- When the configuration-space density projection $\pi_*$ factors through a normed space $E$
with bounded symmetric pairing $B(x, y) = \langle \iota x, \hat{V}(\iota y)\rangle$,
$\mathcal{H}(f)$ has domain-restricted variational derivative $\delta\mathcal{H}/\delta f =
\frac{1}{2m}|p|^2 + e\,\pi^*\hat{V}(\pi_* f)$ along `ι`. -/
theorem hasPhaseVariationalDerivOn_vlasovPoisson {N : ℕ} (m e : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : E →ₗ[ℝ] Module.Dual ℝ (ConfigSpaceFunc N))
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))} (hι_mem : ∀ x : E, ι x ∈ D)
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (hV_sym : ∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x y : E, B x y = ι x (Vhat ⟨ι y, hι_mem y⟩))
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) (x₀ : E)
    (hx₀ : pushforwardConfigProj N f = ι x₀) :
    HasPhaseVariationalDerivOn ι (vlasovPoissonHamiltonian m e Vhat) f
      (vlasovPoissonSingleParticleHam m e (Vhat ⟨ι x₀, hι_mem x₀⟩)) := by
  rw [hasPhaseVariationalDerivOn_iff]
  intro γ hγ0 γ' hγ' νE νE' hproj hνE
  have hfun : (fun t : ℝ ↦ vlasovPoissonHamiltonian m e Vhat (γ t)) =
      fun t ↦ γ t (kineticEnergyFunc m) + (1 / 2) * e * B (νE t) (νE t) := funext fun t ↦ by
    rw [vlasovPoissonHamiltonian_apply_eq m e Vhat (hproj t) (hι_mem (νE t)), hB (νE t) (νE t)]
  have hB_diag : HasDerivAt (fun t : ℝ ↦ B (νE t) (νE t)) (2 * B (νE 0) νE') 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ B (νE t)) (B νE') 0 :=
      (B.hasFDerivAt.comp_hasDerivAt 0 hνE).congr_deriv rfl
    refine (h1.clm_apply hνE).congr_deriv ?_
    have hsym : B νE' (νE 0) = B (νE 0) νE' := by
      rw [hB, hB]; exact hV_sym ⟨ι νE', hι_mem νE'⟩ ⟨ι (νE 0), hι_mem (νE 0)⟩
    rw [hsym]; ring
  have hB_eval : B (νE 0) νE' = γ' (pullbackConfig (Vhat ⟨ι x₀, hι_mem x₀⟩)) := by
    have hL : HasDerivAt (fun t : ℝ ↦ B (νE 0) (νE t)) (B (νE 0) νE') 0 :=
      ((B (νE 0)).hasFDerivAt.comp_hasDerivAt 0 hνE).congr_deriv rfl
    have h0_eq : ι (νE 0) = ι x₀ := by rw [← hproj 0, hγ0, hx₀]
    have hR_eq : (fun t : ℝ ↦ B (νE 0) (νE t)) =
        fun t ↦ γ t (pullbackConfig (Vhat ⟨ι x₀, hι_mem x₀⟩)) := funext fun t ↦ by
      rw [hB (νE 0) (νE t), hV_sym ⟨ι (νE 0), hι_mem (νE 0)⟩ ⟨ι (νE t), hι_mem (νE t)⟩,
        show (⟨ι (νE 0), hι_mem (νE 0)⟩ : D) = ⟨ι x₀, hι_mem x₀⟩ from Subtype.ext h0_eq]
      change (ι (νE t)) (Vhat ⟨ι x₀, hι_mem x₀⟩) = _
      rw [← hproj t, pushforwardConfigProj_apply]
    exact hL.unique (hR_eq ▸ hγ' _)
  rw [hfun]
  refine ((hγ' (kineticEnergyFunc m)).add (hB_diag.const_mul ((1 / 2) * e))).congr_deriv ?_
  rw [hB_eval, vlasovPoissonSingleParticleHam, map_add, map_smul, smul_eq_mul]; ring

/-- When `Vhat` is defined on all of $C^*(Q)$ (`D = ⊤`) and has finite rank, $\mathcal{H}(f)$
satisfies the unrestricted variational derivative predicate `HasPhaseVariationalDeriv`. -/
theorem hasPhaseVariationalDeriv_vlasovPoisson_finiteRank {N : ℕ} (m e : ℝ)
    (Vhat : (⊤ : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))) →ₗ[ℝ] ConfigSpaceFunc N)
    [FiniteDimensional ℝ (LinearMap.range Vhat)]
    (hV_sym : ∀ x y : (⊤ : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))),
      x.1 (Vhat y) = y.1 (Vhat x))
    (f : Module.Dual ℝ (PhaseSpaceFunc N)) :
    HasPhaseVariationalDeriv (vlasovPoissonHamiltonian m e Vhat) f
      (vlasovPoissonSingleParticleHam m e
        (Vhat ⟨pushforwardConfigProj N f, Submodule.mem_top⟩)) := by
  classical
  let R := LinearMap.range Vhat
  let ev (q : ConfigSpace N) : R →ₗ[ℝ] ℝ :=
    { toFun := fun r ↦ r.1 q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : (⨅ q : ConfigSpace N, LinearMap.ker (ev q)) = ⊥ := by
    rw [eq_bot_iff]; rintro r hr
    rw [Submodule.mem_bot]; apply Subtype.ext; ext q
    exact (Submodule.mem_iInf _).mp hr q
  let b := Module.finBasis ℝ R
  have hcoord (i : Fin (Module.finrank ℝ R)) : b.coord i ∈ Submodule.span ℝ (Set.range ev) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker (hker ▸ bot_le)
  have hc (i : Fin (Module.finrank ℝ R)) : ∃ c : ConfigSpace N →₀ ℝ,
      b.coord i = ∑ q ∈ c.support, c q • ev q := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hcoord i)
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  let w (i : Fin (Module.finrank ℝ R)) : ConfigSpaceFunc N :=
    ∑ q ∈ (c i).support, (c i q) • Vhat ⟨diracConfigDual q, Submodule.mem_top⟩
  have hV_expand (ν : Module.Dual ℝ (ConfigSpaceFunc N)) :
      Vhat ⟨ν, Submodule.mem_top⟩ =
        ∑ i : Fin (Module.finrank ℝ R), (ν (w i)) • (b i).1 := by
    have hR := b.sum_repr ⟨Vhat ⟨ν, Submodule.mem_top⟩, LinearMap.mem_range_self Vhat _⟩
    have hcoeff (i : Fin (Module.finrank ℝ R)) : b.repr ⟨Vhat ⟨ν, Submodule.mem_top⟩,
        LinearMap.mem_range_self Vhat _⟩ i = ν (w i) := by
      change b.coord i ⟨Vhat ⟨ν, Submodule.mem_top⟩, _⟩ = _
      rw [hc i]; simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, w, map_sum, map_smul]
      refine Finset.sum_congr rfl fun q _ ↦ congrArg (c i q * ·) ?_
      simpa [ev, diracConfigDual_apply] using
        (hV_sym ⟨diracConfigDual q, Submodule.mem_top⟩ ⟨ν, Submodule.mem_top⟩)
    have h1 := congrArg (fun r : R ↦ (r : ConfigSpaceFunc N)) hR
    simpa [hcoeff, b.sum_repr] using h1.symm
  have hquad (g : Module.Dual ℝ (PhaseSpaceFunc N)) :
      (pushforwardConfigProj N g) (Vhat ⟨pushforwardConfigProj N g, Submodule.mem_top⟩) =
        ∑ i : Fin (Module.finrank ℝ R),
          g (pullbackConfig (w i)) * g (pullbackConfig (b i).1) := by
    rw [hV_expand (pushforwardConfigProj N g), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, pushforwardConfigProj_apply, pushforwardConfigProj_apply]
  rw [hasPhaseVariationalDeriv_iff]
  intro γ hγ0 γ' hγ'
  have hfun : (fun t : ℝ ↦ vlasovPoissonHamiltonian m e Vhat (γ t)) = fun t ↦
      γ t (kineticEnergyFunc m) + (1 / 2) * e *
        ∑ i : Fin (Module.finrank ℝ R),
          γ t (pullbackConfig (w i)) * γ t (pullbackConfig (b i).1) :=
    funext fun t ↦ by
      rw [vlasovPoissonHamiltonian_apply_of_mem _ _ _ Submodule.mem_top, hquad (γ t)]
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦
      ∑ i : Fin (Module.finrank ℝ R),
        γ t (pullbackConfig (w i)) * γ t (pullbackConfig (b i).1))
      (∑ i : Fin (Module.finrank ℝ R),
        (γ' (pullbackConfig (w i)) * γ 0 (pullbackConfig (b i).1) +
        γ 0 (pullbackConfig (w i)) * γ' (pullbackConfig (b i).1))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hγ' _).mul (hγ' _)
  have h1 : (∑ i : Fin (Module.finrank ℝ R),
        γ 0 (pullbackConfig (w i)) * γ' (pullbackConfig (b i).1)) =
      γ' (pullbackConfig (Vhat ⟨pushforwardConfigProj N f, Submodule.mem_top⟩)) := by
    rw [hγ0, hV_expand (pushforwardConfigProj N f), show pullbackConfig (∑ i :
        Fin (Module.finrank ℝ R), (pushforwardConfigProj N f (w i)) • (b i).1) =
        ∑ i : Fin (Module.finrank ℝ R),
          (pushforwardConfigProj N f (w i)) • pullbackConfig (b i).1 from by
      ext z
      rw [pullbackConfig_apply, configFunc_sum_apply, phaseSpaceFunc_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (pushforwardConfigProj N f (w i)) * (b i).1 z.1 = _
      rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, pushforwardConfigProj_apply]
  have h2 : (∑ i : Fin (Module.finrank ℝ R),
        γ' (pullbackConfig (w i)) * γ 0 (pullbackConfig (b i).1)) =
      γ' (pullbackConfig (Vhat ⟨pushforwardConfigProj N f, Submodule.mem_top⟩)) := by
    have hA : (∑ i : Fin (Module.finrank ℝ R),
          γ' (pullbackConfig (w i)) * γ 0 (pullbackConfig (b i).1)) =
        (pushforwardConfigProj N f) (Vhat ⟨pushforwardConfigProj N γ', Submodule.mem_top⟩) := by
      rw [hγ0, hV_expand (pushforwardConfigProj N γ'), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, pushforwardConfigProj_apply, pushforwardConfigProj_apply,
        mul_comm]
    rw [hA, hV_sym ⟨pushforwardConfigProj N f, Submodule.mem_top⟩
      ⟨pushforwardConfigProj N γ', Submodule.mem_top⟩, pushforwardConfigProj_apply]
  rw [hfun]
  refine ((hγ' (kineticEnergyFunc m)).add (hsum_deriv.const_mul ((1 / 2) * e))).congr_deriv ?_
  rw [Finset.sum_add_distrib, h1, h2, vlasovPoissonSingleParticleHam, map_add, map_smul,
    smul_eq_mul]; ring

/-- Directly computes the variational derivative of $\Gamma_{m_0}^* \mathcal{H}$ on $D$ for **any**
subspace $D \subseteq C^*(Q)$ and **any** symmetric linear operator $\hat{V} : D \to C(Q)$
(requiring neither finite rank of $\hat{V}$ nor `HasTauShiftDeriv`). -/
theorem hasClosureVariationalDerivOn_vlasovPoissonPullback {N m₀ : ℕ} (m e : ℝ)
    {D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N))}
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N)
    (hV_sym : ∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x))
    (ψ : ConfigSpaceFunc N) (n : Module.Dual ℝ (ConfigSpaceFunc N)) (hn : n ∈ D)
    (μ : MomentDual N 1 m₀) :
    let h := vlasovPoissonSingleParticleHam m e (Vhat ⟨n, hn⟩)
    HasClosureVariationalDerivOn D
      (gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)) (ψ, n, μ)
      (swDerivPsi ψ n (piDualMap m₀ μ) h) (swDerivN ψ h)
      (momTaylorExtract m₀ (swDerivS ψ h)) := by
  rw [hasClosureVariationalDerivOn_iff]
  intro δψ δn hδn δμ
  have hfun : (fun t : ℝ ↦ gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)
      ((ψ, n, μ) + t • (δψ, δn, δμ))) = fun t ↦
      gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ) (kineticEnergyFunc m) +
        (1 / 2) * e * (n (Vhat ⟨n, hn⟩) + t * (2 * δn (Vhat ⟨n, hn⟩)) +
          t ^ 2 * δn (Vhat ⟨δn, hδn⟩)) := funext fun t ↦ by
    change vlasovPoissonHamiltonian m e Vhat
        (gammaMomentMap m₀ (ψ + t • δψ) (n + t • δn) (μ + t • δμ)) = _
    rw [vlasovPoissonHamiltonian_apply_eq m e Vhat
      (pushforwardConfigProj_gammaMomentMap (ψ + t • δψ) (n + t • δn) (μ + t • δμ))
      (D.add_mem hn (D.smul_mem t hδn))]
    congr 1; congr 1
    have hV_lin : Vhat ⟨n + t • δn, D.add_mem hn (D.smul_mem t hδn)⟩ =
        Vhat ⟨n, hn⟩ + t • Vhat ⟨δn, hδn⟩ := by
      rw [show (⟨n + t • δn, D.add_mem hn (D.smul_mem t hδn)⟩ : D) =
        ⟨n, hn⟩ + t • ⟨δn, hδn⟩ from rfl, map_add, map_smul]
    rw [hV_lin]
    have hsym' : n (Vhat ⟨δn, hδn⟩) = δn (Vhat ⟨n, hn⟩) := hV_sym ⟨n, hn⟩ ⟨δn, hδn⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
    rw [hsym']; ring
  have hd_kin := hasDerivAt_gammaMomentMap_homogMomPoly (kineticComoment m) ψ δψ n δn μ δμ
  have hd_pot : HasDerivAt (fun t : ℝ ↦ (1 / 2) * e * (n (Vhat ⟨n, hn⟩) +
      t * (2 * δn (Vhat ⟨n, hn⟩)) + t ^ 2 * δn (Vhat ⟨δn, hδn⟩)))
      (e * δn (Vhat ⟨n, hn⟩)) 0 := by
    have hpow2 := hasDerivAt_pow 2 (0 : ℝ)
    have h1 := ((hasDerivAt_const 0 (n (Vhat ⟨n, hn⟩))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * δn (Vhat ⟨n, hn⟩)))).add
      (hpow2.mul_const (δn (Vhat ⟨δn, hδn⟩)))
    refine (h1.const_mul ((1 / 2) * e)).congr_deriv ?_; simp; ring
  have hpsi_pot : swDerivPsi ψ n (piDualMap m₀ μ) (e • pullbackConfig (Vhat ⟨n, hn⟩)) δψ = 0 := by
    rw [swDerivPsi_apply, show (e • pullbackConfig (Vhat ⟨n, hn⟩) : PhaseSpaceFunc N) =
        pullbackConfig (e • Vhat ⟨n, hn⟩) from by ext z; rfl,
      show ⁅pullbackConfig (e • Vhat ⟨n, hn⟩), pullbackConfig δψ⁆ = 0 from by
        ext z; simp [PhaseSpaceFunc.lie_apply, canonicalPoissonBracket_apply], map_zero]
  have hn_pot : swDerivN ψ (e • pullbackConfig (Vhat ⟨n, hn⟩)) = e • Vhat ⟨n, hn⟩ := by
    ext q; simp
  have hs_pot : swDerivS ψ (e • pullbackConfig (Vhat ⟨n, hn⟩)) = 0 := by
    ext z; simp [swDerivS_def, tauShift_apply]
  have hadd : (kineticEnergyFunc m + e • pullbackConfig (Vhat ⟨n, hn⟩)).compDiffeo (tauShift ψ) =
      (kineticEnergyFunc m).compDiffeo (tauShift ψ) +
        (e • pullbackConfig (Vhat ⟨n, hn⟩)).compDiffeo (tauShift ψ) := by ext z; rfl
  let h := vlasovPoissonSingleParticleHam m e (Vhat ⟨n, hn⟩)
  have hpsi_tot : swDerivPsi ψ n (piDualMap m₀ μ) h δψ =
      swDerivPsi ψ n (piDualMap m₀ μ) (kineticEnergyFunc m) δψ := by
    dsimp only [h]
    rw [vlasovPoissonSingleParticleHam_def, swDerivPsi_apply, add_lie, map_add,
      ← swDerivPsi_apply, ← swDerivPsi_apply, hpsi_pot, add_zero]
  have hn_tot : δn (swDerivN ψ h) = δn (swDerivN ψ (kineticEnergyFunc m)) + e * δn (Vhat ⟨n, hn⟩) :=
    by
    change δn (swDerivN ψ (kineticEnergyFunc m + e • pullbackConfig (Vhat ⟨n, hn⟩))) = _
    rw [swDerivN_def, hadd, map_add, ← swDerivN_def, ← swDerivN_def, hn_pot, map_add, map_smul,
      smul_eq_mul]
  have hs_tot : δμ (momTaylorExtract m₀ (swDerivS ψ h)) =
      δμ (momTaylorExtract m₀ (swDerivS ψ (kineticEnergyFunc m))) := by
    change δμ (momTaylorExtract m₀
        (swDerivS ψ (kineticEnergyFunc m + e • pullbackConfig (Vhat ⟨n, hn⟩)))) = _
    rw [swDerivS_def, hadd, map_add, ← swDerivS_def, ← swDerivS_def, hs_pot, add_zero]
  rw [hfun]; refine (hd_kin.add hd_pot).congr_deriv ?_
  change _ = swDerivPsi ψ n (piDualMap m₀ μ) h δψ + δn (swDerivN ψ h) +
    δμ (momTaylorExtract m₀ (swDerivS ψ h))
  rw [hpsi_tot, hn_tot, hs_tot,
    show kineticEnergyFunc m = homogMomPoly (kineticComoment m) from rfl]; ring

/-! ### Vlasov-Poisson Collectivisation (Eq. 509, Lines 512–517) -/

/-- **Vlasov-Poisson Collectivisation (Eq. 509 / Lines 512–517)**: If $(\psi(t), n(t), \bm{\mu}(t))$
evolves along the closure Hamiltonian system generated by $\mathcal{H}_{m_0} =
\Gamma_{m_0}^* \mathcal{H}$ on $P_{m_0}$ (with variational derivative on a point-separating subspace
$D \subseteq C^*(Q)$), then $f(t) = \Gamma_{m_0}(\psi(t), n(t), \bm{\mu}(t))$ satisfies
$\frac{d}{dt} Q(f(t)) = \{Q, \mathcal{H}\}_{C^*(P)}(f(t)) = \{q, h_{\mathrm{VP}}\}_{C^*(P)}(f(t))$
with single-particle Vlasov-Poisson Hamiltonian
$h_{\mathrm{VP}} = \frac{1}{2m}|p|^2 + e\,\pi^*\hat{V}(n(t))$ (without requiring $\hat{V}$ to
have finite rank). -/
theorem gammaMomentMap_collectivisation_vlasovPoisson {N m₀ : ℕ} (m e : ℝ)
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (hD_sep : ∀ σ : ConfigSpaceFunc N, (∀ δn ∈ D, δn σ = 0) → σ = 0)
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N) (hV_sym : ∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x))
    (Q : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ) (lam : ℝ → ClosurePhaseSpaceDual N m₀) (t : ℝ)
    (hn : (lam t).2.1 ∈ D) (q : PhaseSpaceFunc N)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 m₀)
    (hQ : HasPhaseVariationalDeriv Q (gammaMomentMap m₀ (lam t).1 (lam t).2.1 (lam t).2.2) q)
    (hτ : HasTauShiftDeriv N (lam t).1 (lam t).2.1 (piDualMap m₀ (lam t).2.2))
    (hQ_pb : HasClosureCoordDerivOn D (gammaMomentPullback Q) (lam t) dψ₁ dn₁ dμ₁)
    (hH_pb : HasClosureCoordDerivOn D
      (gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)) (lam t) dψ₂ dn₂ dμ₂)
    (hFlow : HasDerivAt (fun s ↦ gammaMomentPullback Q (lam s))
      (closurePoissonBracketDual (lam t).2.2 dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂) t) :
    HasDerivAt (fun s ↦ Q (gammaMomentMap m₀ (lam s).1 (lam s).2.1 (lam s).2.2))
      (phaseLiePoissonBracket (gammaMomentMap m₀ (lam t).1 (lam t).2.1 (lam t).2.2) q
        (vlasovPoissonSingleParticleHam m e (Vhat ⟨(lam t).2.1, hn⟩))) t := by
  let ψ := (lam t).1; let n := (lam t).2.1; let μ := (lam t).2.2
  let h := vlasovPoissonSingleParticleHam m e (Vhat ⟨n, hn⟩)
  have hQ_var : HasClosureCoordDerivOn D (gammaMomentPullback Q) (ψ, n, μ)
      (swDerivPsi ψ n (piDualMap m₀ μ) q) (swDerivN ψ q) (momTaylorExtract m₀ (swDerivS ψ q)) :=
    (hasClosureCoordDeriv_gammaPullback Q ψ n μ q hQ hτ).toOn D
  have hH_var : HasClosureCoordDerivOn D
      (gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)) (ψ, n, μ)
      (swDerivPsi ψ n (piDualMap m₀ μ) h) (swDerivN ψ h)
      (momTaylorExtract m₀ (swDerivS ψ h)) :=
    (hasClosureVariationalDerivOn_vlasovPoissonPullback m e Vhat hV_sym ψ n hn μ).toCoordDerivOn
  have hbr := closurePoissonBracketDual_eq_of_coordDerivOn D hD_sep
    (gammaMomentPullback Q) (gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat))
    ψ n μ dψ₁ dψ₂ _ _ dn₁ dn₂ _ _ dμ₁ dμ₂ _ _ hQ_pb hQ_var hH_pb hH_var
  rwa [hbr, theorem3_gammaMomentMap_poisson_bracket_eq] at hFlow

/-- Weak Vlasov-Poisson test-observable specialization of
`gammaMomentMap_collectivisation_vlasovPoisson` (Eq. 509): for any test observable $q \in C(P)$,
$\frac{d}{dt} \langle \Gamma_{m_0}(\lambda(t)), q \rangle =
\langle \Gamma_{m_0}(\lambda(t)), \{q, \frac{1}{2m}|p|^2 + e\,\pi^*\hat{V}(n(t))\} \rangle$. -/
theorem gammaMomentMap_collectivisation_vlasovPoisson_weak {N m₀ : ℕ} (m e : ℝ)
    (D : Submodule ℝ (Module.Dual ℝ (ConfigSpaceFunc N)))
    (hD_sep : ∀ σ : ConfigSpaceFunc N, (∀ δn ∈ D, δn σ = 0) → σ = 0)
    (Vhat : D →ₗ[ℝ] ConfigSpaceFunc N) (hV_sym : ∀ x y : D, x.1 (Vhat y) = y.1 (Vhat x))
    (lam : ℝ → ClosurePhaseSpaceDual N m₀) (t : ℝ) (hn : (lam t).2.1 ∈ D)
    (q : PhaseSpaceFunc N)
    (dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₂ : ConfigSpaceFunc N)
    (dμ₂ : SmoothComomentVec N 1 m₀)
    (hτ : HasTauShiftDeriv N (lam t).1 (lam t).2.1 (piDualMap m₀ (lam t).2.2))
    (hH_pb : HasClosureCoordDerivOn D
      (gammaMomentPullback (vlasovPoissonHamiltonian m e Vhat)) (lam t) dψ₂ dn₂ dμ₂)
    (hFlow : HasDerivAt (fun s ↦ gammaMomentMap m₀ (lam s).1 (lam s).2.1 (lam s).2.2 q)
      (closurePoissonBracketDual (lam t).2.2
        (swDerivPsi (lam t).1 (lam t).2.1 (piDualMap m₀ (lam t).2.2) q) dψ₂
        (swDerivN (lam t).1 q) dn₂
        (momTaylorExtract m₀ (swDerivS (lam t).1 q)) dμ₂) t) :
    HasDerivAt (fun s ↦ gammaMomentMap m₀ (lam s).1 (lam s).2.1 (lam s).2.2 q)
      (gammaMomentMap m₀ (lam t).1 (lam t).2.1 (lam t).2.2
        ⁅q, vlasovPoissonSingleParticleHam m e (Vhat ⟨(lam t).2.1, hn⟩)⁆) t := by
  let Q : Module.Dual ℝ (PhaseSpaceFunc N) → ℝ := fun f ↦ f q
  have hQ : HasPhaseVariationalDeriv Q (gammaMomentMap m₀ (lam t).1 (lam t).2.1 (lam t).2.2) q :=
    hasPhaseVariationalDeriv_linear q _
  have hQ_pb : HasClosureCoordDerivOn D (gammaMomentPullback Q) (lam t)
      (swDerivPsi (lam t).1 (lam t).2.1 (piDualMap m₀ (lam t).2.2) q)
      (swDerivN (lam t).1 q) (momTaylorExtract m₀ (swDerivS (lam t).1 q)) :=
    (hasClosureCoordDeriv_gammaPullback Q _ _ _ q hQ hτ).toOn D
  have hcol := gammaMomentMap_collectivisation_vlasovPoisson m e D hD_sep Vhat hV_sym Q lam t hn q
    _ dψ₂ _ dn₂ _ dμ₂ hQ hτ hQ_pb hH_pb hFlow
  simpa [Q, phaseLiePoissonBracket_apply] using hcol

end Papers.arxiv_2308_02733

end
