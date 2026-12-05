module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2312_15532.DualStateSpace
public import Papers.arxiv_2312_15532.LieRepresentation
public import Papers.arxiv_2312_15532.MarkovErgodicity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Absorbing Duality for the Open Multispecies Stirring Process

Formalizes Sections 3.2 and 3.3 (Theorem 1, Remark 2, and the Lie algebraic proof of absorbing
duality) together with finite-sector absorbing semigroup duality and NESS correlation bridges for
Francesco Casini, Rouven Frassek, and Cristian Giardinà, *Duality for the multispecies stirring
process with open boundaries* (`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.dualEdgeGeneratorLinear`,
  `Papers.arxiv_2312_15532.dualSiteGeneratorLinear`,
  `Papers.arxiv_2312_15532.dualStirringGeneratorLinear`,
  `Papers.arxiv_2312_15532.dualStirringGeneratorLinear_eq_zero_of_isDualAbsorbed`.
- `Papers.arxiv_2312_15532.bosonicCreation`, `Papers.arxiv_2312_15532.bosonicAnnihilation`,
  `Papers.arxiv_2312_15532.bosonic_comm`,
  `Papers.arxiv_2312_15532.extraSiteDualityBra_comp_extraSiteCreation`.
- `Papers.arxiv_2312_15532.siteRevMatrix`, `Papers.arxiv_2312_15532.siteRaisingSum`,
  `Papers.arxiv_2312_15532.siteBulkDualityMatrix`,
  `Papers.arxiv_2312_15532.siteBulkDualityMatrix_apply`.
- `Papers.arxiv_2312_15532.edgeHamiltonian_transpose_mul_prod_siteBulkDualityMatrix`,
  `Papers.arxiv_2312_15532.edgeGeneratorLinear_stirringDualityFunc`,
  `Papers.arxiv_2312_15532.exp_neg_siteRaisingSum_mul_siteGlGen_mul_exp`,
  `Papers.arxiv_2312_15532.singleSiteHamiltonian_transpose_mul_siteBulkDualityMatrix`,
  `Papers.arxiv_2312_15532.siteGeneratorLinear_stirringDualityFunc`.
- `Papers.arxiv_2312_15532.thm_absorbing_duality_generator`,
  `Papers.arxiv_2312_15532.remark_reversible_expectation_duality`,
  `Papers.arxiv_2312_15532.dualSectorGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isDualOperator_stirringGeneratorMatrix_dualSectorGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isExpectationDual_exp_stirringGeneratorMatrix_dualSector`,
  `Papers.arxiv_2312_15532.exists_reachablePosRate_dualSectorAbsorbingFinset`,
  `Papers.arxiv_2312_15532.stirringNESS_duality_eq_sum_absorbingLimitProb_dualSector`.

## Source correspondence & errata

- Section 3.2 (`\label{thm-duality}`, Remark 2) and Section 3.3.
- Errata: None.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

private lemma prod_fin_eq_prod_speciesIdx_mul_holeIdx {N : ℕ} [NeZero N] {M : Type*}
    [CommMonoid M] (f : Fin N → M) :
    ∏ A : Fin N, f A = (∏ a : Fin (N - 1), f (speciesIdx a)) * f (holeIdx N) := by
  rcases N with _ | k; · exact (NeZero.ne 0 rfl).elim
  exact Fin.prod_univ_castSucc f

/-! ### 1. Countable-state dual Markov generators -/

section DualGenerators
variable {V : Type*} [DecidableEq V] {N ν : ℕ}

/-- Dual edge generator acting on observables $f : \widetilde{\Omega} \to \mathbb{R}$. -/
noncomputable def dualEdgeGeneratorLinear (x y : V) : Module.End ℝ (DualConfig V N ν → ℝ) where
  toFun f ξ := ∑ A : Fin N, ∑ B : Fin N,
    (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) * (f (dualSwapSites ξ x y A B) - f ξ)
  map_add' f g := by
    ext ξ; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  map_smul' c f := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem dualEdgeGeneratorLinear_apply (x y : V) (f : DualConfig V N ν → ℝ)
    (ξ : DualConfig V N ν) : dualEdgeGeneratorLinear x y f ξ = ∑ A : Fin N, ∑ B : Fin N,
      (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) * (f (dualSwapSites ξ x y A B) - f ξ) := by rfl

/-- Restricting `dualEdgeGeneratorLinear` to a fixed `ξ.extra` slice agrees with
`edgeGeneratorLinear`. -/
theorem dualEdgeGeneratorLinear_eq_edgeGeneratorLinear_bulk (x y : V) (f : DualConfig V N ν → ℝ)
    (ξ : DualConfig V N ν) :
    dualEdgeGeneratorLinear x y f ξ = edgeGeneratorLinear x y (fun m ↦ f ⟨m, ξ.extra⟩) ξ.bulk := by
  simp only [dualEdgeGeneratorLinear_apply, edgeGeneratorLinear_apply]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  rw [show dualSwapSites ξ x y A B = ⟨swapSites ξ.bulk x y A B, ξ.extra⟩ by ext <;> simp]

/-- Symmetry $\mathcal{L}_{x,y} = \mathcal{L}_{y,x}$ of the dual edge generator. -/
theorem dualEdgeGeneratorLinear_symm (x y : V) :
    dualEdgeGeneratorLinear (N := N) (ν := ν) x y = dualEdgeGeneratorLinear y x := by
  ext f ξ; simp only [dualEdgeGeneratorLinear_apply]; rw [sum_comm]
  exact sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ by rw [dualSwapSites_comm ξ x y A B]; ring
@[simp] theorem dualEdgeGeneratorLinear_self (x : V) :
    dualEdgeGeneratorLinear (N := N) (ν := ν) x x = 0 := by
  ext f ξ; rw [dualEdgeGeneratorLinear_eq_edgeGeneratorLinear_bulk, edgeGeneratorLinear_self]; rfl

/-- Undirected edge dual generator lifted to `e : Sym2 V`. -/
noncomputable def dualSym2EdgeGeneratorLinear (e : Sym2 V) : Module.End ℝ (DualConfig V N ν → ℝ) :=
  Sym2.lift ⟨dualEdgeGeneratorLinear (N := N) (ν := ν), dualEdgeGeneratorLinear_symm⟩ e
@[simp, grind =] theorem dualSym2EdgeGeneratorLinear_mk (x y : V) :
    dualSym2EdgeGeneratorLinear (N := N) (ν := ν) s(x, y) = dualEdgeGeneratorLinear x y := by rfl

/-- Absorbing dual site generator $\widetilde{\mathcal{L}}_x$ moving a species-$a$ particle at $x$
to extra-site $u(x)$ and inserting a hole $N$ at rate $|\alpha^x| \xi_a^x$. -/
noncomputable def dualSiteGeneratorLinear [NeZero N] (α : V → Fin N → ℝ) (x : V) :
    Module.End ℝ (DualConfig V N ν → ℝ) where
  toFun f ξ := totalReservoirRate (α x) *
    ∑ a : Fin (N - 1), (ξ.bulk x (speciesIdx a) : ℝ) * (f (dualAbsorbSite ξ x a) - f ξ)
  map_add' f g := by
    ext ξ; simp only [Pi.add_apply]; rw [← mul_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
  map_smul' c f := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem dualSiteGeneratorLinear_apply [NeZero N] (α : V → Fin N → ℝ) (x : V)
    (f : DualConfig V N ν → ℝ) (ξ : DualConfig V N ν) : dualSiteGeneratorLinear α x f ξ =
      totalReservoirRate (α x) * ∑ a : Fin (N - 1),
        (ξ.bulk x (speciesIdx a) : ℝ) * (f (dualAbsorbSite ξ x a) - f ξ) := by rfl

/-- Full countable-state dual Markov generator $\widetilde{\mathcal{L}}$ on $\widetilde{\Omega}$. -/
noncomputable def dualStirringGeneratorLinear [Fintype V] [NeZero N] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) :
    Module.End ℝ (DualConfig V N ν → ℝ) :=
  (∑ e ∈ G.edgeFinset, ω e • dualSym2EdgeGeneratorLinear e) +
    ∑ x : V, Γ x • dualSiteGeneratorLinear α x
theorem dualStirringGeneratorLinear_def [Fintype V] [NeZero N] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) :
    dualStirringGeneratorLinear (ν := ν) G ω Γ α =
      (∑ e ∈ G.edgeFinset, ω e • dualSym2EdgeGeneratorLinear e) +
        ∑ x : V, Γ x • dualSiteGeneratorLinear α x := by rfl
@[simp, grind =] theorem dualStirringGeneratorLinear_apply [Fintype V] [NeZero N]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ)
    (f : DualConfig V N ν → ℝ) (ξ : DualConfig V N ν) : dualStirringGeneratorLinear G ω Γ α f ξ =
      (∑ e ∈ G.edgeFinset, ω e * dualSym2EdgeGeneratorLinear e f ξ) +
        ∑ x : V, Γ x * dualSiteGeneratorLinear α x f ξ := by
  simp [dualStirringGeneratorLinear, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Every bulk-voided configuration satisfying `IsDualAbsorbed ξ` is absorbing for
`dualStirringGeneratorLinear`. -/
theorem dualStirringGeneratorLinear_eq_zero_of_isDualAbsorbed [Fintype V] [NeZero N]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ)
    (f : DualConfig V N ν → ℝ) {ξ : DualConfig V N ν} (hAbs : IsDualAbsorbed ξ) :
    dualStirringGeneratorLinear G ω Γ α f ξ = 0 := by
  have h0 := (isDualAbsorbed_iff ξ).mp hAbs
  have hedge : ∀ x y : V, dualEdgeGeneratorLinear x y f ξ = 0 := fun x y ↦ by
    rw [dualEdgeGeneratorLinear_apply]; refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ?_
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
    · simp [h0 x a]
    · rcases eq_speciesIdx_or_eq_holeIdx B with ⟨b, rfl⟩ | rfl
      · simp [h0 y b]
      · rw [show dualSwapSites ξ x y (holeIdx N) (holeIdx N) = ξ by ext <;> simp, sub_self,
          mul_zero]
  rw [dualStirringGeneratorLinear_apply,
    sum_eq_zero fun e _ ↦ by induction e using Sym2.ind with | _ x y => simp [hedge x y],
    sum_eq_zero fun x _ ↦ by simp [dualSiteGeneratorLinear_apply, h0 x], add_zero]

end DualGenerators

/-! ### 2. Bosonic creation/annihilation operators and extra-site shift -/

/-- Bosonic creation operator $\mathbf{a}^+ : |q\rangle \mapsto |q + 1\rangle$. -/
noncomputable def bosonicCreation : Module.End ℝ (ℕ →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun q : ℕ ↦ Finsupp.single (q + 1) (1 : ℝ)
@[simp, grind =] theorem bosonicCreation_single (q : ℕ) :
    bosonicCreation (Finsupp.single q 1) = Finsupp.single (q + 1) 1 := by simp [bosonicCreation]

/-- Bosonic annihilation operator $\mathbf{a} : |q\rangle \mapsto q |q - 1\rangle$. -/
noncomputable def bosonicAnnihilation : Module.End ℝ (ℕ →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun q : ℕ ↦ (q : ℝ) • Finsupp.single (q - 1) (1 : ℝ)
@[simp, grind =] theorem bosonicAnnihilation_single (q : ℕ) :
    bosonicAnnihilation (Finsupp.single q 1) = (q : ℝ) • Finsupp.single (q - 1) 1 := by
  simp [bosonicAnnihilation]
theorem bosonicAnnihilation_single_zero : bosonicAnnihilation (Finsupp.single 0 1) = 0 := by simp

/-- Canonical bosonic commutation relation $[\mathbf{a}, \mathbf{a}^+] = 1$. -/
theorem bosonic_comm :
    bosonicAnnihilation ∘ₗ bosonicCreation - bosonicCreation ∘ₗ bosonicAnnihilation =
      LinearMap.id := by
  refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
  rcases q with _ | k; · simp
  ext m; simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    bosonicCreation_single, bosonicAnnihilation_single, map_smul, LinearMap.id_apply,
    Nat.add_sub_cancel, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Coordinate bra functional $\langle q|$. -/
def bosonicBra (q : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.lapply q
@[simp] theorem bosonicBra_comp_bosonicCreation_zero : (bosonicBra 0).comp bosonicCreation = 0 := by
  refine Finsupp.lhom_ext' fun r ↦ LinearMap.ext_ring ?_; simp [bosonicBra]

/-- Dual bra creation shift $\langle q + 1| \mathbf{a}^+ = \langle q|$. -/
theorem bosonicBra_comp_bosonicCreation_succ (q : ℕ) :
    (bosonicBra (q + 1)).comp bosonicCreation = bosonicBra q := by
  refine Finsupp.lhom_ext' fun r ↦ LinearMap.ext_ring ?_; simp [bosonicBra, Finsupp.single_apply]

/-- Dual bra annihilation shift $\langle q| \mathbf{a} = (q + 1) \langle q + 1|$. -/
theorem bosonicBra_comp_bosonicAnnihilation (q : ℕ) :
    (bosonicBra q).comp bosonicAnnihilation = ((q + 1 : ℕ) : ℝ) • bosonicBra (q + 1) := by
  refine Finsupp.lhom_ext' fun r ↦ LinearMap.ext_ring ?_
  rcases r with _ | k; · simp [bosonicBra]
  by_cases hkq : k = q <;> simp [bosonicBra, hkq]

/-- Extra-site Fock basis ket $|\xi_1^{u(x)}, \dots, \xi_{N-1}^{u(x)}\rangle$. -/
noncomputable def extraSiteKet {N : ℕ} (q : Fin (N - 1) → ℕ) : (Fin (N - 1) → ℕ) →₀ ℝ :=
  Finsupp.single q 1
/-- Extra-site coordinate bra $\langle q_1^{u(x)}, \dots, q_{N-1}^{u(x)}|$. -/
def extraSiteBra {N : ℕ} (q : Fin (N - 1) → ℕ) : ((Fin (N - 1) → ℕ) →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lapply q
/-- Product-of-Kronecker-deltas orthogonality of extra-site occupation bras and kets. -/
theorem extraSiteBra_extraSiteKet_eq_prod {N : ℕ} (q ξu : Fin (N - 1) → ℕ) :
    extraSiteBra q (extraSiteKet ξu) = ∏ a : Fin (N - 1), if ξu a = q a then (1 : ℝ) else 0 := by
  simp only [extraSiteBra, extraSiteKet, Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases h : ξu = q; · subst h; simp
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h
  simp only [h, ↓reduceIte]; exact (prod_eq_zero (mem_univ a) (by simp [ha])).symm

/-- Multi-species bosonic creation operator $(\mathbf{a}^+)_a^{u(x)}$ at an extra-site. -/
noncomputable def extraSiteCreation {N : ℕ} (a : Fin (N - 1)) :
    Module.End ℝ ((Fin (N - 1) → ℕ) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun q : Fin (N - 1) → ℕ ↦
    Finsupp.single (Function.update q a (q a + 1)) (1 : ℝ)
@[simp, grind =] theorem extraSiteCreation_extraSiteKet {N : ℕ} (a : Fin (N - 1))
    (q : Fin (N - 1) → ℕ) :
    extraSiteCreation a (extraSiteKet q) = extraSiteKet (Function.update q a (q a + 1)) := by
  simp [extraSiteCreation, extraSiteKet]

/-- Extra-site bra shift $\langle \xi + \delta_a | (\mathbf{a}^+)_a = \langle \xi |$. -/
theorem extraSiteBra_update_succ_comp_extraSiteCreation {N : ℕ} (q : Fin (N - 1) → ℕ)
    (a : Fin (N - 1)) :
    (extraSiteBra (Function.update q a (q a + 1))).comp (extraSiteCreation a) = extraSiteBra q := by
  refine Finsupp.lhom_ext' fun r ↦ LinearMap.ext_ring ?_
  change extraSiteCreation a (extraSiteKet r) (Function.update q a (q a + 1)) =
    Finsupp.single r (1 : ℝ) q
  rw [extraSiteCreation_extraSiteKet, extraSiteKet, Finsupp.single_apply, Finsupp.single_apply]
  have hinj : Function.update r a (r a + 1) = Function.update q a (q a + 1) ↔ r = q :=
    ⟨fun h ↦ funext fun b ↦ by
      by_cases hba : b = a
      · subst hba; have ha := congrFun h b; simp only [Function.update_self] at ha; omega
      · simpa [hba] using congrFun h b, fun h ↦ h ▸ rfl⟩
  simp [hinj]

/-- Extra-site duality bra $\mathcal{D}_{u(x)}$ on the extra-site Fock space. -/
noncomputable def extraSiteDualityBra {N : ℕ} (ρx : Fin (N - 1) → ℝ) :
    ((Fin (N - 1) → ℕ) →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun q : Fin (N - 1) → ℕ ↦ ∏ a : Fin (N - 1), ρx a ^ q a
@[simp, grind =] theorem extraSiteDualityBra_extraSiteKet {N : ℕ} (ρx : Fin (N - 1) → ℝ)
    (ξu : Fin (N - 1) → ℕ) :
    extraSiteDualityBra ρx (extraSiteKet ξu) = ∏ a : Fin (N - 1), ρx a ^ ξu a := by
  simp [extraSiteDualityBra, extraSiteKet]

/-- Extra-site creation shift identity
$\mathcal{D}_{u(x)} (\mathbf{a}^+)_a^{u(x)} = \rho_a^x \mathcal{D}_{u(x)}$. -/
theorem extraSiteDualityBra_comp_extraSiteCreation {N : ℕ} (ρx : Fin (N - 1) → ℝ)
    (a : Fin (N - 1)) :
    (extraSiteDualityBra ρx).comp (extraSiteCreation a) = ρx a • extraSiteDualityBra ρx := by
  refine Finsupp.lhom_ext' fun ξu ↦ LinearMap.ext_ring ?_
  change extraSiteDualityBra ρx (extraSiteCreation a (extraSiteKet ξu)) =
    ρx a * extraSiteDualityBra ρx (extraSiteKet ξu)
  rw [extraSiteCreation_extraSiteKet, extraSiteDualityBra_extraSiteKet,
    extraSiteDualityBra_extraSiteKet,
    ← mul_prod_erase univ (fun b ↦ ρx b ^ Function.update ξu a (ξu a + 1) b) (mem_univ a),
    ← mul_prod_erase univ (fun b ↦ ρx b ^ ξu b) (mem_univ a), Function.update_self, pow_succ,
    prod_congr rfl fun b hb ↦ by rw [Function.update_of_ne (ne_of_mem_erase hb)]]
  ring

/-! ### 3. Single-site reversibility matrix $R_x$, $d_x = R_x \exp(E^x)$, and matrix elements -/

section SingleSiteDuality
variable {N ν : ℕ}

/-- Diagonal single-site reversibility matrix $R_x$. -/
noncomputable def siteRevMatrix : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  Matrix.diagonal fun n ↦ (∏ A : Fin N, ((n A).factorial : ℝ)) / (ν.factorial : ℝ)
theorem siteRevMatrix_def : siteRevMatrix (N := N) (ν := ν) =
    Matrix.diagonal fun n ↦ (∏ A : Fin N, ((n A).factorial : ℝ)) / (ν.factorial : ℝ) := by rfl

/-- Inverse diagonal matrix $R_x^{-1}$ of `siteRevMatrix`. -/
noncomputable def siteRevMatrixInv : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  Matrix.diagonal fun n ↦ (ν.factorial : ℝ) / ∏ A : Fin N, ((n A).factorial : ℝ)
theorem siteRevMatrixInv_def : siteRevMatrixInv (N := N) (ν := ν) =
    Matrix.diagonal fun n ↦ (ν.factorial : ℝ) / ∏ A : Fin N, ((n A).factorial : ℝ) := by rfl

private lemma siteRevWeight_mul_inv (n : SiteOccupation N ν) :
    ((∏ A : Fin N, ((n A).factorial : ℝ)) / (ν.factorial : ℝ)) *
      ((ν.factorial : ℝ) / ∏ A : Fin N, ((n A).factorial : ℝ)) = 1 := by
  have h1 : (∏ A : Fin N, ((n A).factorial : ℝ)) ≠ 0 :=
    (prod_pos fun A _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have h2 : (ν.factorial : ℝ) ≠ 0 := by positivity
  field_simp
@[simp] theorem siteRevMatrix_mul_siteRevMatrixInv :
    siteRevMatrix (N := N) (ν := ν) * siteRevMatrixInv = 1 := by
  rw [siteRevMatrix_def, siteRevMatrixInv_def, Matrix.diagonal_mul_diagonal]
  simp_rw [siteRevWeight_mul_inv, Matrix.diagonal_one]
@[simp] theorem siteRevMatrixInv_mul_siteRevMatrix :
    siteRevMatrixInv (N := N) (ν := ν) * siteRevMatrix = 1 := by
  rw [siteRevMatrixInv_def, siteRevMatrix_def, Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm _ (_ / (ν.factorial : ℝ)), siteRevWeight_mul_inv, Matrix.diagonal_one]

/-- Single-site $\mathfrak{gl}(N)$ generator transpose similarity
$(E_{BA})^T = R_x E_{AB} R_x^{-1}$. -/
theorem siteGlGen_transpose (A B : Fin N) :
    (siteGlGen (ν := ν) B A)ᵀ = siteRevMatrix * siteGlGen A B * siteRevMatrixInv := by
  ext m n; rw [siteRevMatrix_def, siteRevMatrixInv_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    transpose_apply, siteGlGen_apply, siteGlGen_apply]
  by_cases hmA : 0 < m A
  · by_cases hn : n = siteTransfer m B A
    · subst hn
      have hback : m = siteTransfer (siteTransfer m B A) A B := (siteTransfer_involutive hmA).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hback h]
      have hdb := siteMultinomialPMF_mul_transfer (fun _ : Fin N ↦ (1 : ℝ)) m (A := B) hmA
      simp only [siteMultinomialPMF_eq_factorial_div, one_pow, prod_const_one, mul_one,
        one_mul] at hdb
      calc (m A : ℝ) = (((∏ C : Fin N, ((m C).factorial : ℝ)) / (ν.factorial : ℝ)) *
              ((ν.factorial : ℝ) / ∏ C : Fin N, ((m C).factorial : ℝ))) * (m A : ℝ) := by
            rw [siteRevWeight_mul_inv, one_mul]
        _ = _ := by
            linear_combination ((∏ C : Fin N, ((m C).factorial : ℝ)) / (ν.factorial : ℝ)) * hdb
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      by_cases hm : m = siteTransfer n A B
      · by_cases hnB : 0 < n B
        · exact (hn (hm ▸ (siteTransfer_involutive hnB).symm)).elim
        · simp [Nat.eq_zero_of_not_pos hnB]
      · simp [hm]
  · simp only [Nat.eq_zero_of_not_pos hmA, Nat.cast_zero, ite_self]
    by_cases hm : m = siteTransfer n A B
    · by_cases hnB : 0 < n B
      · exact absurd (hm ▸ siteTransfer_pos (A := A) hnB) hmA
      · simp [Nat.eq_zero_of_not_pos hnB]
    · simp [hm]
theorem siteGlGen_transpose_mul_siteRevMatrix (A B : Fin N) :
    (siteGlGen (ν := ν) B A)ᵀ * siteRevMatrix = siteRevMatrix * siteGlGen A B := by
  rw [siteGlGen_transpose, mul_assoc, siteRevMatrixInv_mul_siteRevMatrix, mul_one]

/-- Single-site raising generator sum $E^x = \sum_{a=1}^{N-1} E_{aN}$. -/
noncomputable def siteRaisingSum [NeZero N] : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) (holeIdx N)
theorem siteRaisingSum_def [NeZero N] : siteRaisingSum (N := N) (ν := ν) =
    ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) (holeIdx N) := by rfl

/-- Single-site bulk duality matrix $d_x = R_x \exp(E^x)$. -/
noncomputable def siteBulkDualityMatrix [NeZero N] :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  siteRevMatrix * NormedSpace.exp siteRaisingSum
theorem siteBulkDualityMatrix_def [NeZero N] : siteBulkDualityMatrix (N := N) (ν := ν) =
    siteRevMatrix * NormedSpace.exp siteRaisingSum := by rfl

/-- Transpose-exponential form $d_x = \exp\!\left(\sum_{a=1}^{N-1} (E_{Na})^T\right) R_x$. -/
theorem siteBulkDualityMatrix_eq_exp_transpose_mul_siteRevMatrix [NeZero N] :
    siteBulkDualityMatrix (N := N) (ν := ν) =
      NormedSpace.exp (∑ a : Fin (N - 1), (siteGlGen (holeIdx N) (speciesIdx a))ᵀ) *
        siteRevMatrix := by
  open scoped Matrix.Norms.Operator in
  rw [siteBulkDualityMatrix_def]
  refine (SemiconjBy.exp_right ?_).eq
  change siteRevMatrix * siteRaisingSum =
    (∑ a : Fin (N - 1), (siteGlGen (holeIdx N) (speciesIdx a))ᵀ) * siteRevMatrix
  rw [siteRaisingSum_def, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ ↦ (siteGlGen_transpose_mul_siteRevMatrix _ _).symm

private def stepHole [NeZero N] (a : Fin (N - 1)) (m : SiteOccupation N ν) : SiteOccupation N ν :=
  siteTransfer m (holeIdx N) (speciesIdx a)
private lemma stepHole_iterate_apply [NeZero N] (a b : Fin (N - 1)) (k : ℕ)
    (m : SiteOccupation N ν) : ((stepHole a)^[k] m) (speciesIdx b) =
      if b = a then m (speciesIdx a) - k else m (speciesIdx b) := by
  induction k generalizing m with
  | zero => by_cases hba : b = a <;> simp [hba]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    have hstep : stepHole a m (speciesIdx b) =
        if b = a then m (speciesIdx a) - 1 else m (speciesIdx b) := by
      unfold stepHole; by_cases hpos : 0 < m (speciesIdx a)
      · rw [siteTransfer_apply_of_pos hpos]; by_cases hba : b = a
        · subst hba; simp [speciesIdx_ne_holeIdx b]
        · simp [hba, show speciesIdx b ≠ speciesIdx a from fun h ↦ hba (speciesIdx_injective h),
            speciesIdx_ne_holeIdx b]
      · rw [siteTransfer_of_eq_zero (Nat.eq_zero_of_not_pos hpos)]
        by_cases hba : b = a <;> simp [hba, Nat.eq_zero_of_not_pos hpos]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte] at hstep ⊢; rw [hstep]; omega
    · simp only [hba, ↓reduceIte] at hstep ⊢; exact hstep

private lemma pow_transpose_siteGlGen_mulVec [NeZero N] (a : Fin (N - 1)) (k : ℕ)
    (v : SiteOccupation N ν → ℝ) (m : SiteOccupation N ν) :
    (((siteGlGen (holeIdx N) (speciesIdx a))ᵀ ^ k) *ᵥ v) m =
      (Nat.descFactorial (m (speciesIdx a)) k : ℝ) * v ((stepHole a)^[k] m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hone : ∀ w : SiteOccupation N ν → ℝ, ((siteGlGen (holeIdx N) (speciesIdx a))ᵀ *ᵥ w) m =
        (m (speciesIdx a) : ℝ) * w (stepHole a m) := fun w ↦ by
      simp [mulVec, dotProduct, transpose_apply, siteGlGen_apply, stepHole]
    rw [pow_succ', ← mulVec_mulVec, hone, ih (stepHole a m), ← Function.iterate_succ_apply]
    by_cases hpos : 0 < m (speciesIdx a)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hd, show stepHole a m (speciesIdx a) = d by
        simpa [hd] using stepHole_iterate_apply a a 1 m, ← mul_assoc]
      exact congrArg (· * _) (by exact_mod_cast (Nat.succ_descFactorial_succ d k).symm)
    · simp [Nat.eq_zero_of_not_pos hpos]

private lemma exp_transpose_siteGlGen_mulVec [NeZero N] (a : Fin (N - 1))
    (v : SiteOccupation N ν → ℝ) (m : SiteOccupation N ν) :
    (NormedSpace.exp ((siteGlGen (holeIdx N) (speciesIdx a))ᵀ) *ᵥ v) m =
      ∑ k ∈ range (m (speciesIdx a) + 1),
        ((m (speciesIdx a)).choose k : ℝ) * v ((stepHole a)^[k] m) := by
  set F : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
    (siteGlGen (holeIdx N) (speciesIdx a))ᵀ
  have hnil : ∀ k ∉ range (ν + 1), ((k.factorial : ℝ)⁻¹) • F ^ k = 0 := fun k hk ↦ by
    have hgt : ν < k := by simp only [mem_range, not_lt] at hk; omega
    suffices F ^ k = 0 by rw [this, smul_zero]
    ext r s; have hrs := pow_transpose_siteGlGen_mulVec a k (siteBasisKet s) r
    rw [Nat.descFactorial_of_lt ((siteOccupation_le r (speciesIdx a)).trans_lt hgt)] at hrs
    simpa [mulVec, dotProduct, siteBasisKet_apply] using hrs
  rw [congrFun (NormedSpace.exp_eq_tsum ℝ) F, tsum_eq_sum hnil, sum_mulVec, Finset.sum_apply]
  have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹ • F ^ k) *ᵥ v) m =
      ((m (speciesIdx a)).choose k : ℝ) * v ((stepHole a)^[k] m) := fun k ↦ by
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, pow_transpose_siteGlGen_mulVec,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel_left₀ hk]
  simp_rw [hterm]
  refine (sum_subset (range_mono (Nat.succ_le_succ (siteOccupation_le m (speciesIdx a))))
    fun k _ hk ↦ ?_).symm
  have hlt : m (speciesIdx a) < k := by simp only [mem_range, not_lt] at hk; omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Matrix elements of $d_x = R_x \exp(E^x)$ coincide with `singleSiteDualityFactor`. -/
@[simp, grind =] theorem siteBulkDualityMatrix_apply [NeZero N] (nx ξx : SiteOccupation N ν) :
    siteBulkDualityMatrix nx ξx = singleSiteDualityFactor nx ξx := by
  let F : Fin (N - 1) → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
    fun a ↦ (siteGlGen (holeIdx N) (speciesIdx a))ᵀ
  have hcommF : ∀ a b : Fin (N - 1), Commute (F a) (F b) := fun a b ↦ by
    rw [Commute, SemiconjBy, ← transpose_mul, ← transpose_mul]; congr 1
    simpa [holeIdx_ne_speciesIdx, sub_eq_zero] using
      siteGlGen_comm (ν := ν) (holeIdx N) (speciesIdx b) (holeIdx N) (speciesIdx a)
  have hS : ∀ (S : Finset (Fin (N - 1))) (m : SiteOccupation N ν),
      (NormedSpace.exp (∑ a ∈ S, F a) *ᵥ siteBasisKet ξx) m =
        (if ∀ b ∉ S, m (speciesIdx b) = ξx (speciesIdx b) then 1 else 0) *
          ∏ a ∈ S, ((m (speciesIdx a)).choose (ξx (speciesIdx a)) : ℝ) := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro m; rw [sum_empty, NormedSpace.exp_zero, one_mulVec, siteBasisKet_apply, prod_empty,
        mul_one]
      have hiff : m = ξx ↔ ∀ b : Fin (N - 1), m (speciesIdx b) = ξx (speciesIdx b) :=
        ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by
          ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨b, rfl⟩ | rfl
          · exact h b
          · simp [siteOccupation_hole_eq, h]⟩
      simp [hiff]
    | @insert a S haS ih =>
      intro m; rw [sum_insert haS,
        Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun b _ ↦ hcommF a b),
        ← mulVec_mulVec, exp_transpose_siteGlGen_mulVec]; simp only [ih, prod_insert haS]
      have hprod_eq : ∀ k : ℕ,
          (∏ b ∈ S, (((stepHole a)^[k] m) (speciesIdx b)).choose (ξx (speciesIdx b)) : ℝ) =
            ∏ b ∈ S, ((m (speciesIdx b)).choose (ξx (speciesIdx b)) : ℝ) := fun k ↦
        prod_congr rfl fun b hb ↦ by
          simp [stepHole_iterate_apply, show b ≠ a from fun h ↦ haS (h ▸ hb)]
      simp_rw [hprod_eq]
      by_cases hout : ∀ b ∉ insert a S, m (speciesIdx b) = ξx (speciesIdx b)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hout h, one_mul]
        have hcond : ∀ k : ℕ,
            (∀ b ∉ S, ((stepHole a)^[k] m) (speciesIdx b) = ξx (speciesIdx b)) ↔
              m (speciesIdx a) - k = ξx (speciesIdx a) := fun k ↦
          ⟨fun h ↦ by simpa [stepHole_iterate_apply] using h a haS, fun hk b hbS ↦ by
            by_cases hba : b = a
            · subst hba; simpa [stepHole_iterate_apply] using hk
            · simpa [stepHole_iterate_apply, hba] using hout b (by simp [hba, hbS])⟩
        simp_rw [hcond]
        by_cases hle : ξx (speciesIdx a) ≤ m (speciesIdx a)
        · set k₀ := m (speciesIdx a) - ξx (speciesIdx a)
          rw [sum_eq_single k₀]
          · simp [show m (speciesIdx a) - k₀ = ξx (speciesIdx a) by omega,
              show (m (speciesIdx a)).choose k₀ = (m (speciesIdx a)).choose (ξx (speciesIdx a)) by
                simpa [k₀] using Nat.choose_symm hle]
          · intro k hk hne
            have hk_le : k ≤ m (speciesIdx a) := Nat.lt_succ_iff.mp (mem_range.mp hk)
            simp [show m (speciesIdx a) - k ≠ ξx (speciesIdx a) by omega]
          · exact fun hk₀ ↦ (hk₀ (mem_range.mpr (by omega))).elim
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), Nat.cast_zero, zero_mul]
          exact sum_eq_zero fun k _ ↦ by
            simp [show m (speciesIdx a) - k ≠ ξx (speciesIdx a) by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout, zero_mul]; refine sum_eq_zero fun k _ ↦ ?_
        have hnot : ¬ ∀ b ∉ S, ((stepHole a)^[k] m) (speciesIdx b) = ξx (speciesIdx b) :=
          fun hall ↦ hout fun b hb ↦ by
            have hba : b ≠ a := fun hEq ↦ hb (hEq ▸ mem_insert_self a S)
            simpa [stepHole_iterate_apply, hba] using hall b (fun hS' ↦ hb (mem_insert_of_mem hS'))
        simp [hnot]
  have hentry : NormedSpace.exp (∑ a : Fin (N - 1), F a) nx ξx =
      ∏ a : Fin (N - 1), ((nx (speciesIdx a)).choose (ξx (speciesIdx a)) : ℝ) := by
    have h1 := hS univ nx; simp only [mem_univ, not_true_eq_false, IsEmpty.forall_iff] at h1
    simpa [mulVec, dotProduct, siteBasisKet_apply] using h1
  rw [siteBulkDualityMatrix_eq_exp_transpose_mul_siteRevMatrix, siteRevMatrix_def,
    Matrix.mul_diagonal, hentry,
    prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A ↦ ((ξx A).factorial : ℝ)),
    singleSiteDualityFactor_eq_hole_factorial]
  have hcomb : (∏ a : Fin (N - 1), ((nx (speciesIdx a)).choose (ξx (speciesIdx a)) : ℝ)) *
      (∏ a : Fin (N - 1), ((ξx (speciesIdx a)).factorial : ℝ)) =
      ∏ a : Fin (N - 1), (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) : ℝ) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun a _ ↦ by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  linear_combination (((ξx (holeIdx N)).factorial : ℝ) / (ν.factorial : ℝ)) * hcomb
end SingleSiteDuality

/-! ### 4. Step 2: Bulk duality via reversible similarity and Casimir symmetry -/

section BulkDuality
variable {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}

private noncomputable def graphProdMatrix
    (M : V → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Matrix.of fun n m ↦ ∏ z : V, M z (n z) (m z)
omit [DecidableEq V] in
private lemma graphProdMatrix_one :
    graphProdMatrix (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) = 1 := by
  ext n m; simp only [graphProdMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hnm : n = m; · subst hnm; simp
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hnm
  simp only [hnm, ↓reduceIte]; exact prod_eq_zero (mem_univ z) (by simp [hz])
private lemma graphProdMatrix_mul (M K : V → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    graphProdMatrix M * graphProdMatrix K = graphProdMatrix (fun z ↦ M z * K z) := by
  ext n m; simp only [Matrix.mul_apply, graphProdMatrix, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun z s ↦ M z (n z) s * K z s (m z)).symm
private lemma siteLift_apply (x : V) (A : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)
    (n m : StirringConfig V N ν) :
    graphProdMatrix
        (Function.update (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ))
          x A) n m =
      A (n x) (m x) * ∏ z ∈ univ.erase x, if n z = m z then (1 : ℝ) else 0 := by
  simp only [graphProdMatrix, Matrix.of_apply]
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  exact congrArg _ (prod_congr rfl fun z hz ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hz), Matrix.one_apply])

/-- Canonical $\mathbb{R}$-algebra embedding lifting a single-site matrix at vertex $x \in V$. -/
noncomputable def siteLiftMatrix (x : V) :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ →ₐ[ℝ]
      Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ where
  toFun A := graphProdMatrix
    (Function.update (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) x A)
  map_one' := by rw [Function.update_eq_self, graphProdMatrix_one]
  map_mul' A B := by
    rw [graphProdMatrix_mul]; congr 1; ext z; by_cases hzx : z = x <;> simp [hzx]
  map_zero' := by ext n m; simp [siteLift_apply]
  map_add' A B := by ext n m; simp [siteLift_apply, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← graphProdMatrix_one]
    ext n m; rw [Matrix.smul_apply, smul_eq_mul, siteLift_apply,
      show graphProdMatrix (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) =
        graphProdMatrix (Function.update (fun _ ↦ 1) x 1) by rw [Function.update_eq_self],
      siteLift_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
@[simp] theorem siteLiftMatrix_transpose (x : V)
    (A : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    (siteLiftMatrix x A)ᵀ = siteLiftMatrix x Aᵀ := by
  ext n m; change graphProdMatrix _ m n = graphProdMatrix _ n m
  rw [siteLift_apply, siteLift_apply, transpose_apply]
  exact congrArg _ (prod_congr rfl fun z _ ↦ by simp [eq_comm])
@[simp] theorem siteLiftMatrix_siteGlGen (x : V) (A B : Fin N) :
    siteLiftMatrix x (siteGlGen (ν := ν) A B) = graphGlGen x A B := by
  ext m n; change graphProdMatrix _ m n = graphGlGen x A B m n
  rw [siteLift_apply, siteGlGen_apply, graphGlGen_apply]
  by_cases h : m = replaceSite n x A B
  · subst h; rw [replaceSite_same, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      prod_eq_one fun z hz ↦ by simp [replaceSite_of_ne n (ne_of_mem_erase hz)], mul_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    by_cases hx : m x = siteTransfer (n x) A B
    · have hex : ∃ z ∈ univ.erase x, m z ≠ n z := by
        by_contra hall; push Not at hall; refine h (funext fun w ↦ ?_)
        by_cases hwx : w = x; · subst hwx; simpa using hx
        simpa [hwx] using hall w (mem_erase.mpr ⟨hwx, mem_univ w⟩)
      rcases hex with ⟨z, hz, hne⟩; rw [prod_eq_zero hz (by simp [hne]), mul_zero]
    · simp [hx]
theorem siteLiftMatrix_comm_of_ne {x y : V} (hxy : x ≠ y)
    (A B : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    siteLiftMatrix x A * siteLiftMatrix y B = siteLiftMatrix y B * siteLiftMatrix x A := by
  change graphProdMatrix _ * graphProdMatrix _ = graphProdMatrix _ * graphProdMatrix _
  rw [graphProdMatrix_mul, graphProdMatrix_mul]; congr 1; ext z
  by_cases hzx : z = x; · subst hzx; simp [hxy]
  by_cases hzy : z = y <;> simp [hzx, hzy, Ne.symm hxy]
theorem siteLiftMatrix_exp (x : V) (A : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    siteLiftMatrix x (NormedSpace.exp A) = NormedSpace.exp (siteLiftMatrix x A) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.map_exp (siteLiftMatrix x)
    (siteLiftMatrix x).toLinearMap.continuous_of_finiteDimensional A

/-- Multi-site bulk duality matrix $D_{\mathrm{bulk}} = \bigotimes_{z \in V} d_z$. -/
noncomputable def graphBulkDualityMatrix [NeZero N] :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Matrix.of fun n m ↦ ∏ z : V, siteBulkDualityMatrix (n z) (m z)
omit [DecidableEq V] in
theorem graphBulkDualityMatrix_def [NeZero N] :
    graphBulkDualityMatrix (V := V) (N := N) (ν := ν) =
      Matrix.of fun n m ↦ ∏ z : V, siteBulkDualityMatrix (n z) (m z) := by rfl

/-- Similarity $\mathcal{H}_{x,y}^T = (R_x R_y) \mathcal{H}_{x,y} (R_x R_y)^{-1}$ for $x \neq y$. -/
theorem edgeHamiltonian_transpose {x y : V} (hxy : x ≠ y) :
    (edgeHamiltonian (N := N) (ν := ν) x y)ᵀ =
      (siteLiftMatrix x siteRevMatrix * siteLiftMatrix y siteRevMatrix) * edgeHamiltonian x y *
        (siteLiftMatrix x siteRevMatrixInv * siteLiftMatrix y siteRevMatrixInv) := by
  have hgen : ∀ {u v : V}, u ≠ v → ∀ A B : Fin N,
      (graphGlGen (ν := ν) u B A)ᵀ * (siteLiftMatrix u siteRevMatrix *
        siteLiftMatrix v siteRevMatrix) =
      (siteLiftMatrix u siteRevMatrix * siteLiftMatrix v siteRevMatrix) * graphGlGen u A B :=
    fun huv A B ↦ by
      rw [← siteLiftMatrix_siteGlGen _ B A, ← siteLiftMatrix_siteGlGen _ A B,
        siteLiftMatrix_transpose, ← mul_assoc, ← map_mul, siteGlGen_transpose_mul_siteRevMatrix,
        map_mul, mul_assoc, siteLiftMatrix_comm_of_ne huv (siteGlGen A B) siteRevMatrix,
        ← mul_assoc]
  let Rxy := siteLiftMatrix (V := V) x (siteRevMatrix (N := N) (ν := ν)) *
    siteLiftMatrix y siteRevMatrix
  have hgy : ∀ A B : Fin N, (graphGlGen y B A)ᵀ * Rxy = Rxy * graphGlGen y A B := fun A B ↦ by
    dsimp only [Rxy]; rw [siteLiftMatrix_comm_of_ne hxy, hgen hxy.symm A B]
  have hpair : ∀ A₁ B₁ A₂ B₂ : Fin N, (graphGlGen x A₁ B₁ * graphGlGen y A₂ B₂)ᵀ * Rxy =
      Rxy * (graphGlGen x B₁ A₁ * graphGlGen y B₂ A₂) := fun A₁ B₁ A₂ B₂ ↦ by
    rw [transpose_mul, mul_assoc, hgen hxy, ← mul_assoc, hgy, mul_assoc,
      graphGlGen_comm_of_ne hxy.symm B₂ A₂ B₁ A₁]
  have hmul : (edgeHamiltonian (N := N) (ν := ν) x y)ᵀ * Rxy = Rxy * edgeHamiltonian x y := by
    rw [edgeHamiltonian_of_ne hxy, transpose_sum, sum_mul]
    simp_rw [transpose_sum, sum_mul, transpose_sub, sub_mul, hpair, ← mul_sub, ← mul_sum]
    refine congrArg (Rxy * ·) ?_; simp_rw [sum_sub_distrib]; exact congrArg₂ (· - ·) sum_comm rfl
  have hinv :
      Rxy * (siteLiftMatrix x siteRevMatrixInv * siteLiftMatrix y siteRevMatrixInv) = 1 := by
    dsimp only [Rxy]; rw [mul_assoc, ← mul_assoc (siteLiftMatrix y siteRevMatrix),
      siteLiftMatrix_comm_of_ne hxy.symm, mul_assoc, ← map_mul, siteRevMatrix_mul_siteRevMatrixInv,
      map_one, mul_one, ← map_mul, siteRevMatrix_mul_siteRevMatrixInv, map_one]
  change (edgeHamiltonian x y)ᵀ = Rxy * edgeHamiltonian x y * _
  rw [← hmul, mul_assoc, hinv, mul_one]

/-- Coproduct exponential symmetry $[\exp(E^x)\exp(E^y), \mathcal{H}_{x,y}] = 0$ for $x \neq y$. -/
theorem edgeHamiltonian_comm_exp_coproduct_siteRaisingSum [NeZero N] {x y : V} (hxy : x ≠ y) :
    edgeHamiltonian (N := N) (ν := ν) x y *
        (siteLiftMatrix x (NormedSpace.exp siteRaisingSum) *
          siteLiftMatrix y (NormedSpace.exp siteRaisingSum)) =
      (siteLiftMatrix x (NormedSpace.exp siteRaisingSum) *
          siteLiftMatrix y (NormedSpace.exp siteRaisingSum)) * edgeHamiltonian x y := by
  let M : Fin N → Fin N → ℝ := fun A B ↦ if A ≠ holeIdx N ∧ B = holeIdx N then 1 else 0
  have h1 : ∀ A : Fin N, (∑ B : Fin N, M A B • (graphGlGen (ν := ν) x A B + graphGlGen y A B)) =
      if A ≠ holeIdx N then graphGlGen x A (holeIdx N) + graphGlGen y A (holeIdx N) else 0 :=
    fun A ↦ by
      rw [sum_eq_single (holeIdx N)]
      · by_cases hA : A ≠ holeIdx N <;> simp [M, hA]
      · intro B _ hBN; simp [M, hBN]
      · exact fun hN ↦ (hN (mem_univ _)).elim
  have hsum : siteLiftMatrix x (siteRaisingSum (N := N) (ν := ν)) +
      siteLiftMatrix y siteRaisingSum =
      ∑ A : Fin N, ∑ B : Fin N, M A B • (graphGlGen x A B + graphGlGen y A B) := by
    simp_rw [h1]; rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
    simp [speciesIdx_ne_holeIdx, sum_add_distrib, siteRaisingSum_def, map_sum]
  rw [siteLiftMatrix_exp, siteLiftMatrix_exp,
    ← Matrix.exp_add_of_commute _ _ (siteLiftMatrix_comm_of_ne hxy _ _), hsum]
  exact (Commute.exp_right (edgeHamiltonian_comm_diagSum hxy M)).eq

/-- Two-site bulk intertwining $\mathcal{H}_{x,y}^T (d_x \otimes d_y) = (d_x \otimes d_y)
\mathcal{H}_{x,y}$ for $x \neq y$. -/
theorem edgeHamiltonian_transpose_mul_prod_siteBulkDualityMatrix [NeZero N] {x y : V}
    (hxy : x ≠ y) :
    (edgeHamiltonian (N := N) (ν := ν) x y)ᵀ *
        (siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix) =
      (siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix) *
        edgeHamiltonian x y := by
  let Rxy := siteLiftMatrix (V := V) x (siteRevMatrix (N := N) (ν := ν)) *
    siteLiftMatrix y siteRevMatrix
  let Lxy := siteLiftMatrix (V := V) x (siteRevMatrixInv (N := N) (ν := ν)) *
    siteLiftMatrix y siteRevMatrixInv
  let Sxy := siteLiftMatrix (V := V) x (NormedSpace.exp (siteRaisingSum (N := N) (ν := ν))) *
    siteLiftMatrix y (NormedSpace.exp siteRaisingSum)
  have hprod : siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix =
      Rxy * Sxy := by
    dsimp only [Rxy, Sxy]; rw [siteBulkDualityMatrix_def, map_mul, map_mul, mul_assoc,
      ← mul_assoc (siteLiftMatrix x (NormedSpace.exp siteRaisingSum)),
      siteLiftMatrix_comm_of_ne hxy, mul_assoc, ← mul_assoc]
  have hinv : Lxy * Rxy = 1 := by
    dsimp only [Lxy, Rxy]; rw [mul_assoc, ← mul_assoc (siteLiftMatrix y siteRevMatrixInv),
      siteLiftMatrix_comm_of_ne hxy.symm, mul_assoc, ← map_mul, siteRevMatrixInv_mul_siteRevMatrix,
      map_one, mul_one, ← map_mul, siteRevMatrixInv_mul_siteRevMatrix, map_one]
  rw [hprod, edgeHamiltonian_transpose hxy]
  change Rxy * edgeHamiltonian x y * Lxy * (Rxy * Sxy) = Rxy * Sxy * edgeHamiltonian x y
  rw [mul_assoc (Rxy * edgeHamiltonian x y) Lxy (Rxy * Sxy), ← mul_assoc Lxy Rxy Sxy, hinv,
    one_mul, mul_assoc, edgeHamiltonian_comm_exp_coproduct_siteRaisingSum hxy, ← mul_assoc]

/-- Full-graph bulk Hamiltonian intertwining $\mathcal{H}_{x,y}^T D_{\mathrm{bulk}} =
D_{\mathrm{bulk}} \mathcal{H}_{x,y}$. -/
theorem edgeHamiltonian_transpose_mul_graphBulkDualityMatrix [NeZero N] (x y : V) :
    (edgeHamiltonian (N := N) (ν := ν) x y)ᵀ * graphBulkDualityMatrix =
      graphBulkDualityMatrix * edgeHamiltonian x y := by
  by_cases hxy : x = y; · subst hxy; simp
  let rest := graphProdMatrix fun z : V ↦
    if z = x ∨ z = y then (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)
    else siteBulkDualityMatrix
  have hfac : graphBulkDualityMatrix (V := V) (N := N) (ν := ν) =
      (siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix) * rest := by
    change graphProdMatrix _ = (graphProdMatrix _ * graphProdMatrix _) * graphProdMatrix _
    rw [graphProdMatrix_mul, graphProdMatrix_mul]; congr 1; ext z
    by_cases hzx : z = x; · subst hzx; simp [hxy]
    by_cases hzy : z = y <;> simp [hzx, hzy, Ne.symm hxy]
  have hcomm_z : ∀ {z : V}, (z = x ∨ z = y) → ∀ A B : Fin N,
      rest * graphGlGen z A B = graphGlGen z A B * rest := fun {z} hz A B ↦ by
    rw [← siteLiftMatrix_siteGlGen]
    change graphProdMatrix _ * graphProdMatrix _ = graphProdMatrix _ * graphProdMatrix _
    rw [graphProdMatrix_mul, graphProdMatrix_mul]; congr 1; ext w
    by_cases hzw : w = z; · subst hzw; simp [hz]
    simp [hzw]
  have hcomm_H : edgeHamiltonian x y * rest = rest * edgeHamiltonian x y := by
    rw [edgeHamiltonian_of_ne hxy]; simp only [mul_sum, sum_mul, mul_sub, sub_mul]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ congrArg₂ (· - ·) ?_ ?_ <;>
      rw [mul_assoc, ← hcomm_z (Or.inr rfl), ← mul_assoc, ← hcomm_z (Or.inl rfl), mul_assoc]
  rw [hfac, ← mul_assoc, edgeHamiltonian_transpose_mul_prod_siteBulkDualityMatrix hxy,
    mul_assoc, hcomm_H, ← mul_assoc]

/-- Pointwise bulk generator duality on `stirringDualityFunc`. -/
theorem edgeGeneratorLinear_stirringDualityFunc (ρ : V → Fin (N - 1) → ℝ) (x y : V)
    (n : StirringConfig V N ν) (ξ : DualConfig V N ν) :
    edgeGeneratorLinear x y (fun m ↦ stirringDualityFunc ρ m ξ) n =
      dualEdgeGeneratorLinear x y (fun η ↦ stirringDualityFunc ρ n η) ξ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [edgeGeneratorLinear_apply, dualEdgeGeneratorLinear_apply]
  have : NeZero N := ⟨hN⟩
  set w : ℝ := ∏ z : V, ∏ a : Fin (N - 1), ρ z a ^ ξ.extra z a
  set D : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ := graphBulkDualityMatrix
  have hD : ∀ m q : StirringConfig V N ν, stirringDualityFunc ρ m ⟨q, ξ.extra⟩ = w * D m q :=
    fun m q ↦ by
      rw [stirringDualityFunc_apply, prod_mul_distrib, mul_comm,
        show D = graphBulkDualityMatrix from rfl, graphBulkDualityMatrix_def]
      exact congrArg (w * ·) (prod_congr rfl fun z _ ↦ (siteBulkDualityMatrix_apply _ _).symm)
  have hbulk : (edgeGeneratorMatrix (N := N) (ν := ν) x y * D) n ξ.bulk =
      (D * (edgeGeneratorMatrix (N := N) (ν := ν) x y)ᵀ) n ξ.bulk := by
    have h := congrArg (fun M ↦ M n ξ.bulk)
      (edgeHamiltonian_transpose_mul_graphBulkDualityMatrix (N := N) (ν := ν) x y)
    rwa [edgeHamiltonian_eq_transpose, transpose_transpose] at h
  have hL : (edgeGeneratorMatrix (N := N) (ν := ν) x y * D) n ξ.bulk =
      edgeGeneratorLinear x y (fun m ↦ D m ξ.bulk) n := by
    rw [← edgeGeneratorMatrix_mulVec_apply]; rfl
  have hR : (D * (edgeGeneratorMatrix (N := N) (ν := ν) x y)ᵀ) n ξ.bulk =
      edgeGeneratorLinear x y (fun q ↦ D n q) ξ.bulk := by
    rw [← edgeGeneratorMatrix_mulVec_apply]; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [dualEdgeGeneratorLinear_eq_edgeGeneratorLinear_bulk,
    show (fun m ↦ stirringDualityFunc ρ m ξ) = w • fun m ↦ D m ξ.bulk from funext fun m ↦ hD m _,
    show (fun q ↦ stirringDualityFunc ρ n ⟨q, ξ.extra⟩) = w • fun q ↦ D n q from
      funext fun q ↦ hD n q,
    map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hL, hbulk, hR]

end BulkDuality

/-! ### 5. Step 3: Hadamard formula and boundary reservoir duality -/

private lemma exp_neg_mul_mul_exp_of_comm3_eq_zero {S : Type*} [Fintype S] [DecidableEq S]
    (A B : Matrix S S ℝ)
    (hC₃ : B * (B * (B * A - A * B) - (B * A - A * B) * B) -
      (B * (B * A - A * B) - (B * A - A * B) * B) * B = 0) :
    NormedSpace.exp (-B) * A * NormedSpace.exp B =
      A - (B * A - A * B) + (1 / 2 : ℝ) • (B * (B * A - A * B) - (B * A - A * B) * B) := by
  open scoped Matrix.Norms.Operator in
  set C₁ := B * A - A * B; set C₂ := B * C₁ - C₁ * B
  let g : ℝ → Matrix S S ℝ := fun t ↦ A - t • C₁ + (t ^ 2 / 2) • C₂
  let F : ℝ → Matrix S S ℝ := fun t ↦ NormedSpace.exp (t • B) * g t * NormedSpace.exp (t • (-B))
  have hF : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hg : HasDerivAt g (-C₁ + t • C₂) t := by
      refine (((hasDerivAt_const t A).sub ((hasDerivAt_id t).smul_const C₁)).add
        (((hasDerivAt_pow 2 t).div_const 2).smul_const C₂)).congr_deriv ?_
      rw [zero_sub, one_smul, show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by push_cast; ring]
    refine (((Matrix.hasDerivAt_exp_smul B t).mul hg).mul
      (Matrix.hasDerivAt_exp_smul_left (-B) t)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    have hBg : B * g t - g t * B = C₁ - t • C₂ := by
      dsimp only [g]; simp only [mul_add, mul_sub, add_mul, sub_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc]
      have hsub : (B * A - t • (B * C₁) + (t ^ 2 / 2) • (B * C₂)) -
          (A * B - t • (C₁ * B) + (t ^ 2 / 2) • (C₂ * B)) =
          C₁ - t • C₂ + (t ^ 2 / 2) • (B * C₂ - C₂ * B) := by
        dsimp only [C₁, C₂]; simp only [smul_sub]; abel
      rw [hsub, hC₃, smul_zero, add_zero]
    have hmid : B * g t + (-C₁ + t • C₂) - g t * B = 0 := by
      rw [show B * g t + (-C₁ + t • C₂) - g t * B = (B * g t - g t * B) + (-C₁ + t • C₂) by abel,
        hBg]; abel
    calc (NormedSpace.exp (t • B) * B * g t + NormedSpace.exp (t • B) * (-C₁ + t • C₂)) *
            NormedSpace.exp (t • (-B)) +
          NormedSpace.exp (t • B) * g t * (-B * NormedSpace.exp (t • (-B)))
      _ = NormedSpace.exp (t • B) * (B * g t + (-C₁ + t • C₂) - g t * B) *
            NormedSpace.exp (t • (-B)) := by
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]; abel
      _ = 0 := by rw [hmid, mul_zero, zero_mul]
  have h10 : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun t ↦ (hF t).differentiableAt) (fun t ↦ (hF t).deriv) 1 0
  have hexp_inv : NormedSpace.exp (-B) * NormedSpace.exp B = 1 := by
    simpa using (Matrix.exp_add_smul B (-1) 1).symm
  have hF0 : F 0 = A := by simp [F, g]
  have hF1 : F 1 = NormedSpace.exp B * (A - C₁ + (1 / 2 : ℝ) • C₂) * NormedSpace.exp (-B) := by
    simp [F, g]
  rw [hF1, hF0] at h10
  calc NormedSpace.exp (-B) * A * NormedSpace.exp B
    _ = (NormedSpace.exp (-B) * NormedSpace.exp B) * (A - C₁ + (1 / 2 : ℝ) • C₂) *
          (NormedSpace.exp (-B) * NormedSpace.exp B) := by
        conv_lhs => rw [← h10]
        simp only [mul_assoc]
    _ = A - C₁ + (1 / 2 : ℝ) • C₂ := by rw [hexp_inv, one_mul, mul_one]

section BoundaryDuality
variable {N ν : ℕ}

private lemma siteRaisingSum_comm_siteGlGen [NeZero N] (C D : Fin N) :
    siteRaisingSum (N := N) (ν := ν) * siteGlGen C D - siteGlGen C D * siteRaisingSum =
      (if C = holeIdx N then ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) D else 0) -
        (if D ≠ holeIdx N then siteGlGen C (holeIdx N) else 0) := by
  rw [siteRaisingSum_def, sum_mul, mul_sum, ← sum_sub_distrib]
  simp only [siteGlGen_comm, sum_sub_distrib]; congr 1
  · by_cases hC : C = holeIdx N <;> simp [hC]
  · rcases eq_speciesIdx_or_eq_holeIdx D with ⟨d, rfl⟩ | rfl
    · simp only [speciesIdx_ne_holeIdx, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [sum_eq_single d]
      · simp
      · intro a _ had
        simp [show speciesIdx a ≠ speciesIdx d from fun h ↦ had (speciesIdx_injective h)]
      · exact fun hd ↦ (hd (mem_univ d)).elim
    · simp [speciesIdx_ne_holeIdx]

/-- Exact Hadamard conjugation formula for $\exp(-E^x) E_{CD} \exp(E^x)$. -/
theorem exp_neg_siteRaisingSum_mul_siteGlGen_mul_exp [NeZero N] (C D : Fin N) :
    NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) * siteGlGen C D *
        NormedSpace.exp siteRaisingSum =
      siteGlGen C D - (if C = holeIdx N then ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) D else 0) +
        (if D ≠ holeIdx N then siteGlGen C (holeIdx N) else 0) -
        (if C = holeIdx N ∧ D ≠ holeIdx N then siteRaisingSum else 0) := by
  set B := siteRaisingSum (N := N) (ν := ν)
  have hC₂ : B * (B * siteGlGen C D - siteGlGen C D * B) -
        (B * siteGlGen C D - siteGlGen C D * B) * B =
      ((-2 : ℝ) • if C = holeIdx N ∧ D ≠ holeIdx N then B else 0) := by
    rw [siteRaisingSum_comm_siteGlGen, mul_sub, sub_mul, sub_sub_sub_comm]
    have h1 : B * (if C = holeIdx N then ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) D else 0) -
        (if C = holeIdx N then ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) D else 0) * B =
        -(if C = holeIdx N ∧ D ≠ holeIdx N then B else 0) := by
      by_cases hC : C = holeIdx N
      · subst hC; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_sum, sum_mul, ← sum_sub_distrib]
        dsimp only [B]; simp_rw [siteRaisingSum_comm_siteGlGen]
        by_cases hD : D = holeIdx N <;> simp [hD, speciesIdx_ne_holeIdx, siteRaisingSum_def]
      · simp [hC]
    have h2 : B * (if D ≠ holeIdx N then siteGlGen C (holeIdx N) else 0) -
        (if D ≠ holeIdx N then siteGlGen C (holeIdx N) else 0) * B =
        if C = holeIdx N ∧ D ≠ holeIdx N then B else 0 := by
      by_cases hD : D ≠ holeIdx N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hD h, siteRaisingSum_comm_siteGlGen]
        by_cases hC : C = holeIdx N <;> simp [hC, hD, B, siteRaisingSum_def]
      · simp [hD]
    rw [h1, h2]
    ext r s; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hC₃ : B * (B * (B * siteGlGen C D - siteGlGen C D * B) -
        (B * siteGlGen C D - siteGlGen C D * B) * B) -
      (B * (B * siteGlGen C D - siteGlGen C D * B) -
        (B * siteGlGen C D - siteGlGen C D * B) * B) * B = 0 := by
    rw [hC₂]; by_cases hCD : C = holeIdx N ∧ D ≠ holeIdx N <;>
      simp [hCD, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [exp_neg_mul_mul_exp_of_comm3_eq_zero _ _ hC₃, hC₂, siteRaisingSum_comm_siteGlGen, smul_smul]
  ext r s; by_cases hCD : C = holeIdx N ∧ D ≠ holeIdx N <;>
    simp [hCD, Matrix.sub_apply, Matrix.add_apply] <;> ring

/-- Hadamard conjugation of $\sum_{A,B=1}^N \alpha_A^x (E_{BA} - E_{BB})$. -/
theorem exp_neg_siteRaisingSum_mul_sum_siteGlGen [NeZero N] (αx : Fin N → ℝ) :
    NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
        (∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen B A - siteGlGen B B)) *
        NormedSpace.exp siteRaisingSum =
      ∑ a : Fin (N - 1), (αx (speciesIdx a) • siteGlGen (holeIdx N) (speciesIdx a) -
        totalReservoirRate αx • siteGlGen (speciesIdx a) (speciesIdx a)) := by
  have hexp_inv : NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
      NormedSpace.exp siteRaisingSum = 1 := by
    simpa using (Matrix.exp_add_smul (siteRaisingSum (N := N) (ν := ν)) (-1) 1).symm
  have hcol : ∀ A : Fin N,
      ∑ B : Fin N, NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) * siteGlGen B A *
          NormedSpace.exp siteRaisingSum =
        siteGlGen (holeIdx N) A +
          if A ≠ holeIdx N then siteGlGen (holeIdx N) (holeIdx N) else 0 := fun A ↦ by
    simp_rw [exp_neg_siteRaisingSum_mul_siteGlGen_mul_exp]; simp only [sum_sub_distrib,
      sum_add_distrib]
    have h1 : (∑ B : Fin N, if B = holeIdx N then
        ∑ a : Fin (N - 1), siteGlGen (ν := ν) (speciesIdx a) A else 0) =
        ∑ a : Fin (N - 1), siteGlGen (speciesIdx a) A := by simp
    have h2 : (∑ B : Fin N, if B = holeIdx N ∧ A ≠ holeIdx N then
        siteRaisingSum (N := N) (ν := ν) else 0) =
        if A ≠ holeIdx N then siteRaisingSum else 0 := by by_cases hA : A ≠ holeIdx N <;> simp [hA]
    rw [h1, h2, sum_fin_eq_sum_speciesIdx_add_holeIdx (fun B ↦ siteGlGen B A)]
    by_cases hA : A ≠ holeIdx N
    · simp only [hA, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [sum_fin_eq_sum_speciesIdx_add_holeIdx (fun B ↦ siteGlGen B (holeIdx N)),
        ← siteRaisingSum_def]; abel
    · simp [hA]
  have hdiag : NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
      (∑ B : Fin N, siteGlGen B B) * NormedSpace.exp siteRaisingSum =
      ∑ B : Fin N, siteGlGen B B := by
    rw [sum_siteGlGen_diag, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, hexp_inv]
  have hexpand : NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
        (∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen B A - siteGlGen B B)) *
        NormedSpace.exp siteRaisingSum =
      ∑ A : Fin N, αx A •
        ((∑ B : Fin N, NormedSpace.exp (-siteRaisingSum) * siteGlGen B A *
            NormedSpace.exp siteRaisingSum) -
          NormedSpace.exp (-siteRaisingSum) * (∑ B : Fin N, siteGlGen B B) *
            NormedSpace.exp siteRaisingSum) := by
    simp only [← smul_sum, sum_sub_distrib, mul_sum, sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_sub, sub_mul]
  rw [hexpand]; simp_rw [hcol, hdiag]
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx, totalReservoirRate_apply,
    sum_fin_eq_sum_speciesIdx_add_holeIdx αx]
  ext r s; simp only [speciesIdx_ne_holeIdx, ne_eq, not_false_eq_true, ↓reduceIte,
    not_true_eq_false, add_zero, sum_fin_eq_sum_speciesIdx_add_holeIdx (fun B ↦ siteGlGen B B),
    Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    add_mul, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]; ring

/-- Single-site reservoir Hamiltonian $\sum_{A,B=1}^N \alpha_A^x (E_{AB} - E_{BB})$. -/
noncomputable def singleSiteHamiltonian (αx : Fin N → ℝ) :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  ∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen A B - siteGlGen B B)

theorem singleSiteHamiltonian_def (αx : Fin N → ℝ) : singleSiteHamiltonian (ν := ν) αx =
    ∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen A B - siteGlGen B B) := by rfl

/-- Single-site boundary intertwining
$H_x^T d_x = d_x \sum_{a=1}^{N-1} (\alpha_a^x E_{Na} - |\alpha^x| E_{aa})$. -/
theorem singleSiteHamiltonian_transpose_mul_siteBulkDualityMatrix [NeZero N] (αx : Fin N → ℝ) :
    (singleSiteHamiltonian (ν := ν) αx)ᵀ * siteBulkDualityMatrix =
      siteBulkDualityMatrix * ∑ a : Fin (N - 1),
        (αx (speciesIdx a) • siteGlGen (holeIdx N) (speciesIdx a) -
          totalReservoirRate αx • siteGlGen (speciesIdx a) (speciesIdx a)) := by
  have hR : (singleSiteHamiltonian (ν := ν) αx)ᵀ * siteRevMatrix =
      siteRevMatrix * ∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen B A - siteGlGen B B) := by
    rw [singleSiteHamiltonian_def, transpose_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_; rw [transpose_sum, sum_mul, mul_sum]
    exact sum_congr rfl fun B _ ↦ by
      rw [transpose_smul, transpose_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul,
        mul_sub, siteGlGen_transpose_mul_siteRevMatrix, siteGlGen_transpose_mul_siteRevMatrix]
  have hexp : NormedSpace.exp (siteRaisingSum (N := N) (ν := ν)) *
      NormedSpace.exp (-siteRaisingSum) = 1 := by
    simpa using (Matrix.exp_add_smul (siteRaisingSum (N := N) (ν := ν)) 1 (-1)).symm
  rw [siteBulkDualityMatrix_def, ← mul_assoc, hR, ← exp_neg_siteRaisingSum_mul_sum_siteGlGen]
  calc siteRevMatrix * (∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen B A - siteGlGen B B)) *
          NormedSpace.exp siteRaisingSum
    _ = siteRevMatrix * (NormedSpace.exp siteRaisingSum * NormedSpace.exp (-siteRaisingSum)) *
          (∑ A : Fin N, ∑ B : Fin N, αx A • (siteGlGen B A - siteGlGen B B)) *
          NormedSpace.exp siteRaisingSum := by rw [hexp, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- Normalized density form $H_x^T d_x = d_x |\alpha^x| \sum_{a=1}^{N-1} (\rho_a^x E_{Na} - E_{aa})$
when $|\alpha^x| \neq 0$. -/
theorem singleSiteHamiltonian_transpose_mul_siteBulkDualityMatrix_of_ne_zero [NeZero N]
    {αx : Fin N → ℝ} (htot : totalReservoirRate αx ≠ 0) :
    (singleSiteHamiltonian (ν := ν) αx)ᵀ * siteBulkDualityMatrix =
      siteBulkDualityMatrix * (totalReservoirRate αx • ∑ a : Fin (N - 1),
        (reservoirDensity αx (speciesIdx a) • siteGlGen (holeIdx N) (speciesIdx a) -
          siteGlGen (speciesIdx a) (speciesIdx a))) := by
  rw [singleSiteHamiltonian_transpose_mul_siteBulkDualityMatrix, smul_sum]
  exact congrArg _ (sum_congr rfl fun a _ ↦ by
    rw [smul_sub, smul_smul, reservoirDensity_apply, mul_div_cancel₀ _ htot])

/-- Pointwise boundary reservoir generator duality on `stirringDualityFunc`. -/
theorem siteGeneratorLinear_stirringDualityFunc {V : Type*} [Fintype V] [DecidableEq V] [NeZero N]
    {α : V → Fin N → ℝ} {x : V} (hα : ∀ A : Fin N, 0 ≤ α x A)
    (n : StirringConfig V N ν) (ξ : DualConfig V N ν) :
    siteGeneratorLinear α x
        (fun m ↦ stirringDualityFunc (fun z a ↦ reservoirDensity (α z) (speciesIdx a)) m ξ) n =
      dualSiteGeneratorLinear α x
        (fun η ↦ stirringDualityFunc (fun z a ↦ reservoirDensity (α z) (speciesIdx a)) n η) ξ := by
  let ρ : V → Fin (N - 1) → ℝ := fun z a ↦ reservoirDensity (α z) (speciesIdx a)
  by_cases htot : totalReservoirRate (α x) = 0
  · simp [siteGeneratorLinear_apply, dualSiteGeneratorLinear_apply,
      fun A ↦ (sum_eq_zero_iff_of_nonneg fun B _ ↦ hα B).mp htot A (mem_univ A)]
  · set other : ℝ := ∏ z ∈ univ.erase x,
      singleSiteDualityFactor (n z) (ξ.bulk z) * ∏ a : Fin (N - 1), ρ z a ^ ξ.extra z a
    set dM : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ := siteBulkDualityMatrix
    have hsplit : ∀ (p q : SiteOccupation N ν) (qu : Fin (N - 1) → ℕ),
        stirringDualityFunc ρ (Function.update n x p)
          ⟨Function.update ξ.bulk x q, Function.update ξ.extra x qu⟩ =
          other * (dM p q * extraSiteDualityBra (ρ x) (extraSiteKet qu)) := fun p q qu ↦ by
      rw [stirringDualityFunc_apply, ← mul_prod_erase univ _ (mem_univ x)]; dsimp only
      rw [Function.update_self, Function.update_self, Function.update_self,
        ← siteBulkDualityMatrix_apply, ← extraSiteDualityBra_extraSiteKet]
      have hr : (∏ z ∈ univ.erase x,
          singleSiteDualityFactor (Function.update n x p z) (Function.update ξ.bulk x q z) *
            ∏ a : Fin (N - 1), ρ z a ^ Function.update ξ.extra x qu z a) = other :=
        prod_congr rfl fun z hz ↦ by
          have hzx := ne_of_mem_erase hz
          rw [Function.update_of_ne hzx, Function.update_of_ne hzx, Function.update_of_ne hzx]
      rw [hr, mul_comm]
    have hsplit_m : ∀ p : SiteOccupation N ν, stirringDualityFunc ρ (Function.update n x p) ξ =
        other * (dM p (ξ.bulk x) * extraSiteDualityBra (ρ x) (extraSiteKet (ξ.extra x))) :=
      fun p ↦ by simpa using hsplit p (ξ.bulk x) (ξ.extra x)
    have hself : stirringDualityFunc ρ n ξ =
        other * (dM (n x) (ξ.bulk x) * extraSiteDualityBra (ρ x) (extraSiteKet (ξ.extra x))) := by
      simpa using hsplit_m (n x)
    have hL : siteGeneratorLinear α x (fun m ↦ stirringDualityFunc ρ m ξ) n =
        other * ((((singleSiteHamiltonian (ν := ν) (α x))ᵀ * dM) (n x) (ξ.bulk x)) *
          extraSiteDualityBra (ρ x) (extraSiteKet (ξ.extra x))) := by
      have hexp_mat : (((singleSiteHamiltonian (ν := ν) (α x))ᵀ * dM) (n x) (ξ.bulk x)) =
          ∑ A : Fin N, ∑ B : Fin N, α x A *
            (((siteGlGen (ν := ν) A B - siteGlGen (ν := ν) B B)ᵀ * dM) (n x) (ξ.bulk x)) := by
        rw [singleSiteHamiltonian_def, transpose_sum, sum_mul, Matrix.sum_apply]
        refine sum_congr rfl fun A _ ↦ ?_; rw [transpose_sum, sum_mul, Matrix.sum_apply]
        exact sum_congr rfl fun B _ ↦ by
          rw [transpose_smul, Algebra.smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
      rw [siteGeneratorLinear_apply, hexp_mat, sum_mul, mul_sum]
      refine sum_congr rfl fun A _ ↦ ?_; rw [sum_mul, mul_sum]; refine sum_congr rfl fun B _ ↦ ?_
      have hin : (((siteGlGen (ν := ν) A B - siteGlGen (ν := ν) B B)ᵀ * dM) (n x) (ξ.bulk x)) =
          (n x B : ℝ) * (dM (siteTransfer (n x) A B) (ξ.bulk x) - dM (n x) (ξ.bulk x)) := by
        rw [transpose_sub, sub_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp [transpose_apply, siteGlGen_apply, mul_sub]
      have hrep : replaceSite n x A B = Function.update n x (siteTransfer (n x) A B) := by
        ext z; by_cases hzx : z = x <;> simp [hzx]
      rw [hin, hrep, hsplit_m, hself]; ring
    change _ = dualSiteGeneratorLinear α x (fun η ↦ stirringDualityFunc ρ n η) ξ
    rw [hL, show dM = siteBulkDualityMatrix from rfl,
      singleSiteHamiltonian_transpose_mul_siteBulkDualityMatrix_of_ne_zero htot]
    have hmat : (siteBulkDualityMatrix * (totalReservoirRate (α x) • ∑ a : Fin (N - 1),
          (ρ x a • siteGlGen (holeIdx N) (speciesIdx a) -
            siteGlGen (speciesIdx a) (speciesIdx a)))) (n x) (ξ.bulk x) =
        totalReservoirRate (α x) * ∑ a : Fin (N - 1), (ξ.bulk x (speciesIdx a) : ℝ) *
          (ρ x a * dM (n x) (siteTransfer (ξ.bulk x) (holeIdx N) (speciesIdx a)) -
            dM (n x) (ξ.bulk x)) := by
      rw [Algebra.mul_smul_comm, Matrix.smul_apply, smul_eq_mul, mul_sum, Matrix.sum_apply]
      refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
      rw [mul_sub, Matrix.sub_apply, Algebra.mul_smul_comm, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.mul_apply]
      simp only [siteGlGen_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
        siteTransfer_self]; dsimp only [dM]; ring
    rw [hmat, dualSiteGeneratorLinear_apply]
    have hR : ∀ a : Fin (N - 1), (ξ.bulk x (speciesIdx a) : ℝ) *
          (stirringDualityFunc ρ n (dualAbsorbSite ξ x a) - stirringDualityFunc ρ n ξ) =
        other * ((ξ.bulk x (speciesIdx a) : ℝ) *
          (ρ x a * dM (n x) (siteTransfer (ξ.bulk x) (holeIdx N) (speciesIdx a)) -
            dM (n x) (ξ.bulk x)) *
          extraSiteDualityBra (ρ x) (extraSiteKet (ξ.extra x))) := fun a ↦ by
      by_cases hpos : 0 < ξ.bulk x (speciesIdx a)
      · have habs : dualAbsorbSite ξ x a =
            ⟨Function.update ξ.bulk x (siteTransfer (ξ.bulk x) (holeIdx N) (speciesIdx a)),
              Function.update ξ.extra x (Function.update (ξ.extra x) a (ξ.extra x a + 1))⟩ := by
          ext z c; · by_cases hzx : z = x <;> simp [dualAbsorbSite_bulk_of_pos hpos, hzx]
          simp [dualAbsorbSite_extra_of_pos hpos]
        have hshift : extraSiteDualityBra (ρ x)
            (extraSiteKet (Function.update (ξ.extra x) a (ξ.extra x a + 1))) =
            ρ x a * extraSiteDualityBra (ρ x) (extraSiteKet (ξ.extra x)) := by
          rw [← extraSiteCreation_extraSiteKet]
          exact LinearMap.congr_fun (extraSiteDualityBra_comp_extraSiteCreation (ρ x) a) _
        have hη := hsplit (n x) (siteTransfer (ξ.bulk x) (holeIdx N) (speciesIdx a))
          (Function.update (ξ.extra x) a (ξ.extra x a + 1))
        simp only [Function.update_eq_self] at hη; rw [habs, hη, hself, hshift]; ring
      · simp [Nat.eq_zero_of_not_pos hpos]
    simp_rw [hR]; rw [mul_sum, mul_sum, sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

end BoundaryDuality

/-! ### 6. Full absorbing duality, reversible expectation, and finite-sector NESS bridge -/

section MainResults
variable {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}

/-- Generator absorbing duality between the open multispecies stirring process on $\Omega$ and the
dual stirring process with absorbing extra-sites on $\widetilde{\Omega}$. -/
theorem thm_absorbing_duality_generator [NeZero N] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) {α : V → Fin N → ℝ} (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A)
    (n : StirringConfig V N ν) (ξ : DualConfig V N ν) :
    stirringGeneratorLinear G ω Γ α
        (fun m ↦ stirringDualityFunc (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) m ξ) n =
      dualStirringGeneratorLinear G ω Γ α
        (fun η ↦ stirringDualityFunc (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) n η) ξ := by
  rw [stirringGeneratorLinear_apply, dualStirringGeneratorLinear_apply]; congr 1
  · refine sum_congr rfl fun e _ ↦ congrArg (ω e * ·) ?_
    induction e using Sym2.ind with
    | _ x y => exact edgeGeneratorLinear_stirringDualityFunc _ _ _ _ _
  · exact sum_congr rfl fun x _ ↦ congrArg (Γ x * ·)
      (siteGeneratorLinear_stirringDualityFunc (hα x) n ξ)

private lemma sum_siteMultinomialPMF_mul_singleSiteDualityFactor [NeZero N] (ρ : Fin N → ℝ)
    (ξx : SiteOccupation N ν) :
    ∑ nx : SiteOccupation N ν, siteMultinomialPMF ν ρ nx * singleSiteDualityFactor nx ξx =
      (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξx (speciesIdx a)) *
        (∑ A : Fin N, ρ A) ^ ξx (holeIdx N) := by
  let m₀ : ℕ := ξx (holeIdx N)
  let addSp : SiteOccupation N m₀ → SiteOccupation N ν := fun k ↦
    { count := fun A ↦ k A + if A = holeIdx N then 0 else ξx A
      sum_count := by
        rw [sum_add_distrib, k.sum_count, sum_fin_eq_sum_speciesIdx_add_holeIdx]
        simp only [speciesIdx_ne_holeIdx, ↓reduceIte, add_zero]
        have h := ξx.sum_count; rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at h; dsimp [m₀]; omega }
  have hsub : ∑ nx : SiteOccupation N ν,
        siteMultinomialPMF ν ρ nx * singleSiteDualityFactor nx ξx =
      ∑ nx ∈ univ.filter (fun nx : SiteOccupation N ν ↦
        ∀ a : Fin (N - 1), ξx (speciesIdx a) ≤ nx (speciesIdx a)),
        siteMultinomialPMF ν ρ nx * singleSiteDualityFactor nx ξx := by
    refine (sum_subset (filter_subset _ _) fun nx _ hnot ↦ ?_).symm
    simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at hnot
    rcases hnot with ⟨a, hlt⟩; rw [singleSiteDualityFactor_eq_zero_of_lt hlt, mul_zero]
  rw [hsub, ← sum_siteMultinomialPMF m₀ ρ, mul_sum]
  refine (Finset.sum_bij (fun (k : SiteOccupation N m₀) _ ↦ addSp k) ?_ ?_ ?_ ?_).symm
  · intro k _; simp [addSp]
  · intro k₁ _ k₂ _ hEq; ext A
    have hA := congrArg (fun q : SiteOccupation N ν ↦ q A) hEq; dsimp [addSp] at hA; omega
  · intro nx hnx; simp only [mem_filter, mem_univ, true_and] at hnx
    have hsum_sub : (∑ a : Fin (N - 1), (nx (speciesIdx a) - ξx (speciesIdx a))) +
        nx (holeIdx N) = m₀ := by
      have hadd : (∑ a : Fin (N - 1), (nx (speciesIdx a) - ξx (speciesIdx a))) +
          ∑ a : Fin (N - 1), ξx (speciesIdx a) = ∑ a : Fin (N - 1), nx (speciesIdx a) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hnx a)
      have hn := nx.sum_count; have hξ := ξx.sum_count
      rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at hn hξ; dsimp [m₀]; omega
    refine ⟨⟨fun A ↦ if A = holeIdx N then nx A else nx A - ξx A, by
      rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]; simpa [speciesIdx_ne_holeIdx] using hsum_sub⟩,
      mem_univ _, ?_⟩
    ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
    · have hle := hnx a; dsimp [addSp]; simp only [speciesIdx_ne_holeIdx, ↓reduceIte]; omega
    · dsimp [addSp]; simp
  · intro k _
    have hle : ∀ a : Fin (N - 1), ξx (speciesIdx a) ≤ addSp k (speciesIdx a) := fun a ↦ by
      dsimp [addSp]; simp [speciesIdx_ne_holeIdx]
    rw [siteMultinomialPMF_eq_factorial_div, siteMultinomialPMF_eq_factorial_div,
      singleSiteDualityFactor_eq_factorial_ratio hle, ← siteOccupation_hole_eq,
      prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A ↦ ((addSp k A).factorial : ℝ)),
      prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A ↦ ρ A ^ addSp k A),
      prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A ↦ ((k A).factorial : ℝ)),
      prod_fin_eq_prod_speciesIdx_mul_holeIdx (fun A ↦ ρ A ^ k A)]
    have hpow : (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ addSp k (speciesIdx a)) =
        (∏ a : Fin (N - 1), ρ (speciesIdx a) ^ k (speciesIdx a)) *
          ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξx (speciesIdx a) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun a _ ↦ by dsimp [addSp]; simp [speciesIdx_ne_holeIdx, pow_add]
    simp_rw [show ∀ a : Fin (N - 1), addSp k (speciesIdx a) - ξx (speciesIdx a) = k (speciesIdx a)
      from fun a ↦ by dsimp [addSp]; simp [speciesIdx_ne_holeIdx]]
    rw [show addSp k (holeIdx N) = k (holeIdx N) by dsimp [addSp]; simp, hpow,
      Finset.prod_div_distrib]
    have hp1 : (ν.factorial : ℝ) ≠ 0 := by positivity
    have hp2 : (∏ a : Fin (N - 1), ((addSp k (speciesIdx a)).factorial : ℝ)) ≠ 0 :=
      (prod_pos fun a _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hp3 : (∏ a : Fin (N - 1), ((k (speciesIdx a)).factorial : ℝ)) ≠ 0 :=
      (prod_pos fun a _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hp4 : ((k (holeIdx N)).factorial : ℝ) ≠ 0 := by positivity
    dsimp only [m₀]; field_simp

/-- Expectation of `stirringDualityFunc` under the homogeneous reversible product multinomial
distribution $\mu_{\mathrm{rev}}$. -/
theorem remark_reversible_expectation_duality [NeZero N] {ρ : Fin N → ℝ} (hρ : IsProbDist ρ)
    (ξ : DualConfig V N ν) :
    ∑ n : StirringConfig V N ν,
        reversibleMeasurePMF ν ρ n * stirringDualityFunc (fun _ a ↦ ρ (speciesIdx a)) n ξ =
      ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ dualTotalSpeciesCount ξ a := by
  simp_rw [reversibleMeasurePMF_def, stirringDualityFunc_apply, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun x nx ↦ siteMultinomialPMF ν ρ nx *
    (singleSiteDualityFactor nx (ξ.bulk x) * ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξ.extra x a)]
  have hsite : ∀ x : V, (∑ nx : SiteOccupation N ν, siteMultinomialPMF ν ρ nx *
        (singleSiteDualityFactor nx (ξ.bulk x) *
          ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξ.extra x a)) =
      ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ (ξ.bulk x (speciesIdx a) + ξ.extra x a) := fun x ↦ by
    have hpull : (∑ nx : SiteOccupation N ν, siteMultinomialPMF ν ρ nx *
          (singleSiteDualityFactor nx (ξ.bulk x) *
            ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξ.extra x a)) =
        (∑ nx : SiteOccupation N ν,
          siteMultinomialPMF ν ρ nx * singleSiteDualityFactor nx (ξ.bulk x)) *
          ∏ a : Fin (N - 1), ρ (speciesIdx a) ^ ξ.extra x a := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, sum_siteMultinomialPMF_mul_singleSiteDualityFactor, hρ.sum_eq_one, one_pow, mul_one,
      ← prod_mul_distrib]
    exact prod_congr rfl fun a _ ↦ (pow_add _ _ _).symm
  simp_rw [hsite]; rw [prod_comm]
  exact prod_congr rfl fun a _ ↦ by
    rw [prod_pow_eq_pow_sum, dualTotalSpeciesCount_apply, sum_add_distrib]

/-- Countable dual edge rate kernel on `DualConfig V N ν`. -/
noncomputable def dualEdgeRateKernel (x y : V) (ξ η : DualConfig V N ν) : ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    if η = dualSwapSites ξ x y A B then (ξ.bulk x A : ℝ) * (ξ.bulk y B : ℝ) else 0
private lemma dualEdgeRateKernel_symm (x y : V) :
    dualEdgeRateKernel (N := N) (ν := ν) x y = dualEdgeRateKernel y x := by
  ext ξ η; simp only [dualEdgeRateKernel]; rw [sum_comm]
  exact sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ by
    rw [dualSwapSites_comm ξ x y A B, mul_comm]
/-- Undirected dual edge rate kernel on `DualConfig V N ν`. -/
noncomputable def dualSym2EdgeRateKernel (e : Sym2 V) : DualConfig V N ν → DualConfig V N ν → ℝ :=
  Sym2.lift ⟨dualEdgeRateKernel (N := N) (ν := ν), dualEdgeRateKernel_symm⟩ e
/-- Countable dual site absorption rate kernel on `DualConfig V N ν`. -/
noncomputable def dualSiteRateKernel [NeZero N] (α : V → Fin N → ℝ) (x : V)
    (ξ η : DualConfig V N ν) : ℝ := ∑ a : Fin (N - 1), if η = dualAbsorbSite ξ x a then
      totalReservoirRate (α x) * (ξ.bulk x (speciesIdx a) : ℝ) else 0
/-- Full countable jump rate kernel of the dual stirring process on `DualConfig V N ν`. -/
noncomputable def dualStirringRateKernel [NeZero N] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) (ξ η : DualConfig V N ν) : ℝ :=
  (∑ e ∈ G.edgeFinset, ω e * dualSym2EdgeRateKernel e ξ η) +
    ∑ x : V, Γ x * dualSiteRateKernel α x ξ η
private lemma dualSym2EdgeRateKernel_nonneg (e : Sym2 V) (ξ η : DualConfig V N ν) :
    0 ≤ dualSym2EdgeRateKernel e ξ η := by
  induction e using Sym2.ind with | _ x y =>
    change 0 ≤ dualEdgeRateKernel x y ξ η
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
private lemma dualSiteRateKernel_nonneg [NeZero N] {α : V → Fin N → ℝ} {x : V}
    (hα : ∀ A : Fin N, 0 ≤ α x A) (ξ η : DualConfig V N ν) : 0 ≤ dualSiteRateKernel α x ξ η :=
  sum_nonneg fun _ _ ↦ by
    split_ifs; · exact mul_nonneg (sum_nonneg fun A _ ↦ hα A) (Nat.cast_nonneg _)
    exact le_rfl

/-- Finite-sector Markov generator matrix on `DualSector V N ν c`. -/
noncomputable def dualSectorGeneratorMatrix [NeZero N] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    Matrix (DualSector V N ν c) (DualSector V N ν c) ℝ :=
  sectorJumpGenerator (dualStirringRateKernel G ω Γ α)
theorem dualSectorGeneratorMatrix_def [NeZero N] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) (c : Fin (N - 1) → ℕ) :
    dualSectorGeneratorMatrix (ν := ν) G ω Γ α c =
      sectorJumpGenerator (dualStirringRateKernel G ω Γ α) := by rfl
/-- `dualSectorGeneratorMatrix` satisfies `Matrix.IsMarkovGenerator` for nonnegative rates. -/
theorem isMarkovGenerator_dualSectorGeneratorMatrix [NeZero N] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hω : ∀ e ∈ G.edgeFinset, 0 ≤ ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A) (c : Fin (N - 1) → ℕ) :
    (dualSectorGeneratorMatrix (ν := ν) G ω Γ α c).IsMarkovGenerator :=
  isMarkovGenerator_sectorJumpGenerator fun u v _ ↦ add_nonneg
    (sum_nonneg fun e he ↦ mul_nonneg (hω e he) (dualSym2EdgeRateKernel_nonneg e u.1 v.1))
    (sum_nonneg fun x _ ↦ mul_nonneg (hΓ x) (dualSiteRateKernel_nonneg (hα x) u.1 v.1))

/-- Action of `dualSectorGeneratorMatrix` on restricted observables agrees pointwise with
`dualStirringGeneratorLinear`. -/
theorem dualSectorGeneratorMatrix_mulVec_apply [NeZero N] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) (c : Fin (N - 1) → ℕ)
    (f : DualConfig V N ν → ℝ) (u : DualSector V N ν c) :
    (dualSectorGeneratorMatrix G ω Γ α c *ᵥ (f ∘ Subtype.val)) u =
      dualStirringGeneratorLinear G ω Γ α f u.1 := by
  have hedge : ∀ x y : V,
      jumpGenerator (fun u' v' : DualSector V N ν c ↦ dualEdgeRateKernel x y u'.1 v'.1)
        (f ∘ Subtype.val) u = dualEdgeGeneratorLinear x y f u.1 := fun x y ↦ by
    have hsec := sectorJumpGenerator_mulVec_apply
      (P := fun ξ : DualConfig V N ν ↦ ∀ a : Fin (N - 1), dualTotalSpeciesCount ξ a = c a)
      (fun ξ (p : Fin N × Fin N) ↦ (ξ.bulk x p.1 : ℝ) * (ξ.bulk y p.2 : ℝ))
      (fun ξ p ↦ dualSwapSites ξ x y p.1 p.2) (fun ξ p hP hr _ a ↦ by
        rw [dualTotalSpeciesCount_dualSwapSites
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0]))
          (Nat.pos_of_ne_zero fun h0 ↦ hr (by simp [h0])), hP a]) f u
    rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply] at hsec
    have hK : (fun u' v' : DualSector V N ν c ↦ dualEdgeRateKernel x y u'.1 v'.1) =
        fun u' v' ↦ ∑ p : Fin N × Fin N, if v'.1 = dualSwapSites u'.1 x y p.1 p.2 then
          (u'.1.bulk x p.1 : ℝ) * (u'.1.bulk y p.2 : ℝ) else 0 :=
      funext fun u' ↦ funext fun v' ↦ (Fintype.sum_prod_type fun p : Fin N × Fin N ↦
        if v'.1 = dualSwapSites u'.1 x y p.1 p.2 then
          (u'.1.bulk x p.1 : ℝ) * (u'.1.bulk y p.2 : ℝ) else 0).symm
    rw [hK, hsec, Fintype.sum_prod_type, dualEdgeGeneratorLinear_apply]
  have hsite : ∀ x : V,
      jumpGenerator (fun u' v' : DualSector V N ν c ↦ dualSiteRateKernel α x u'.1 v'.1)
        (f ∘ Subtype.val) u = dualSiteGeneratorLinear α x f u.1 := fun x ↦ by
    have hsec := sectorJumpGenerator_mulVec_apply
      (P := fun ξ : DualConfig V N ν ↦ ∀ a : Fin (N - 1), dualTotalSpeciesCount ξ a = c a)
      (fun ξ a ↦ totalReservoirRate (α x) * (ξ.bulk x (speciesIdx a) : ℝ))
      (fun ξ a ↦ dualAbsorbSite ξ x a)
      (fun ξ a hP _ _ b ↦ by rw [dualTotalSpeciesCount_dualAbsorbSite, hP b]) f u
    rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply] at hsec
    dsimp only [dualSiteRateKernel]; rw [hsec, dualSiteGeneratorLinear_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [dualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply,
    jumpGenerator_apply, dualStirringGeneratorLinear_apply]
  simp only [dualStirringRateKernel, add_mul, sum_add_distrib, sum_mul]; congr 1
  · rw [sum_comm]; refine sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
      simp only [dualSym2EdgeRateKernel, Sym2.lift_mk, dualSym2EdgeGeneratorLinear_mk, ← hedge x y,
        jumpGenerator_apply, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  · rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
    simp only [← hsite x, jumpGenerator_apply, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sector duality matrix $D_{\mathbf{c}}(n, u) = D(n, u.1)$. -/
noncomputable def dualSectorDualityMatrix (ρ : V → Fin (N - 1) → ℝ) (c : Fin (N - 1) → ℕ) :
    Matrix (StirringConfig V N ν) (DualSector V N ν c) ℝ :=
  Matrix.of fun n u ↦ stirringDualityFunc ρ n u.1
omit [DecidableEq V] in
@[simp, grind =] theorem dualSectorDualityMatrix_apply (ρ : V → Fin (N - 1) → ℝ)
    (c : Fin (N - 1) → ℕ) (n : StirringConfig V N ν) (u : DualSector V N ν c) :
    dualSectorDualityMatrix ρ c n u = stirringDualityFunc ρ n u.1 := by rfl

/-- Finite-sector matrix operator duality `ProbabilityTheory.IsDualOperator` between
`stirringGeneratorMatrix` and `dualSectorGeneratorMatrix`. -/
theorem isDualOperator_stirringGeneratorMatrix_dualSectorGeneratorMatrix [NeZero N]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) {α : V → Fin N → ℝ}
    (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A) (c : Fin (N - 1) → ℕ) :
    IsDualOperator (stirringGeneratorMatrix (ν := ν) G ω Γ α)
      (dualSectorGeneratorMatrix (ν := ν) G ω Γ α c)
      (dualSectorDualityMatrix (ν := ν) (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) c) := by
  rw [isDualOperator_iff_mulVec_eq]; intro n u
  simp only [dualSectorDualityMatrix_apply, stirringGeneratorMatrix_mulVec_apply]
  change _ = (dualSectorGeneratorMatrix G ω Γ α c *ᵥ
    (stirringDualityFunc (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) n ∘ Subtype.val)) u
  rw [dualSectorGeneratorMatrix_mulVec_apply]; exact thm_absorbing_duality_generator G ω Γ hα n u.1

/-- Continuous-time Markov semigroup expectation duality `ProbabilityTheory.IsExpectationDual`
between `stirringGeneratorMatrix` and `dualSectorGeneratorMatrix`. -/
theorem isExpectationDual_exp_stirringGeneratorMatrix_dualSector [NeZero N] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ω : Sym2 V → ℝ) (Γ : V → ℝ) {α : V → Fin N → ℝ}
    (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A) (c : Fin (N - 1) → ℕ) :
    IsExpectationDual (fun t : ℝ ↦ NormedSpace.exp (t • stirringGeneratorMatrix (ν := ν) G ω Γ α))
      (fun t : ℝ ↦ NormedSpace.exp (t • dualSectorGeneratorMatrix (ν := ν) G ω Γ α c))
      (dualSectorDualityMatrix (ν := ν) (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) c) :=
  isExpectationDual_exp_smul
    (isDualOperator_stirringGeneratorMatrix_dualSectorGeneratorMatrix G ω Γ hα c)
end MainResults

/-- Finite set of bulk-voided (absorbing) dual configurations in `DualSector V N ν c`. -/
noncomputable def dualSectorAbsorbingFinset (V : Type*) [Fintype V] [DecidableEq V] (N ν : ℕ)
    [NeZero N] (c : Fin (N - 1) → ℕ) : Finset (DualSector V N ν c) :=
  univ.filter fun u ↦ IsDualAbsorbed u.1

section AbsorbingBridge
variable {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} [NeZero N]

@[simp, grind =] theorem mem_dualSectorAbsorbingFinset_iff {c : Fin (N - 1) → ℕ}
    (u : DualSector V N ν c) : u ∈ dualSectorAbsorbingFinset V N ν c ↔ IsDualAbsorbed u.1 := by
  simp [dualSectorAbsorbingFinset]
/-- Every row of `dualSectorGeneratorMatrix` indexed by `dualSectorAbsorbingFinset` vanishes. -/
theorem dualSectorGeneratorMatrix_eq_zero_of_mem_absorbing (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) (α : V → Fin N → ℝ) {c : Fin (N - 1) → ℕ}
    {u : DualSector V N ν c} (hu : u ∈ dualSectorAbsorbingFinset V N ν c)
    (v : DualSector V N ν c) : dualSectorGeneratorMatrix G ω Γ α c u v = 0 := by
  let f : DualConfig V N ν → ℝ := fun ξ ↦ if ξ = v.1 then 1 else 0
  have hf : f ∘ Subtype.val = Pi.single v (1 : ℝ) := by
    ext w; simp [f, Pi.single_apply, Subtype.ext_iff]
  have hmv := dualSectorGeneratorMatrix_mulVec_apply G ω Γ α c f u
  rw [hf, dualStirringGeneratorLinear_eq_zero_of_isDualAbsorbed G ω Γ α f
    ((mem_dualSectorAbsorbingFinset_iff u).mp hu)] at hmv
  simpa [mulVec, dotProduct, Pi.single_apply] using hmv

private def bulkParticleCount {W : Type*} [Fintype W] {M μ : ℕ} (ξ : DualConfig W M μ) : ℕ :=
  ∑ x : W, ∑ a : Fin (M - 1), ξ.bulk x (speciesIdx a)
private lemma exists_reachablePosRate_bulkParticleCount_lt_along_walk {G : SimpleGraph V}
    [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ} {c : Fin (N - 1) → ℕ}
    (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A) {x₀ : V}
    (hΓ₀ : 0 < Γ x₀) (htot₀ : 0 < totalReservoirRate (α x₀)) (a : Fin (N - 1)) :
    ∀ {y : V}, G.Walk y x₀ → ∀ u : DualSector V N ν c, 0 < u.1.bulk y (speciesIdx a) →
      ∃ u' : DualSector V N ν c, ReachablePosRate (dualSectorGeneratorMatrix G ω Γ α c) u u' ∧
        bulkParticleCount u'.1 < bulkParticleCount u.1
  | _, SimpleGraph.Walk.nil, u, hy => by
    let u' : DualSector V N ν c := ⟨dualAbsorbSite u.1 x₀ a,
      fun b ↦ (dualTotalSpeciesCount_dualAbsorbSite u.1 x₀ a b).trans (u.2 b)⟩
    have hne : u ≠ u' := fun hEq ↦ by
      have hextra := congrArg (fun w : DualSector V N ν c ↦ w.1.extra x₀ a) hEq
      simp only [u', dualAbsorbSite_extra_of_pos hy, Function.update_self] at hextra; omega
    have hrate : 0 < dualSectorGeneratorMatrix G ω Γ α c u u' := by
      rw [dualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_of_ne _ hne]
      have hedge_nn : 0 ≤ ∑ e ∈ G.edgeFinset, ω e * dualSym2EdgeRateKernel e u.1 u'.1 :=
        sum_nonneg fun e he ↦ mul_nonneg (hω e he).le (dualSym2EdgeRateKernel_nonneg e u.1 u'.1)
      have hterm : totalReservoirRate (α x₀) * (u.1.bulk x₀ (speciesIdx a) : ℝ) ≤
          dualSiteRateKernel α x₀ u.1 u'.1 := by
        dsimp only [dualSiteRateKernel]
        refine le_trans (by simp [u']) (single_le_sum (fun b _ ↦ ?_) (mem_univ a))
        split_ifs; · exact mul_nonneg htot₀.le (Nat.cast_nonneg _)
        exact le_rfl
      exact add_pos_of_nonneg_of_pos hedge_nn (lt_of_lt_of_le
        (mul_pos hΓ₀ (lt_of_lt_of_le (mul_pos htot₀ (Nat.cast_pos.mpr hy)) hterm))
        (single_le_sum (fun z _ ↦ mul_nonneg (hΓ z) (dualSiteRateKernel_nonneg (hα z) u.1 u'.1))
          (mem_univ x₀)))
    refine ⟨u', Relation.ReflTransGen.single ⟨hne, hrate⟩, ?_⟩; unfold bulkParticleCount
    have hrest : (∑ z ∈ univ.erase x₀, ∑ b : Fin (N - 1), u'.1.bulk z (speciesIdx b)) =
        ∑ z ∈ univ.erase x₀, ∑ b : Fin (N - 1), u.1.bulk z (speciesIdx b) :=
      sum_congr rfl fun z hz ↦ by simp [u', dualAbsorbSite_bulk_of_pos hy, ne_of_mem_erase hz]
    rw [← add_sum_erase univ (fun z ↦ ∑ b : Fin (N - 1), u'.1.bulk z (speciesIdx b)) (mem_univ x₀),
      ← add_sum_erase univ (fun z ↦ ∑ b : Fin (N - 1), u.1.bulk z (speciesIdx b)) (mem_univ x₀),
      hrest, ← add_sum_erase univ (fun b ↦ u'.1.bulk x₀ (speciesIdx b)) (mem_univ a),
      ← add_sum_erase univ (fun b ↦ u.1.bulk x₀ (speciesIdx b)) (mem_univ a)]
    have hsp_rest : (∑ b ∈ univ.erase a, u'.1.bulk x₀ (speciesIdx b)) =
        ∑ b ∈ univ.erase a, u.1.bulk x₀ (speciesIdx b) := sum_congr rfl fun b hb ↦ by
      have hba : speciesIdx b ≠ speciesIdx a := fun h ↦ ne_of_mem_erase hb (speciesIdx_injective h)
      rw [show u'.1.bulk x₀ (speciesIdx b) =
          siteTransfer (u.1.bulk x₀) (holeIdx N) (speciesIdx a) (speciesIdx b) by
            simp [u', dualAbsorbSite_bulk_of_pos hy],
        siteTransfer_apply_of_pos hy]; simp [hba, speciesIdx_ne_holeIdx b]
    have hsp_a : u'.1.bulk x₀ (speciesIdx a) = u.1.bulk x₀ (speciesIdx a) - 1 := by
      rw [show u'.1.bulk x₀ (speciesIdx a) =
          siteTransfer (u.1.bulk x₀) (holeIdx N) (speciesIdx a) (speciesIdx a) by
            simp [u', dualAbsorbSite_bulk_of_pos hy],
        siteTransfer_apply_of_pos hy]; simp [speciesIdx_ne_holeIdx a]
    rw [hsp_rest, hsp_a]; omega
  | _, SimpleGraph.Walk.cons (u := w) (v := z) hadj q, u, hw => by
    by_cases hz : 0 < u.1.bulk z (speciesIdx a)
    · exact exists_reachablePosRate_bulkParticleCount_lt_along_walk hω hΓ hα hΓ₀ htot₀ a q u hz
    · have hz0 : u.1.bulk z (speciesIdx a) = 0 := Nat.eq_zero_of_not_pos hz
      have hν_pos : 0 < ν := lt_of_lt_of_le hw (siteOccupation_le (u.1.bulk w) (speciesIdx a))
      obtain ⟨B, -, hzB⟩ := Finset.sum_pos_iff.mp
        (by rw [(u.1.bulk z).sum_count]; exact hν_pos : 0 < ∑ B : Fin N, u.1.bulk z B)
      let u₁ : DualSector V N ν c := ⟨dualSwapSites u.1 w z (speciesIdx a) B,
        fun b ↦ (dualTotalSpeciesCount_dualSwapSites hw hzB b).trans (u.2 b)⟩
      have hu₁_z : 0 < u₁.1.bulk z (speciesIdx a) := by
        rw [dualSwapSites_bulk, swapSites_right u.1.bulk hadj.ne]; exact siteTransfer_pos hzB
      have hne : u ≠ u₁ := fun hEq ↦ by
        have hval := congrArg (fun r : DualSector V N ν c ↦ r.1.bulk z (speciesIdx a)) hEq; omega
      have hmem : s(w, z) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      have hrate : 0 < dualSectorGeneratorMatrix G ω Γ α c u u₁ := by
        rw [dualSectorGeneratorMatrix_def, sectorJumpGenerator_def, jumpRateMatrix_of_ne _ hne]
        have hsite_nn : 0 ≤ ∑ x : V, Γ x * dualSiteRateKernel α x u.1 u₁.1 :=
          sum_nonneg fun x _ ↦ mul_nonneg (hΓ x) (dualSiteRateKernel_nonneg (hα x) u.1 u₁.1)
        have hterm : (u.1.bulk w (speciesIdx a) : ℝ) * (u.1.bulk z B : ℝ) ≤
            dualSym2EdgeRateKernel s(w, z) u.1 u₁.1 := by
          change _ ≤ dualEdgeRateKernel w z u.1 u₁.1; dsimp only [dualEdgeRateKernel]
          refine (le_trans (by simp [u₁]) (single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
            (mem_univ B))).trans (single_le_sum
              (f := fun A ↦ ∑ B' : Fin N, if u₁.1 = dualSwapSites u.1 w z A B' then
                (u.1.bulk w A : ℝ) * (u.1.bulk z B' : ℝ) else 0)
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (mem_univ (speciesIdx a)))
        exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le
          (mul_pos (hω s(w, z) hmem)
            (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hw) (Nat.cast_pos.mpr hzB)) hterm))
          (single_le_sum (fun e he ↦ mul_nonneg (hω e he).le
            (dualSym2EdgeRateKernel_nonneg e u.1 u₁.1)) hmem)) hsite_nn
      have hcnt : bulkParticleCount u₁.1 = bulkParticleCount u.1 := by
        unfold bulkParticleCount
        rw [sum_comm, sum_comm (f := fun x b ↦ u.1.bulk x (speciesIdx b))]
        exact sum_congr rfl fun b _ ↦ by
          simp only [u₁, dualSwapSites_bulk]; exact sum_swapSites_eq_of_pos hw hzB (speciesIdx b)
      obtain ⟨u', hreach, hlt⟩ :=
        exists_reachablePosRate_bulkParticleCount_lt_along_walk hω hΓ hα hΓ₀ htot₀ a q u₁ hu₁_z
      exact ⟨u', (Relation.ReflTransGen.single ⟨hne, hrate⟩).trans hreach, hlt.trans_eq hcnt⟩

/-- Every configuration in `DualSector V N ν c` reaches `dualSectorAbsorbingFinset V N ν c` along
strictly positive jump rates on any connected finite graph with positive conductances and an
active reservoir. -/
theorem exists_reachablePosRate_dualSectorAbsorbingFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e) (hΓ : ∀ x : V, 0 ≤ Γ x)
    (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    {c : Fin (N - 1) → ℕ} (u : DualSector V N ν c) :
    ∃ v ∈ dualSectorAbsorbingFinset V N ν c,
      ReachablePosRate (dualSectorGeneratorMatrix G ω Γ α c) u v := by
  obtain ⟨x₀, hΓ₀, htot₀⟩ := hex
  suffices ∀ K : ℕ, ∀ u : DualSector V N ν c, bulkParticleCount u.1 ≤ K →
      ∃ v ∈ dualSectorAbsorbingFinset V N ν c,
        ReachablePosRate (dualSectorGeneratorMatrix G ω Γ α c) u v from
    this (bulkParticleCount u.1) u le_rfl
  intro K; induction K with
  | zero =>
    intro u hK; have h0 : bulkParticleCount u.1 = 0 := Nat.eq_zero_of_le_zero hK
    refine ⟨u, (mem_dualSectorAbsorbingFinset_iff u).mpr
      ((isDualAbsorbed_iff u.1).mpr fun x a ↦ ?_), Relation.ReflTransGen.refl⟩
    have hx := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp h0 x (mem_univ x)
    exact (sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hx a (mem_univ a)
  | succ K ih =>
    intro u hK; by_cases hpos : 0 < bulkParticleCount u.1
    · obtain ⟨y, -, hy⟩ := Finset.sum_pos_iff.mp hpos
      obtain ⟨a, -, hya⟩ := Finset.sum_pos_iff.mp hy; obtain ⟨p⟩ := hG y x₀
      obtain ⟨u', hstep, hlt⟩ :=
        exists_reachablePosRate_bulkParticleCount_lt_along_walk hω hΓ hα hΓ₀ htot₀ a p u hya
      obtain ⟨v, hv, hv_reach⟩ := ih u' (Nat.le_of_lt_succ (hlt.trans_le hK))
      exact ⟨v, hv, hstep.trans hv_reach⟩
    · exact ih u ((Nat.eq_zero_of_not_pos hpos) ▸ Nat.zero_le K)

/-- Stationary expectation of `stirringDualityFunc` under `stirringNESS` equals the expectation
over the finite-sector absorption distribution `absorbingLimitProb` supported on
`dualSectorAbsorbingFinset`. -/
theorem stirringNESS_duality_eq_sum_absorbingLimitProb_dualSector {G : SimpleGraph V}
    [DecidableRel G.Adj] {ω : Sym2 V → ℝ} {Γ : V → ℝ} {α : V → Fin N → ℝ}
    (hG : G.Connected) (hω : ∀ e ∈ G.edgeFinset, 0 < ω e)
    (hΓ : ∀ x : V, 0 ≤ Γ x) (hα : ∀ (x : V) (A : Fin N), 0 ≤ α x A)
    (hex : ∃ x₀ : V, 0 < Γ x₀ ∧ 0 < totalReservoirRate (α x₀))
    {c : Fin (N - 1) → ℕ} (u₀ : DualSector V N ν c) :
    ∑ n : StirringConfig V N ν, stirringNESS G ω Γ α n *
        stirringDualityFunc (fun x a ↦ reservoirDensity (α x) (speciesIdx a)) n u₀.1 =
      ∑ v ∈ dualSectorAbsorbingFinset V N ν c,
        absorbingLimitProb (dualSectorGeneratorMatrix G ω Γ α c) u₀ v *
          ∏ x : V, ∏ a : Fin (N - 1),
            reservoirDensity (α x) (speciesIdx a) ^ v.1.extra x a := by
  let n₀ : StirringConfig V N ν := fun _ ↦ allHolesOccupation N ν
  have hbridge := stirringNESS_duality_eq_sum_absorbingLimitProb hG hω hΓ hα hex
    (isDualOperator_stirringGeneratorMatrix_dualSectorGeneratorMatrix (ν := ν) G ω Γ hα c) n₀ u₀
    (isMarkovGenerator_dualSectorGeneratorMatrix G (fun e he ↦ (hω e he).le) hΓ hα c)
    (fun v hv w ↦ dualSectorGeneratorMatrix_eq_zero_of_mem_absorbing G ω Γ α hv w)
    (exists_reachablePosRate_dualSectorAbsorbingFinset hG hω hΓ hα hex)
  simp only [dualSectorDualityMatrix_apply] at hbridge
  rw [hbridge]; exact sum_congr rfl fun v hv ↦ congrArg (_ * ·)
    (stirringDualityFunc_of_isDualAbsorbed _ n₀ ((mem_dualSectorAbsorbingFinset_iff v).mp hv))

end AbsorbingBridge

end Papers.arxiv_2312_15532
