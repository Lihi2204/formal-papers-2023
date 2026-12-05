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

public import Papers.arxiv_2308_02733.StabilityAndDataDriven
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Data-Driven Variable-Moment Fluid Closures and $m_0 = 1$ Loss Formula

This module formalizes the Section 6 data-driven Hamiltonian closure framework from J. W. Burby,
*"Variable-moment fluid closures with Hamiltonian structure"* (`arXiv:2308.02733v1`), including
moment-consistent centered distribution models $\mathcal{F}_0$, exact binomial formula derivation
for the raw moments of the fiber-shifted distribution $\tau_{\psi*} \mathcal{F}_0(\bm{\mu})$ via
Lebesgue translation invariance and index symmetrization, the $m_0 = 1$ Hamiltonian vector field
$X_{\mathcal{H}}$ derived from the $m_0 = 1$ Poisson bracket `{F, H}_1` by integration by parts,
and the explicit $m_0 = 1$ optimization loss $S(W)$. All theorems are proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».IsMomentConsistent`,
  `Papers.«arxiv-2308.02733».pushforwardTauShiftDensity`: moment consistency of a centered model
  $\mathcal{F}_0 : \mathcal{M}_0^{m_0} \to C^*(P)$ and pushforward along $\tau_\psi$.
* `Papers.«arxiv-2308.02733».kineticMoment_pushforwardTauShift_eq_binomialRawMoment`,
  `Papers.«arxiv-2308.02733».candidateMoment_eq_binomialRawMoment`: proof of Eq.
  `\eqref{binomial_formula}` from `\eqref{candidate_moments}` via translation invariance and
  subset-permutation counting.
* `Papers.«arxiv-2308.02733».m1PoissonBracket`, `Papers.«arxiv-2308.02733».m1GeneralHVF`,
  `Papers.«arxiv-2308.02733».m1PoissonBracket_eq_pairing_m1GeneralHVF`: $m_0 = 1$ Poisson
  bracket Eq. `(448)` and derivation of the Hamiltonian vector field $X_{\mathcal{H}}$ (lines
  670–672) via spatial integration by parts.
* `Papers.«arxiv-2308.02733».closureLoss`,
  `Papers.«arxiv-2308.02733».closureLoss_m1_eq_explicit`: general forward-Euler moment-matching
  loss $S(W)$ (line 656) and its explicit $m_0 = 1$ integral expansion (lines 676–678).

## Source correspondence

* Section 4, Eq. `\eqref{bracket:m1}` (line 448): $m_0 = 1$ Poisson bracket $\{F, G\}_1$.
* Section 6, lines 627–679: parametric energy $\mathcal{H}_W$, consistent models $\mathcal{F}_0$,
  candidate moments Eq. (18), ground-truth moments Eq. (19), loss
  $S(W)$, binomial expansion Eq. (20), $m_0 = 1$ Hamiltonian vector field, and
  explicit $m_0 = 1$ loss formula.
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff

/-! ### Moment-Consistent Models and Pushforward Binomial Formula -/

/-- A centered distribution model $\mathcal{F}_0 : \mathcal{M}_0^{m_0} \to C^*(P)$ is
moment-consistent if its degree-$k$ momentum moments agree with $\mu^k$ for all $0 \le k \le m_0$.
(Uses the genuine $dp$ momentum integral `kineticMoment`, repairing the line 637 `dq` typo.) -/
def IsMomentConsistent {N m₀ : ℕ}
    (F₀ : FluidMomentVec N 0 m₀ → PhaseSpace N → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ m₀) (μ : FluidMomentVec N 0 m₀) (idx : Fin k → Fin N)
    (q : ConfigSpace N),
    kineticMoment k (F₀ μ) idx q = (μ ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩⟩).val idx q

@[simp, grind =]
theorem isMomentConsistent_iff {N m₀ : ℕ}
    (F₀ : FluidMomentVec N 0 m₀ → PhaseSpace N → ℝ) :
    IsMomentConsistent F₀ ↔
      ∀ (k : ℕ) (hk : k ≤ m₀) (μ : FluidMomentVec N 0 m₀) (idx : Fin k → Fin N)
        (q : ConfigSpace N),
        kineticMoment k (F₀ μ) idx q = (μ ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩⟩).val idx q :=
  Iff.rfl

/-- Pushforward $(\tau_{\psi *} f)(q, p) = f(\tau_\psi^{-1}(q, p)) = f(q, p + \nabla\psi(q))$
of a phase-space density $f$ under the fiber translation
$\tau_\psi(q, p) = (q, p - \nabla\psi(q))$. -/
noncomputable def pushforwardTauShiftDensity {N : ℕ} (ψ : ConfigSpaceFunc N)
    (f : PhaseSpace N → ℝ) : PhaseSpace N → ℝ :=
  fun z ↦ f ((tauShift ψ).symm z)

theorem pushforwardTauShiftDensity_def {N : ℕ} (ψ : ConfigSpaceFunc N)
    (f : PhaseSpace N → ℝ) :
    pushforwardTauShiftDensity ψ f = fun z ↦ f ((tauShift ψ).symm z) := rfl

@[simp, grind =]
theorem pushforwardTauShiftDensity_apply {N : ℕ} (ψ : ConfigSpaceFunc N)
    (f : PhaseSpace N → ℝ) (q p : ConfigSpace N) :
    pushforwardTauShiftDensity ψ f (q, p) = f (q, p + configGrad ψ q) := rfl

private theorem prod_sub_finset_eq_powerset {k : ℕ} (a b : Fin k → ℝ) :
    (∏ i : Fin k, (a i - b i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, b i) * (∏ j ∈ Finset.univ \ S, a j) := by
  have hsub : (∏ i : Fin k, (a i - b i)) = ∏ i : Fin k, ((-b i) + a i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hprod : (∏ i ∈ S, (-b i)) = (-1 : ℝ) ^ S.card * (∏ i ∈ S, b i) := by
    have hneg : ∀ i : Fin k, -b i = (-1 : ℝ) * b i := fun i ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod]

private theorem sum_powerset_eq_sum_powersetCard {k : ℕ} (F : Finset (Fin k) → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, F S) =
      ∑ ℓ ∈ Finset.range (k + 1), ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ, F S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp [Finset.mem_powersetCard]
  · intro S hS
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc
      S.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.mem_powerset.mp hS)
      _ = k := by simp

private theorem perm_partition_by_image {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (F : Equiv.Perm (Fin k) → ℝ) :
    (∑ σ : Equiv.Perm (Fin k), F σ) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ,
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
          (fun σ ↦ Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ i)) Finset.univ = S), F σ := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun σ : Equiv.Perm (Fin k) ↦
      Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ i)) Finset.univ)
    (t := (Finset.univ : Finset (Fin k)).powersetCard ℓ)]
  intro σ _
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_univ, Fintype.card_fin]
  exact Fin.castLE_injective hℓ (σ.injective hab)

private theorem card_sdiff_univ {k ℓ : ℕ} {S : Finset (Fin k)} (hS : S.card = ℓ) :
    ((Finset.univ : Finset (Fin k)) \ S).card = k - ℓ := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]

private noncomputable def permConjByOrderIso {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) :
    (Equiv.Perm (Fin ℓ) × Equiv.Perm (Fin (k - ℓ))) → Equiv.Perm (Fin k) :=
  fun ⟨α, β⟩ ↦
    let eL : Fin ℓ ≃ S := (S.orderIsoOfFin hS).toEquiv
    let eR : Fin (k - ℓ) ≃ ((Finset.univ : Finset (Fin k)) \ S : Finset (Fin k)) :=
      (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin (card_sdiff_univ hS)).toEquiv
    let eSum : Fin ℓ ⊕ Fin (k - ℓ) ≃ Fin k :=
      finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hℓ)).toEquiv
    let eDisj : (↥S ⊕ ↥((Finset.univ : Finset (Fin k)) \ S)) ≃ Fin k :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩
          else Sum.inr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
        left_inv := by
          rintro (⟨x, hx⟩ | ⟨x, hx⟩)
          · simp [hx]
          · have hx' : x ∉ S := (Finset.mem_sdiff.mp hx).2
            simp [hx']
        right_inv := by
          intro x
          by_cases hx : x ∈ S <;> simp [hx] }
    eSum.symm.trans (((α.trans eL).sumCongr (β.trans eR)).trans eDisj)

private theorem permConjByOrderIso_castLE {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) (α : Equiv.Perm (Fin ℓ))
    (β : Equiv.Perm (Fin (k - ℓ))) (i : Fin ℓ) :
    permConjByOrderIso hℓ S hS (α, β) (Fin.castLE hℓ i) =
      ((S.orderIsoOfFin hS).toEquiv (α i)).1 := by
  have hi : Fin.castLE hℓ i = Fin.cast (Nat.add_sub_of_le hℓ) (finSumFinEquiv (Sum.inl i)) :=
    Fin.ext rfl
  simp [permConjByOrderIso, hi]

private theorem permConjByOrderIso_natAdd {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) (α : Equiv.Perm (Fin ℓ))
    (β : Equiv.Perm (Fin (k - ℓ))) (j : Fin (k - ℓ)) :
    permConjByOrderIso hℓ S hS (α, β) (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j)) =
      ((((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin (card_sdiff_univ hS)).toEquiv
        (β j)).1 := by
  have hj : Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j) =
      Fin.cast (Nat.add_sub_of_le hℓ) (finSumFinEquiv (Sum.inr j)) := Fin.ext rfl
  simp [permConjByOrderIso, hj]

private theorem permConjByOrderIso_injective {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) :
    Injective (permConjByOrderIso hℓ S hS) := by
  classical
  let eL : Fin ℓ ≃ S := (S.orderIsoOfFin hS).toEquiv
  let eR : Fin (k - ℓ) ≃ ((Finset.univ : Finset (Fin k)) \ S : Finset (Fin k)) :=
    (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin (card_sdiff_univ hS)).toEquiv
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  have hL : α₁ = α₂ := by
    ext1 i
    have hi := Equiv.congr_fun h (Fin.castLE hℓ i)
    rw [permConjByOrderIso_castLE, permConjByOrderIso_castLE] at hi
    exact eL.injective (Subtype.ext hi)
  have hR : β₁ = β₂ := by
    ext1 j
    have hj := Equiv.congr_fun h (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j))
    rw [permConjByOrderIso_natAdd, permConjByOrderIso_natAdd] at hj
    exact eR.injective (Subtype.ext hj)
  exact Prod.ext hL hR

private theorem permConjByOrderIso_image_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) (α : Equiv.Perm (Fin ℓ))
    (β : Equiv.Perm (Fin (k - ℓ))) :
    Finset.image (fun i : Fin ℓ ↦ permConjByOrderIso hℓ S hS (α, β) (Fin.castLE hℓ i))
      Finset.univ = S := by
  let eL : Fin ℓ ≃ S := (S.orderIsoOfFin hS).toEquiv
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [permConjByOrderIso_castLE]
    exact (eL (α i)).2
  · intro hx
    refine ⟨α.symm (eL.symm ⟨x, hx⟩), ?_⟩
    rw [permConjByOrderIso_castLE]
    simp [eL]

private theorem card_perm_fiber_eq_factorial_mul {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (S : Finset (Fin k)) (hS : S.card = ℓ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter
      (fun σ ↦ Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ i)) Finset.univ = S)).card =
      ℓ.factorial * (k - ℓ).factorial := by
  classical
  let eL : Fin ℓ ≃ S := (S.orderIsoOfFin hS).toEquiv
  let hSc : ((Finset.univ : Finset (Fin k)) \ S).card = k - ℓ := card_sdiff_univ hS
  let eR : Fin (k - ℓ) ≃ ((Finset.univ : Finset (Fin k)) \ S : Finset (Fin k)) :=
    (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin hSc).toEquiv
  let fib := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
    (fun σ ↦ Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ i)) Finset.univ = S)
  let toFib : (Equiv.Perm (Fin ℓ) × Equiv.Perm (Fin (k - ℓ))) → fib :=
    fun p ↦ ⟨permConjByOrderIso hℓ S hS p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, permConjByOrderIso_image_eq hℓ S hS p.1 p.2⟩⟩
  have h_inj : Injective toFib := by
    intro p₁ p₂ hp
    exact permConjByOrderIso_injective hℓ S hS (congrArg Subtype.val hp)
  have h_surj : Surjective toFib := by
    rintro ⟨σ, hσ⟩
    have him : Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ i)) Finset.univ = S :=
      (Finset.mem_filter.mp hσ).2
    let fL : Fin ℓ → S := fun i ↦ ⟨σ (Fin.castLE hℓ i), by
      rw [← him]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hfL_inj : Injective fL := fun a b hab ↦
      Fin.castLE_injective hℓ (σ.injective (congrArg Subtype.val hab))
    let α : Equiv.Perm (Fin ℓ) :=
      (Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
        ⟨hfL_inj, by simp [hS]⟩)).trans eL.symm
    let fR : Fin (k - ℓ) → ↥((Finset.univ : Finset (Fin k)) \ S) := fun j ↦
      ⟨σ (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j)), by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩
        rw [← him, Finset.mem_image] at hxS
        rcases hxS with ⟨i, _, hi_eq⟩
        have hidx := congrArg Fin.val (σ.injective hi_eq)
        simp only [Fin.val_castLE, Fin.val_cast, Fin.val_natAdd] at hidx
        omega⟩
    have hfR_inj : Injective fR := fun a b hab ↦ by
      have hval := congrArg Fin.val (σ.injective (congrArg Subtype.val hab))
      simp only [Fin.val_cast, Fin.val_natAdd] at hval
      ext; omega
    let β : Equiv.Perm (Fin (k - ℓ)) :=
      (Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
        ⟨hfR_inj, by rw [Fintype.card_coe, hSc, Fintype.card_fin]⟩)).trans eR.symm
    refine ⟨(α, β), Subtype.ext ?_⟩
    ext y
    by_cases hy : y.1 < ℓ
    · let i : Fin ℓ := ⟨y.1, hy⟩
      have hy_eq : y = Fin.castLE hℓ i := Fin.ext rfl
      rw [hy_eq, permConjByOrderIso_castLE]
      simp [α, eL, fL]
    · let j : Fin (k - ℓ) := ⟨y.1 - ℓ, by omega⟩
      have hy_eq : y = Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j) := by
        ext; simp [j]; omega
      rw [hy_eq, permConjByOrderIso_natAdd]
      simp [β, eR, fR]
  let eqv := Equiv.ofBijective toFib ⟨h_inj, h_surj⟩
  calc
    fib.card = Fintype.card fib := (Fintype.card_coe fib).symm
    _ = Fintype.card (Equiv.Perm (Fin ℓ) × Equiv.Perm (Fin (k - ℓ))) :=
        (Fintype.card_congr eqv).symm
    _ = ℓ.factorial * (k - ℓ).factorial := by
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_fin, Fintype.card_fin]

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

private theorem integral_prod_sub_eq_binomialRawMoment {N k : ℕ}
    (u : Fin N → ℝ) (f : ConfigSpace N → ℝ) (idx : Fin k → Fin N)
    (hf_int : ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (jdx : Fin ℓ → Fin N),
      Integrable (fun p : ConfigSpace N ↦ (∏ b : Fin ℓ, p (jdx b)) * f p))
    (M : ∀ m, (Fin m → Fin N) → ℝ)
    (hM_symm : ∀ m ≤ k, IsSymmetricTensor (M m))
    (hM_eq : ∀ m ≤ k, ∀ (jdx : Fin m → Fin N),
      M m jdx = ∫ p : ConfigSpace N, (∏ b : Fin m, p (jdx b)) * f p) :
    (∫ p : ConfigSpace N, (∏ a : Fin k, (p (idx a) - u (idx a))) * f p) =
      binomialRawMoment u M k idx := by
  have hexp : ∀ p : ConfigSpace N,
      (∏ a : Fin k, (p (idx a) - u (idx a))) * f p =
        ∑ ℓ ∈ Finset.range (k + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ,
            ((-1 : ℝ) ^ ℓ * (∏ a ∈ S, u (idx a))) *
              ((∏ b ∈ Finset.univ \ S, p (idx b)) * f p) := by
    intro p
    rw [prod_sub_finset_eq_powerset (fun a ↦ p (idx a)) (fun a ↦ u (idx a)),
      Finset.sum_mul, sum_powerset_eq_sum_powersetCard]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
    rw [hcard]
    ring
  have hint_S : ∀ ℓ ∈ Finset.range (k + 1),
      ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ,
        Integrable (fun p : ConfigSpace N ↦
          ((-1 : ℝ) ^ ℓ * (∏ a ∈ S, u (idx a))) *
            ((∏ b ∈ Finset.univ \ S, p (idx b)) * f p)) := by
    intro ℓ hℓ S hS
    have hcard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
    have hSc : ((Finset.univ : Finset (Fin k)) \ S).card = k - ℓ := card_sdiff_univ hcard
    let eR := (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin hSc).toEquiv
    have h_prod : ∀ p : ConfigSpace N,
        (∏ b ∈ Finset.univ \ S, p (idx b)) =
          ∏ j : Fin (k - ℓ), p (idx (eR j).1) := by
      intro p
      rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin k)) \ S)]
      exact (Equiv.prod_comp eR (fun b ↦ p (idx b.1))).symm
    refine ((hf_int (k - ℓ) (Nat.sub_le k ℓ) (fun j ↦ idx (eR j).1)).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [h_prod p])).const_mul _
  simp_rw [hexp]
  rw [integral_sum_finset _ fun ℓ hℓ ↦
    integrable_sum_finset _ fun S hS ↦ hint_S ℓ hℓ S hS]
  unfold binomialRawMoment
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [integral_sum_finset _ fun S hS ↦ hint_S ℓ hℓ S hS]
  let termS (S : Finset (Fin k)) : ℝ :=
    if hS : S.card = ℓ then
      (∏ a ∈ S, u (idx a)) *
        M (k - ℓ) (fun j : Fin (k - ℓ) ↦
          idx ((((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin
            (card_sdiff_univ hS)).toEquiv j).1)
    else 0
  have h_term : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ,
      (∫ p : ConfigSpace N,
        ((-1 : ℝ) ^ ℓ * (∏ a ∈ S, u (idx a))) *
          ((∏ b ∈ Finset.univ \ S, p (idx b)) * f p)) =
        (-1 : ℝ) ^ ℓ * termS S := by
    intro S hS
    have hcard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
    have hSc : ((Finset.univ : Finset (Fin k)) \ S).card = k - ℓ := card_sdiff_univ hcard
    let eR := (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin hSc).toEquiv
    have h_prod : ∀ p : ConfigSpace N,
        (∏ b ∈ Finset.univ \ S, p (idx b)) * f p =
          (∏ j : Fin (k - ℓ), p (idx (eR j).1)) * f p := by
      intro p
      congr 1
      rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin k)) \ S)]
      exact (Equiv.prod_comp eR (fun b ↦ p (idx b.1))).symm
    rw [integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall h_prod),
      ← hM_eq (k - ℓ) (Nat.sub_le k ℓ) (fun j ↦ idx (eR j).1)]
    simp only [termS, hcard, ↓reduceDIte]
    ring
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum]
  rw [symmVecPowerProd_of_le u hℓ_le (M (k - ℓ)) idx]
  have hperm := perm_partition_by_image hℓ_le
    (fun σ : Equiv.Perm (Fin k) ↦
      (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ_le i)))) *
        M (k - ℓ) (fun j : Fin (k - ℓ) ↦
          idx (σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j)))))
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard ℓ,
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
        (fun σ ↦ Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ_le i)) Finset.univ = S),
        (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ_le i)))) *
          M (k - ℓ) (fun j : Fin (k - ℓ) ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j))))) =
        ((ℓ.factorial * (k - ℓ).factorial : ℕ) : ℝ) * termS S := by
    intro S hS
    have hcard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
    have hSc : ((Finset.univ : Finset (Fin k)) \ S).card = k - ℓ := card_sdiff_univ hcard
    let eR : Fin (k - ℓ) ≃ ↥((Finset.univ : Finset (Fin k)) \ S) :=
      (((Finset.univ : Finset (Fin k)) \ S).orderIsoOfFin hSc).toEquiv
    have h_const : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter
        (fun σ ↦ Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ_le i)) Finset.univ = S),
        (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ_le i)))) *
          M (k - ℓ) (fun j : Fin (k - ℓ) ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j)))) =
          termS S := by
      intro σ hσ
      have him : Finset.image (fun i : Fin ℓ ↦ σ (Fin.castLE hℓ_le i)) Finset.univ = S :=
        (Finset.mem_filter.mp hσ).2
      have h_u : (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ_le i)))) = ∏ a ∈ S, u (idx a) := by
        rw [← him, Finset.prod_image]
        intro a _ b _ hab
        exact Fin.castLE_injective hℓ_le (σ.injective hab)
      have h_M :
          M (k - ℓ) (fun j : Fin (k - ℓ) ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j)))) =
            M (k - ℓ) (fun j : Fin (k - ℓ) ↦ idx (eR j).1) := by
        let gR : Fin (k - ℓ) → ↥((Finset.univ : Finset (Fin k)) \ S) := fun j ↦
          ⟨σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j)), by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hxS ↦ ?_⟩
            rw [← him, Finset.mem_image] at hxS
            rcases hxS with ⟨i, _, hi_eq⟩
            have hval := congrArg Fin.val (σ.injective hi_eq)
            simp only [Fin.val_castLE, Fin.val_cast, Fin.val_natAdd] at hval
            omega⟩
        have hgR_inj : Injective gR := fun a b hab ↦ by
          have hval := congrArg Fin.val (σ.injective (congrArg Subtype.val hab))
          simp only [Fin.val_cast, Fin.val_natAdd] at hval
          ext; omega
        let τ : Equiv.Perm (Fin (k - ℓ)) :=
          (Equiv.ofBijective gR ((Fintype.bijective_iff_injective_and_card gR).mpr
            ⟨hgR_inj, by rw [Fintype.card_coe, hSc, Fintype.card_fin]⟩)).trans eR.symm
        have hcomp :
            (fun j : Fin (k - ℓ) ↦
              idx (σ (Fin.cast (Nat.add_sub_of_le hℓ_le) (Fin.natAdd ℓ j)))) =
              (fun j : Fin (k - ℓ) ↦ idx (eR j).1) ∘ τ := by
          funext j
          dsimp only [Function.comp_apply, τ, Equiv.trans_apply]
          rw [eR.apply_symm_apply]
          rfl
        rw [hcomp]
        exact hM_symm (k - ℓ) (Nat.sub_le k ℓ) τ (fun j ↦ idx (eR j).1)
      rw [h_u, h_M]
      dsimp only [eR]
      simp only [termS, hcard, ↓reduceDIte]
    rw [Finset.sum_congr rfl h_const, Finset.sum_const,
      card_perm_fiber_eq_factorial_mul hℓ_le S hcard, nsmul_eq_mul]
  rw [hperm, Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  have h_comb : (k.factorial : ℝ) =
      (Nat.choose k ℓ : ℝ) * ((ℓ.factorial * (k - ℓ).factorial : ℕ) : ℝ) := by
    have hNat : k.factorial = k.choose ℓ * (ℓ.factorial * (k - ℓ).factorial) := by
      rw [← Nat.mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial hℓ_le).symm
    exact_mod_cast hNat
  have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_l : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hfac_kl : ((k - ℓ).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - ℓ))
  have hchoose : (Nat.choose k ℓ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hℓ_le).ne'
  calc
    (-1 : ℝ) ^ ℓ * ∑ S ∈ Finset.univ.powersetCard ℓ, termS S
        = (-1 : ℝ) ^ ℓ * (Nat.choose k ℓ : ℝ) *
            ((k.factorial : ℝ)⁻¹ *
              (((ℓ.factorial * (k - ℓ).factorial : ℕ) : ℝ) *
                ∑ S ∈ Finset.univ.powersetCard ℓ, termS S)) := by
          rw [h_comb]
          push_cast
          field_simp [hfac_k, hfac_l, hfac_kl, hchoose]

/-- **Binomial raw-moment formula for pushforward densities (Eq. `\eqref{binomial_formula}`)**:
For any distribution $f$ on $P = \mathbb{R}_q^N \times \mathbb{R}_p^N$ with integrable momentum
moments up to degree $k$ whose raw moment tensors are $\mu^m$ ($m \le k$), the degree-$k$ raw
moment of the fiber-shifted distribution $\tau_{\psi*} f(q, p) = f(q, p + \nabla\psi(q))$ is given
by the exact binomial formula `binomialRawMoment (configGrad ψ q) (fun m idx ↦ μ m idx q) k idx`.
-/
theorem kineticMoment_pushforwardTauShift_eq_binomialRawMoment {N : ℕ}
    (ψ : ConfigSpaceFunc N) (f : PhaseSpace N → ℝ) (k : ℕ) (q : ConfigSpace N)
    (hf_int : ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (jdx : Fin ℓ → Fin N),
      Integrable (fun p : ConfigSpace N ↦ (∏ b : Fin ℓ, p (jdx b)) * f (q, p)))
    (μ : ∀ m, (Fin m → Fin N) → (ConfigSpace N → ℝ))
    (hμ_symm : ∀ m ≤ k, IsSymmetricTensor (fun idx ↦ μ m idx q))
    (hμ_eq : ∀ m ≤ k, ∀ (jdx : Fin m → Fin N),
      kineticMoment m f jdx q = μ m jdx q)
    (idx : Fin k → Fin N) :
    kineticMoment k (pushforwardTauShiftDensity ψ f) idx q =
      binomialRawMoment (configGrad ψ q) (fun m jdx ↦ μ m jdx q) k idx := by
  rw [kineticMoment_apply]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (ConfigSpace N)))
    (fun p : ConfigSpace N ↦
      (∏ a : Fin k, p (idx a)) * pushforwardTauShiftDensity ψ f (q, p))
    (-configGrad ψ q)
  have hfun :
      (fun p : ConfigSpace N ↦
        (∏ a : Fin k, (p + -configGrad ψ q) (idx a)) *
          pushforwardTauShiftDensity ψ f (q, p + -configGrad ψ q)) =
        fun p : ConfigSpace N ↦
          (∏ a : Fin k, (p (idx a) - configGrad ψ q (idx a))) * f (q, p) := by
    funext p
    simp only [pushforwardTauShiftDensity_apply, Pi.add_apply, Pi.neg_apply,
      neg_add_cancel_right]
    rfl
  rw [← hshift, hfun]
  exact integral_prod_sub_eq_binomialRawMoment (configGrad ψ q) (fun p ↦ f (q, p)) idx hf_int
    (fun m jdx ↦ μ m jdx q) hμ_symm
    (fun m hm jdx ↦ by simpa [kineticMoment_apply] using (hμ_eq m hm jdx).symm)

/-- **Candidate evolved moment binomial formula (Eq. `\eqref{candidate_moments}` →
`\eqref{binomial_formula}`, lines 647 & 666)**: For any moment-consistent model $\mathcal{F}_0$ and
integrable $\mathcal{F}_0(\bm{\mu}(\Delta t))$, the candidate degree-$k$ raw moment
$\overline{M}^k(\Delta t)$ of $\tau_{\psi(\Delta t)*} \mathcal{F}_0(\bm{\mu}(\Delta t))$ equals
`binomialRawMoment (configGrad (ψ Δt) q) ... k idx`. -/
theorem candidateMoment_eq_binomialRawMoment {N m₀ : ℕ}
    (F₀ : FluidMomentVec N 0 m₀ → PhaseSpace N → ℝ) (hF₀ : IsMomentConsistent F₀)
    (ψ : ConfigSpaceFunc N) (μ : FluidMomentVec N 0 m₀) (k : ℕ) (hk : k ≤ m₀)
    (q : ConfigSpace N) (idx : Fin k → Fin N)
    (hf_int : ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (jdx : Fin ℓ → Fin N),
      Integrable (fun p : ConfigSpace N ↦ (∏ b : Fin ℓ, p (jdx b)) * F₀ μ (q, p))) :
    kineticMoment k (pushforwardTauShiftDensity ψ (F₀ μ)) idx q =
      binomialRawMoment (configGrad ψ q)
        (fun m jdx ↦ if hm : m ≤ m₀ then
          (μ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩).val jdx q else 0) k idx := by
  have hμ_symm : ∀ m ≤ k, IsSymmetricTensor
      (fun jdx ↦ if hm : m ≤ m₀ then
        (μ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩).val jdx q else 0) := by
    intro m hm σ jdx
    have hmm₀ : m ≤ m₀ := hm.trans hk
    simp only [hmm₀, ↓reduceDIte]
    exact congrFun ((μ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hmm₀⟩⟩).isSymmetric σ jdx) q
  have hμ_eq : ∀ m ≤ k, ∀ jdx : Fin m → Fin N,
      kineticMoment m (F₀ μ) jdx q =
        (if hm : m ≤ m₀ then
          (μ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩).val jdx q else 0) := by
    intro m hm jdx
    have hmm₀ : m ≤ m₀ := hm.trans hk
    simp only [hmm₀, ↓reduceDIte]
    exact hF₀ m hmm₀ μ jdx q
  exact kineticMoment_pushforwardTauShift_eq_binomialRawMoment ψ (F₀ μ) k q hf_int
    (fun m jdx x ↦ if hm : m ≤ m₀ then
      (μ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩).val jdx x else 0)
    hμ_symm hμ_eq idx

/-! ### $m_0 = 1$ Poisson Bracket, General Hamiltonian Vector Field, and Explicit Loss -/

/-- General $m_0 = 1$ Poisson bracket $\{F, G\}_1$ on
$P_1 = C(Q) \times C^*(Q) \times \mathcal{M}_1^1$ (Eq. `\eqref{bracket:m1}`, line 448) expressed in
terms of the functional derivatives `(δF/δψ, δF/δn, δF/δP₀)` and `(δG/δψ, δG/δn, δG/δP₀)`:
$\int \left(\frac{\delta F}{\delta \psi}\frac{\delta G}{\delta n} -
\frac{\delta G}{\delta \psi}\frac{\delta F}{\delta n}\right)\,dq -
\int \bm{P}_0 \cdot \left(\frac{\delta F}{\delta \bm{P}_0} \cdot
\nabla \frac{\delta G}{\delta \bm{P}_0} - \frac{\delta G}{\delta \bm{P}_0} \cdot
\nabla \frac{\delta F}{\delta \bm{P}_0}\right)\,dq$. -/
noncomputable def m1PoissonBracket {N : ℕ} (P₀ : VecField N)
    (dFψ dFn : ScalarField N) (dFP₀ : VecField N)
    (dGψ dGn : ScalarField N) (dGP₀ : VecField N) : ℝ :=
  (∫ q : ConfigSpace N, dFψ q * dGn q - dGψ q * dFn q) -
    ∫ q : ConfigSpace N,
      ∑ i : Fin N, P₀ i q *
        ((∑ j : Fin N, dFP₀ j q * spatialPartial j (dGP₀ i) q) -
          (∑ j : Fin N, dGP₀ j q * spatialPartial j (dFP₀ i) q))

/-- General Hamiltonian vector field $X_{\mathcal{H}} = (\dot{\psi}_{\mathcal{H}},
\dot{n}_{\mathcal{H}}, \dot{\bm{P}}_{0\,\mathcal{H}})$ for $m_0 = 1$ (lines 670–672), computed
from the functional derivatives `(dHψ, dHn, dHP₀)` of $\mathcal{H}(\psi, n, \bm{P}_0)$:
* $\dot{\psi}_{\mathcal{H}} = \frac{\delta\mathcal{H}}{\delta n}$,
* $\dot{n}_{\mathcal{H}} = -\frac{\delta\mathcal{H}}{\delta \psi}$,
* $\dot{\bm{P}}_{0\,\mathcal{H}} = -\frac{\delta\mathcal{H}}{\delta \bm{P}_0} \cdot
  \nabla \bm{P}_0 - \left(\nabla \frac{\delta\mathcal{H}}{\delta \bm{P}_0}\right) \cdot \bm{P}_0 -
  \left(\nabla \cdot \frac{\delta\mathcal{H}}{\delta \bm{P}_0}\right) \bm{P}_0$. -/
noncomputable def m1GeneralHVF {N : ℕ} (P₀ : VecField N)
    (dHψ dHn : ScalarField N) (dHP₀ : VecField N) :
    ScalarField N × ScalarField N × VecField N :=
  ( dHn,
    fun q ↦ -dHψ q,
    fun i q ↦
      -(∑ j : Fin N, dHP₀ j q * spatialPartial j (P₀ i) q) -
        (∑ j : Fin N, spatialPartial i (dHP₀ j) q * P₀ j q) -
        (spatialDiv dHP₀ q) * P₀ i q )

@[simp, grind =]
theorem m1GeneralHVF_fst {N : ℕ} (P₀ : VecField N)
    (dHψ dHn : ScalarField N) (dHP₀ : VecField N) :
    (m1GeneralHVF P₀ dHψ dHn dHP₀).1 = dHn := rfl

@[simp, grind =]
theorem m1GeneralHVF_snd_fst {N : ℕ} (P₀ : VecField N)
    (dHψ dHn : ScalarField N) (dHP₀ : VecField N) :
    (m1GeneralHVF P₀ dHψ dHn dHP₀).2.1 = fun q ↦ -dHψ q := rfl

@[simp, grind =]
theorem m1GeneralHVF_snd_snd {N : ℕ} (P₀ : VecField N)
    (dHψ dHn : ScalarField N) (dHP₀ : VecField N) (i : Fin N) (q : ConfigSpace N) :
    (m1GeneralHVF P₀ dHψ dHn dHP₀).2.2 i q =
      -(∑ j : Fin N, dHP₀ j q * spatialPartial j (P₀ i) q) -
        (∑ j : Fin N, spatialPartial i (dHP₀ j) q * P₀ j q) -
        (spatialDiv dHP₀ q) * P₀ i q := rfl

private theorem spatialPartial_eq {N : ℕ} (i : Fin N) (g : ConfigSpace N → ℝ)
    (q : ConfigSpace N) : spatialPartial i g q = fderiv ℝ g q (Pi.single i 1) := rfl

private theorem spatialDiv_eq {N : ℕ} (u : VecField N) (q : ConfigSpace N) :
    spatialDiv u q = ∑ i : Fin N, spatialPartial i (u i) q := rfl

/-- **Variational derivation of `m1GeneralHVF` from `{F, H}_1`**: under standard spatial
differentiability and integrability enabling integration by parts on $Q = \mathbb{R}^N$, the
$m_0 = 1$ Poisson bracket `m1PoissonBracket` coincides with the $L^2$-pairing of the functional
derivatives of $F$ against `m1GeneralHVF` (lines 448 and 670–672). -/
theorem m1PoissonBracket_eq_pairing_m1GeneralHVF {N : ℕ} (P₀ : VecField N)
    (dFψ dFn : ScalarField N) (dFP₀ : VecField N)
    (dHψ dHn : ScalarField N) (dHP₀ : VecField N)
    (hP₀_diff : ∀ i q, DifferentiableAt ℝ (P₀ i) q)
    (hdFP₀_diff : ∀ i q, DifferentiableAt ℝ (dFP₀ i) q)
    (hdHP₀_diff : ∀ j q, DifferentiableAt ℝ (dHP₀ j) q)
    (h1_int : Integrable (fun q ↦ dFψ q * dHn q))
    (h2_int : Integrable (fun q ↦ dHψ q * dFn q))
    (hP_prod_int : ∀ i j, Integrable (fun q ↦ (P₀ i q * dHP₀ j q) * dFP₀ i q))
    (hP_dx_prod_int : ∀ i j,
      Integrable (fun q ↦ spatialPartial j (fun x ↦ P₀ i x * dHP₀ j x) q * dFP₀ i q))
    (hP_dFP_int : ∀ i j,
      Integrable (fun q ↦ (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q))
    (h_dHP_P_int : ∀ i j, Integrable (fun q ↦ P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q)) :
    m1PoissonBracket P₀ dFψ dFn dFP₀ dHψ dHn dHP₀ =
      ∫ q : ConfigSpace N,
        dFψ q * (m1GeneralHVF P₀ dHψ dHn dHP₀).1 q +
          dFn q * (m1GeneralHVF P₀ dHψ dHn dHP₀).2.1 q +
          ∑ i : Fin N, dFP₀ i q * (m1GeneralHVF P₀ dHψ dHn dHP₀).2.2 i q := by
  have h_ibp : ∀ i j : Fin N,
      (∫ q : ConfigSpace N, (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q) =
        -∫ q : ConfigSpace N,
          (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
            dFP₀ i q := by
    intro i j
    have hderiv_eq : ∀ q : ConfigSpace N,
        fderiv ℝ (fun x ↦ P₀ i x * dHP₀ j x) q (Pi.single j 1) =
          spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q := by
      intro q
      change spatialPartial j (fun x ↦ P₀ i x * dHP₀ j x) q = _
      rw [spatialPartial_mul j (hP₀_diff i q) (hdHP₀_diff j q)]
    have h_raw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (ConfigSpace N)))
      (f := fun q ↦ P₀ i q * dHP₀ j q) (g := dFP₀ i) (v := Pi.single j 1)
      ((hP_dx_prod_int i j).congr (Filter.Eventually.of_forall fun q ↦ rfl))
      ((hP_dFP_int i j).congr (Filter.Eventually.of_forall fun q ↦ rfl))
      (hP_prod_int i j)
      (fun q _ ↦ (hP₀_diff i q).mul (hdHP₀_diff j q))
      (fun q _ ↦ hdFP₀_diff i q)
    have h_lhs :
        (∫ q : ConfigSpace N,
          (P₀ i q * dHP₀ j q) * fderiv ℝ (dFP₀ i) q (Pi.single j 1)) =
          ∫ q : ConfigSpace N, (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q := rfl
    have h_rhs :
        (∫ q : ConfigSpace N,
          fderiv ℝ (fun x ↦ P₀ i x * dHP₀ j x) q (Pi.single j 1) * dFP₀ i q) =
          ∫ q : ConfigSpace N,
            (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
              dFP₀ i q :=
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [hderiv_eq q])
    rw [h_lhs, h_rhs] at h_raw
    exact h_raw
  have hint_P1 : Integrable (fun q : ConfigSpace N ↦
      ∑ i : Fin N, ∑ j : Fin N, P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q) :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ h_dHP_P_int i j
  have hint_P2 : Integrable (fun q : ConfigSpace N ↦
      ∑ i : Fin N, ∑ j : Fin N, (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q) :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hP_dFP_int i j
  have hint_dx_prod : ∀ i j : Fin N,
      Integrable (fun q : ConfigSpace N ↦
        (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
          dFP₀ i q) := fun i j ↦
    (hP_dx_prod_int i j).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [spatialPartial_mul j (hP₀_diff i q) (hdHP₀_diff j q)])
  have h_pt_rhs : ∀ q : ConfigSpace N,
      dFψ q * (m1GeneralHVF P₀ dHψ dHn dHP₀).1 q +
        dFn q * (m1GeneralHVF P₀ dHψ dHn dHP₀).2.1 q +
        ∑ i : Fin N, dFP₀ i q * (m1GeneralHVF P₀ dHψ dHn dHP₀).2.2 i q =
        (dFψ q * dHn q - dHψ q * dFn q) -
          (∑ i : Fin N, ∑ j : Fin N, P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q) -
          ∑ i : Fin N, ∑ j : Fin N,
            (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
              dFP₀ i q := by
    intro q
    simp only [m1GeneralHVF_fst, m1GeneralHVF_snd_fst, m1GeneralHVF_snd_snd, spatialDiv_eq]
    have hsum1 :
        (∑ i : Fin N, dFP₀ i q * (-(∑ j : Fin N, dHP₀ j q * spatialPartial j (P₀ i) q) -
          (∑ j : Fin N, spatialPartial i (dHP₀ j) q * P₀ j q) -
          (∑ j : Fin N, spatialPartial j (dHP₀ j) q) * P₀ i q)) =
          -(∑ i : Fin N, ∑ j : Fin N, P₀ j q * dFP₀ i q * spatialPartial i (dHP₀ j) q) -
            ∑ i : Fin N, ∑ j : Fin N,
              (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
                dFP₀ i q := by
      have h_i : ∀ i : Fin N,
          dFP₀ i q * (-(∑ j : Fin N, dHP₀ j q * spatialPartial j (P₀ i) q) -
            (∑ j : Fin N, spatialPartial i (dHP₀ j) q * P₀ j q) -
            (∑ j : Fin N, spatialPartial j (dHP₀ j) q) * P₀ i q) =
            -(∑ j : Fin N, P₀ j q * dFP₀ i q * spatialPartial i (dHP₀ j) q) -
              ∑ j : Fin N,
                (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
                  dFP₀ i q := by
        intro i
        have h3 : dFP₀ i q * ((∑ j : Fin N, spatialPartial j (dHP₀ j) q) * P₀ i q) =
            ∑ j : Fin N, dFP₀ i q * (spatialPartial j (dHP₀ j) q * P₀ i q) := by
          rw [Finset.sum_mul, Finset.mul_sum]
        rw [mul_sub, mul_sub, mul_neg, Finset.mul_sum, Finset.mul_sum, h3,
          ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h_i, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsum1]
    have h_comm := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q)
    rw [h_comm]
    ring
  unfold m1PoissonBracket
  have hsplit : (fun q : ConfigSpace N ↦
      ∑ i : Fin N, P₀ i q *
        ((∑ j : Fin N, dFP₀ j q * spatialPartial j (dHP₀ i) q) -
          (∑ j : Fin N, dHP₀ j q * spatialPartial j (dFP₀ i) q))) =
      fun q ↦ (∑ i : Fin N, ∑ j : Fin N, P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q) -
        ∑ i : Fin N, ∑ j : Fin N, (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q := by
    funext q
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, integral_sub hint_P1 hint_P2]
  have h_ibp_sum :
      (∫ q : ConfigSpace N,
        ∑ i : Fin N, ∑ j : Fin N, (P₀ i q * dHP₀ j q) * spatialPartial j (dFP₀ i) q) =
        -∫ q : ConfigSpace N,
          ∑ i : Fin N, ∑ j : Fin N,
            (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
              dFP₀ i q := by
    rw [integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hP_dFP_int i j,
      integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_dx_prod i j]
    simp only [integral_sum_finset _ fun j _ ↦ hP_dFP_int _ j,
      integral_sum_finset _ fun j _ ↦ hint_dx_prod _ j]
    simp only [h_ibp, Finset.sum_neg_distrib]
  rw [h_ibp_sum, sub_neg_eq_add]
  have hint_P3 : Integrable (fun q : ConfigSpace N ↦
      ∑ i : Fin N, ∑ j : Fin N,
        (spatialPartial j (P₀ i) q * dHP₀ j q + P₀ i q * spatialPartial j (dHP₀ j) q) *
          dFP₀ i q) :=
    integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_dx_prod i j
  have hint_12 : Integrable (fun q : ConfigSpace N ↦ dFψ q * dHn q - dHψ q * dFn q) :=
    h1_int.sub h2_int
  have hint_12P1 : Integrable (fun q : ConfigSpace N ↦ (dFψ q * dHn q - dHψ q * dFn q) -
      ∑ i : Fin N, ∑ j : Fin N, P₀ i q * dFP₀ j q * spatialPartial j (dHP₀ i) q) :=
    hint_12.sub hint_P1
  rw [integral_congr_ae (Filter.Eventually.of_forall h_pt_rhs),
    integral_sub hint_12P1 hint_P3, integral_sub hint_12 hint_P1]
  ring

/-- Sample-averaged forward-Euler moment-matching loss $S(W)$ (Section 6, line 656) on a finite
sample set $\mathcal{D} \subset C(Q) \times \mathcal{M}_0^{m_0}$:
$S(W) = \frac{1}{|\mathcal{D}|} \sum_{(\psi, \bm{\mu}) \in \mathcal{D}} \sum_{k=0}^{m_0}
\int \left(\overline{M}^k(\Delta t) - M^k(\Delta t)\right)^2\,dq$ (summing explicit squared
components over `Fin k → Fin N` rather than sup-norm). -/
noncomputable def closureLoss {N m₀ : ℕ} {W ι : Type*}
    (D : Finset ι)
    (samplePsi : ι → ConfigSpaceFunc N)
    (sampleMu : ι → FluidMomentVec N 0 m₀)
    (hvfPsi : W → ConfigSpaceFunc N → FluidMomentVec N 0 m₀ → ConfigSpaceFunc N)
    (hvfMu : W → ConfigSpaceFunc N → FluidMomentVec N 0 m₀ → FluidMomentVec N 0 m₀)
    (F₀ : FluidMomentVec N 0 m₀ → PhaseSpace N → ℝ)
    (gtMoments : ι → ∀ k : Finset.Icc 0 m₀, TensorField N k.1)
    (Δt : ℝ) (w : W) : ℝ :=
  ((D.card : ℝ)⁻¹) * ∑ s ∈ D, ∑ k : Finset.Icc 0 m₀,
    ∫ q : ConfigSpace N,
      ∑ idx : Fin k.1 → Fin N,
        (kineticMoment k.1
          (pushforwardTauShiftDensity (samplePsi s + Δt • hvfPsi w (samplePsi s) (sampleMu s))
            (F₀ (fun r ↦
              { val := fun idx x ↦ (sampleMu s r).val idx x +
                  Δt * (hvfMu w (samplePsi s) (sampleMu s) r).val idx x
                isSymmetric := fun σ idx ↦ by
                  funext x
                  have h1 := congrFun ((sampleMu s r).isSymmetric σ idx) x
                  have h2 := congrFun ((hvfMu w (samplePsi s) (sampleMu s) r).isSymmetric σ idx) x
                  dsimp only [Function.comp_apply] at h1 h2 ⊢
                  rw [h1, h2] })))
          idx q - gtMoments s k idx q) ^ 2

/-- Construct a `FluidMomentVec N 0 1` from a scalar density $n$ (degree 0) and a vector
momentum density $\bm{P}_0$ (degree 1). -/
def m1FluidMomentVec {N : ℕ} (n : ScalarField N) (P₀ : VecField N) : FluidMomentVec N 0 1 :=
  fun k ↦
    if hk : k.1 = 0 then
      { val := fun _ q ↦ n q
        isSymmetric := fun _ _ ↦ rfl }
    else
      { val := fun idx q ↦ P₀ (idx ⟨0, by
          have hmem := Finset.mem_Icc.mp k.2
          omega⟩) q
        isSymmetric := fun σ idx ↦ by
          funext q
          have h1 : k.1 = 1 := by
            have hmem := Finset.mem_Icc.mp k.2
            omega
          have hidx : (⟨0, by have hmem := Finset.mem_Icc.mp k.2; omega⟩ : Fin k.1) =
              σ ⟨0, by have hmem := Finset.mem_Icc.mp k.2; omega⟩ := by
            ext
            have hlt : (σ ⟨0, by have hmem := Finset.mem_Icc.mp k.2; omega⟩).1 < k.1 :=
              (σ ⟨0, _⟩).2
            omega
          dsimp only [Function.comp_apply]
          rw [← hidx] }

@[simp]
theorem m1FluidMomentVec_zero_val {N : ℕ} (n : ScalarField N) (P₀ : VecField N)
    (idx : Fin 0 → Fin N) (q : ConfigSpace N) :
    (m1FluidMomentVec n P₀ ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le 1⟩⟩).val idx q = n q :=
  rfl

@[simp]
theorem m1FluidMomentVec_one_val {N : ℕ} (n : ScalarField N) (P₀ : VecField N)
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    (m1FluidMomentVec n P₀ ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_le 1, le_rfl⟩⟩).val idx q =
      P₀ (idx 0) q :=
  rfl

private theorem binomialRawMoment_one_m1 {N : ℕ} (u : Fin N → ℝ)
    (n : ScalarField N) (P₀ : VecField N) (q : ConfigSpace N) (idx : Fin 1 → Fin N) :
    binomialRawMoment u
        (fun m jdx ↦ if hm : m ≤ 1 then
          (m1FluidMomentVec n P₀ ⟨m, Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩).val jdx q else 0)
        1 idx =
      P₀ (idx 0) q - n q * u (idx 0) := by
  unfold binomialRawMoment
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : symmVecPowerProd u 1 0
      (if hm : 1 - 0 ≤ 1 then
        (m1FluidMomentVec n P₀ ⟨1 - 0, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm⟩⟩).val · q
       else 0) idx = P₀ (idx 0) q := by
    rw [symmVecPowerProd_of_le u (Nat.zero_le 1)]
    have hfac1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
    rw [hfac1, inv_one, one_mul, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.sub_zero, le_rfl, ↓reduceDIte]
    rfl
  have h1 : symmVecPowerProd u 1 1
      (if hm : 1 - 1 ≤ 1 then
        (m1FluidMomentVec n P₀ ⟨1 - 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm⟩⟩).val · q
       else 0) idx = u (idx 0) * n q := by
    rw [symmVecPowerProd_of_le u le_rfl]
    have hfac1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
    rw [hfac1, inv_one, one_mul, Fintype.sum_unique]
    simp only [Fin.prod_univ_one, Nat.sub_self, Nat.zero_le, ↓reduceDIte]
    rfl
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one,
    Nat.choose_self, neg_mul]
  rw [h0, h1]
  ring

/-- **Explicit $m_0 = 1$ closure loss identity (Section 6, lines 676–678)**:
For any moment-consistent model $\mathcal{F}_0$ (`IsMomentConsistent F₀`), taking $m_0 = 1$ with
$(\mu^0, \mu^1) = (n, \bm{P}_0)$ and the Hamiltonian vector field `m1GeneralHVF`, the loss
`closureLoss` expands identically to the explicit $L^2$ integral of
$(n - \Delta t \frac{\delta\mathcal{H}_W}{\delta\psi} - \int f(\Delta t)\,dp)^2$ plus the
Euclidean norm squared $\sum_i |(\bm{P}_0 + \Delta t \dot{\bm{P}}_{0\,\mathcal{H}_W})_i -
(n - \Delta t\frac{\delta\mathcal{H}_W}{\delta\psi})\partial_i(\psi + \Delta t
\frac{\delta\mathcal{H}_W}{\delta n}) - \int p_i f(\Delta t)\,dp|^2$. -/
theorem closureLoss_m1_eq_explicit {N : ℕ} {W ι : Type*}
    (D : Finset ι)
    (samplePsi : ι → ConfigSpaceFunc N)
    (sampleN : ι → ScalarField N)
    (sampleP0 : ι → VecField N)
    (dHpsi : W → ι → ScalarField N)
    (dHn : W → ι → ConfigSpaceFunc N)
    (F₀ : FluidMomentVec N 0 1 → PhaseSpace N → ℝ)
    (hF₀ : IsMomentConsistent F₀)
    (f_gt : ι → PhaseSpace N → ℝ)
    (hvfPsi : W → ConfigSpaceFunc N → FluidMomentVec N 0 1 → ConfigSpaceFunc N)
    (hvfMu : W → ConfigSpaceFunc N → FluidMomentVec N 0 1 → FluidMomentVec N 0 1)
    (dHP0 : W → ι → VecField N)
    (h_hvfPsi : ∀ w s, hvfPsi w (samplePsi s) (m1FluidMomentVec (sampleN s) (sampleP0 s)) =
      dHn w s)
    (h_hvfMu : ∀ w s,
      hvfMu w (samplePsi s) (m1FluidMomentVec (sampleN s) (sampleP0 s)) =
        m1FluidMomentVec
          (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.1
          (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.2)
    (Δt : ℝ) (w : W)
    (hF₀_int : ∀ (s : ι) (k : ℕ), k ≤ 1 → ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (jdx : Fin ℓ → Fin N)
      (q : ConfigSpace N),
      Integrable (fun p : ConfigSpace N ↦ (∏ b : Fin ℓ, p (jdx b)) *
        F₀ (m1FluidMomentVec
          (fun x ↦ sampleN s x - Δt * dHpsi w s x)
          (fun i x ↦ sampleP0 s i x +
            Δt * (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.2 i x)) (q, p))) :
    closureLoss D samplePsi (fun s ↦ m1FluidMomentVec (sampleN s) (sampleP0 s))
      hvfPsi hvfMu F₀
      (fun s k ↦ kineticMoment k.1 (f_gt s)) Δt w =
      ((D.card : ℝ)⁻¹) * ∑ s ∈ D,
        (∫ q : ConfigSpace N,
          (sampleN s q - Δt * dHpsi w s q - ∫ p : ConfigSpace N, f_gt s (q, p)) ^ 2) +
      ((D.card : ℝ)⁻¹) * ∑ s ∈ D,
        (∫ q : ConfigSpace N, ∑ i : Fin N,
          (sampleP0 s i q +
            Δt * (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.2 i q -
            (sampleN s q - Δt * dHpsi w s q) *
              configGrad (samplePsi s + Δt • dHn w s) q i -
            ∫ p : ConfigSpace N, p i * f_gt s (q, p)) ^ 2) := by
  unfold closureLoss
  have hIcc : (Finset.univ : Finset (Finset.Icc 0 1)) =
      {⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le 1⟩⟩,
       ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_le 1, le_rfl⟩⟩} := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    have hk' := Finset.mem_Icc.mp hk
    omega
  have hne : (⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le 1⟩⟩ : Finset.Icc 0 1) ≠
      ⟨1, Finset.mem_Icc.mpr ⟨Nat.zero_le 1, le_rfl⟩⟩ := by decide
  have h_sample (s : ι) :
      (∑ k : Finset.Icc 0 1,
        ∫ q : ConfigSpace N,
          ∑ idx : Fin k.1 → Fin N,
            (kineticMoment k.1
              (pushforwardTauShiftDensity
                (samplePsi s + Δt • hvfPsi w (samplePsi s)
                  (m1FluidMomentVec (sampleN s) (sampleP0 s)))
                (F₀ (fun r ↦
                  { val := fun idx x ↦ (m1FluidMomentVec (sampleN s) (sampleP0 s) r).val idx x +
                      Δt * (hvfMu w (samplePsi s)
                        (m1FluidMomentVec (sampleN s) (sampleP0 s)) r).val idx x
                    isSymmetric := fun σ idx ↦ by
                      funext x
                      have h1 := congrFun
                        ((m1FluidMomentVec (sampleN s) (sampleP0 s) r).isSymmetric σ idx) x
                      have h2 := congrFun ((hvfMu w (samplePsi s)
                        (m1FluidMomentVec (sampleN s) (sampleP0 s)) r).isSymmetric σ idx) x
                      dsimp only [Function.comp_apply] at h1 h2 ⊢
                      rw [h1, h2] })))
              idx q - kineticMoment k.1 (f_gt s) idx q) ^ 2) =
        (∫ q : ConfigSpace N,
          (sampleN s q - Δt * dHpsi w s q - ∫ p : ConfigSpace N, f_gt s (q, p)) ^ 2) +
        (∫ q : ConfigSpace N, ∑ i : Fin N,
          (sampleP0 s i q +
            Δt * (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.2 i q -
            (sampleN s q - Δt * dHpsi w s q) *
              configGrad (samplePsi s + Δt • dHn w s) q i -
            ∫ p : ConfigSpace N, p i * f_gt s (q, p)) ^ 2) := by
    let μ_dt : FluidMomentVec N 0 1 := m1FluidMomentVec
      (fun x ↦ sampleN s x - Δt * dHpsi w s x)
      (fun i x ↦ sampleP0 s i x +
        Δt * (m1GeneralHVF (sampleP0 s) (dHpsi w s) (dHn w s) (dHP0 w s)).2.2 i x)
    have h_mu_eq :
        (fun r : Finset.Icc 0 1 ↦
          { val := fun idx x ↦ (m1FluidMomentVec (sampleN s) (sampleP0 s) r).val idx x +
              Δt * (hvfMu w (samplePsi s)
                (m1FluidMomentVec (sampleN s) (sampleP0 s)) r).val idx x
            isSymmetric := fun σ idx ↦ by
              funext x
              have h1 := congrFun
                ((m1FluidMomentVec (sampleN s) (sampleP0 s) r).isSymmetric σ idx) x
              have h2 := congrFun ((hvfMu w (samplePsi s)
                (m1FluidMomentVec (sampleN s) (sampleP0 s)) r).isSymmetric σ idx) x
              dsimp only [Function.comp_apply] at h1 h2 ⊢
              rw [h1, h2] }) =
          μ_dt := by
      funext ⟨r, hr⟩
      rw [h_hvfMu w s]
      have hr' := Finset.mem_Icc.mp hr
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr'.2 with rfl | rfl
      · simp only [m1FluidMomentVec, ↓reduceDIte, m1GeneralHVF_snd_fst]
        congr 1; funext idx x; ring
      · simp only [m1FluidMomentVec, Nat.one_ne_zero, ↓reduceDIte, m1GeneralHVF_snd_snd]
        rfl
    have h_psi_eq : samplePsi s + Δt • hvfPsi w (samplePsi s)
        (m1FluidMomentVec (sampleN s) (sampleP0 s)) = samplePsi s + Δt • dHn w s := by
      rw [h_hvfPsi w s]
    rw [h_mu_eq, h_psi_eq, hIcc, Finset.sum_pair hne]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only
      rw [Fintype.sum_unique]
      have h0 := candidateMoment_eq_binomialRawMoment F₀ hF₀
        (samplePsi s + Δt • dHn w s) μ_dt 0 (Nat.zero_le 1) q default
        (fun ℓ hℓ jdx ↦ hF₀_int s 0 (Nat.zero_le 1) ℓ hℓ jdx q)
      rw [binomialRawMoment_zero] at h0
      simp only [kineticMoment_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0 ⊢
      rw [h0]
      rfl
    · refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only
      let e1 : (Fin 1 → Fin N) ≃ Fin N := Equiv.funUnique (Fin 1) (Fin N)
      rw [← Equiv.sum_comp e1.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := candidateMoment_eq_binomialRawMoment F₀ hF₀
        (samplePsi s + Δt • dHn w s) μ_dt 1 le_rfl q (e1.symm i)
        (fun ℓ hℓ jdx ↦ hF₀_int s 1 le_rfl ℓ hℓ jdx q)
      rw [binomialRawMoment_one_m1] at h1
      simp only [e1, Equiv.funUnique_symm_apply] at h1 ⊢
      rw [h1]
      simp only [kineticMoment_apply, Fin.prod_univ_one]
      rfl
  rw [Finset.sum_congr rfl fun s _ ↦ h_sample s, Finset.sum_add_distrib, mul_add]

/-- **Source erratum counterexample (Section 6, line 637)**:
For $N = 1$, $m_0 = 0$, and the centered distribution model
$\mathcal{F}_0(\mu)(q, p) = \mu^0(q)\,\pi^{-1/2} e^{-p_0^2}$, `IsMomentConsistent F₀` (using
the genuine $dp$ momentum integral) holds identically for all $\mu$, whereas the printed
$dq$-integral $\int \mathcal{F}_0(\mu)(q, p)\,dq$ fails to recover $\mu^0(q)$ for
$\mu^0(q) = e^{-q_0^2}$. -/
theorem erratum_momentConsistency_dq_vs_dp_false :
    let F₀ : FluidMomentVec 1 0 0 → PhaseSpace 1 → ℝ :=
      fun μ z ↦ (μ ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val default z.1 *
        (Real.exp (-(z.2 0 ^ 2)) / √Real.pi)
    IsMomentConsistent F₀ ∧
      ¬ (∀ (k : ℕ) (hk : k ≤ 0) (μ : FluidMomentVec 1 0 0) (idx : Fin k → Fin 1)
          (q p : ConfigSpace 1),
          (∫ q' : ConfigSpace 1, (∏ a : Fin k, p (idx a)) * F₀ μ (q', p)) =
            (μ ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩⟩).val idx q) := by
  intro F₀
  let u := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h_mp : MeasurePreserving u (volume : Measure (ConfigSpace 1)) volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpi_pos : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi_ne : √Real.pi ≠ 0 := hpi_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [isMomentConsistent_iff]
    intro k hk μ idx q
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hidx : idx = default := Subsingleton.elim idx default
    rw [hidx, kineticMoment_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, F₀]
    let c := (μ ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val default q
    have hcomp :
        (fun p : ConfigSpace 1 ↦ c * (Real.exp (-(p 0 ^ 2)) / √Real.pi)) =
          fun p ↦ (fun y : ℝ ↦ (c / √Real.pi) * Real.exp (-(1 : ℝ) * y ^ 2)) (u p) := by
      funext p; simp [u]; ring
    rw [hcomp, h_mp.integral_comp'
      (g := fun y : ℝ ↦ (c / √Real.pi) * Real.exp (-(1 : ℝ) * y ^ 2)),
      integral_const_mul, integral_gaussian 1, div_one]
    field_simp [hpi_ne]
    rfl
  · intro hbad
    let μ₀ : FluidMomentVec 1 0 0 := fun _ ↦
      { val := fun _ q ↦ Real.exp (-(q 0 ^ 2))
        isSymmetric := fun _ _ ↦ rfl }
    have h0 := hbad 0 le_rfl μ₀ default (fun _ ↦ 1) 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, F₀] at h0
    have hcomp :
        (fun q' : ConfigSpace 1 ↦
          Real.exp (-(q' 0 ^ 2)) * (Real.exp (-((0 : ConfigSpace 1) 0 ^ 2)) / √Real.pi)) =
          fun q' ↦ (fun y : ℝ ↦ (√Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * y ^ 2)) (u q') := by
      funext q'; simp [u]; ring
    rw [hcomp, h_mp.integral_comp'
      (g := fun y : ℝ ↦ (√Real.pi)⁻¹ * Real.exp (-(1 : ℝ) * y ^ 2)),
      integral_const_mul, integral_gaussian 1, div_one, inv_mul_cancel₀ hpi_ne] at h0
    have h_val : (μ₀ ⟨0, Finset.mem_Icc.mpr ⟨Nat.zero_le 0, le_rfl⟩⟩).val default
        (fun _ ↦ 1) = Real.exp (-1) := by
      simp [μ₀]
    rw [h_val] at h0
    have hlt : Real.exp (-1) < 1 := by
      simp
    linarith

end Papers.arxiv_2308_02733
