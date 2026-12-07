module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v2), https://arxiv.org/abs/2312.09427v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Homomesy
public import Papers.arxiv_2312_09427.Lumping

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Homomesy for Particle and Site Permutations on $\mathrm{DASEP}(n, p, q)$

Formalizes Section 5 of `dasep.tex` (`arXiv:2312.09427v2`) under
standard Lean axioms: generalized polynomial homomesy and $u = 1$ group homomesy of
`dasepStationaryPolyℚ` under `ParticleAction` ($S_q$ on occupied sites, Corollary 5.3) and
`SiteAction` ($S_n$ on all sites via `permDASEP`, Corollary 5.4), isolated as separate `scoped`
instances so they never collide when $q = n$.

## Main declarations (in `Papers.arxiv_2312_09427`)
* Rational statistic: `dasepStationaryPolyℚ`, `dasepStationaryPolyℚ_def`,
  `dasepStationaryPolyℚ_apply`, `dasepStationaryPolyℚ_toDASEPState_eq`,
  `sum_alignedPermSet_dasepStationaryPolyℚ`, `sum_partPermSet_dasepStationaryPolyℚ`.
* Particle action & Corollary 5.3: `particlePerm`, `particlePerm_def`, `particlePerm_val_pos`,
  `particlePerm_val_zero`, `particlePerm_one`, `particlePerm_mul`, `dasepToWord_particlePerm`,
  `dasepToPartition_permDASEP`, `dasepToPartition_particlePerm`,
  `ParticleAction.instMulActionParticlePerm`, `orbit_particlePerm_eq`,
  `card_orbitFinset_particlePerm_trivialRectDiagram`,
  `orbitAvg_particlePerm_dasepStationaryPolyℚ`, `orbitAvg_particlePerm_dasepStationaryPolyℚ_eq_X`,
  `isPolynomialHomomesic_particlePerm`, `orbitAvg_particlePerm_eval_one`,
  `isGroupHomomesic_particlePerm_eval_one`.
* Site action & Corollary 5.4: `SiteAction.instMulActionSitePerm`, `orbit_sitePerm_eq`,
  `orbitAvg_sitePerm_trivialRectDiagram`, `orbitAvg_sitePerm_dasepStationaryPolyℚ`,
  `orbitAvg_sitePerm_dasepStationaryPolyℚ_eq_X`, `isPolynomialHomomesic_sitePerm`,
  `orbitAvg_sitePerm_eval_one`, `isGroupHomomesic_sitePerm_eval_one`.
* Non-vacuity on `DASEPState 3 2 2`: `lam22`, `lam22_def`, `nonvacuity_dasep322_particle`,
  `nonvacuity_dasep322_site`.

## Source correspondence
`dasep.tex` (`arXiv:2312.09427v2`, Section 5, `dasep.tex:636–671`):
* Corollary 5.3 (`dasep.tex:652–660`): `orbit_particlePerm_eq`,
  `orbitAvg_particlePerm_dasepStationaryPolyℚ`, `isPolynomialHomomesic_particlePerm`.
* Corollary 5.4 (`dasep.tex:662–671`): `orbit_sitePerm_eq`,
  `orbitAvg_sitePerm_dasepStationaryPolyℚ`, `isPolynomialHomomesic_sitePerm`.

## Formalization Notes
None.
-/

public section
open scoped BigOperators
open Finset

namespace Papers.arxiv_2312_09427

/-! ### 1. Stationary polynomial statistic in `ℚ[u, t]` -/
section RationalStatistic

/-- Rational stationary polynomial statistic $\pi_{\mathrm{DASEP}}(\mu) \in \mathbb{Q}[u, t]$. -/
noncomputable def dasepStationaryPolyℚ {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) : MvPolynomial (Fin 2) ℚ :=
  (dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℚ)
/-- Definitional equality for `dasepStationaryPolyℚ`. -/
theorem dasepStationaryPolyℚ_def {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    dasepStationaryPolyℚ (n := n) (p := p) (q := q) hp hqn =
      fun μ ↦ (dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℚ) := by rfl
/-- Evaluation of `dasepStationaryPolyℚ` on a state `μ`. -/
@[simp, grind =] theorem dasepStationaryPolyℚ_apply {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) :
    dasepStationaryPolyℚ hp hqn μ = (dasepStationaryPoly hp hqn μ).map (algebraMap ℤ ℚ) := by rfl

/-- All species-$1$ binary-word embeddings have equal `dasepStationaryPolyℚ` values. -/
theorem dasepStationaryPolyℚ_toDASEPState_eq {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w w' : BinaryWord n q) :
    dasepStationaryPolyℚ hp hqn (w.toDASEPState hp) =
      dasepStationaryPolyℚ hp hqn (w'.toDASEPState hp) := by
  simp only [dasepStationaryPolyℚ_apply, dasepStationaryPoly_toDASEPState_eq hp hqn w w']

/-- Sum of `dasepStationaryPolyℚ` over an aligned fiber $S_n^w(\lambda)$. -/
theorem sum_alignedPermSet_dasepStationaryPolyℚ {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (w : BinaryWord n q) (lam : RectDiagram p q) :
    ∑ μ ∈ alignedPermSet n p q w lam, dasepStationaryPolyℚ hp hqn μ =
      dasepUℚ ^ (lam.1.card - q) *
        ((alignedPermSet n p q w lam).card : MvPolynomial (Fin 2) ℚ) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  simp only [dasepStationaryPolyℚ_apply, ← map_sum,
    sum_alignedPermSet_dasepStationaryPoly hp hqn w lam,
    dasepStationaryPoly_toDASEPState_eq hp hqn w (trivialBinaryWord n q hqn.le),
    map_mul, map_pow, map_natCast, map_dasepUℤ]

/-- Sum of `dasepStationaryPolyℚ` over a full permutation fiber $S_n(\lambda)$. -/
theorem sum_partPermSet_dasepStationaryPolyℚ {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (lam : RectDiagram p q) :
    ∑ ν ∈ partPermSet n p q lam, dasepStationaryPolyℚ hp hqn ν =
      dasepUℚ ^ (lam.1.card - q) *
        ((partPermSet n p q lam).card : MvPolynomial (Fin 2) ℚ) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  simp only [dasepStationaryPolyℚ_apply, ← map_sum,
    sum_partPermSet_dasepStationaryPoly hp hqn lam, map_mul, map_pow, map_natCast, map_dasepUℤ]
end RationalStatistic

/-! ### 2. Particle and site permutation actions (`ParticleAction` and `SiteAction`) -/
section Actions

private def posSites {n p q : ℕ} (μ : DASEPState n p q) : Finset (Fin n) :=
  univ.filter fun k ↦ 0 < μ.1 k
private def posSiteEquiv {n p q : ℕ} (μ : DASEPState n p q) : Fin q ≃ posSites μ :=
  ((posSites μ).orderIsoOfFin μ.2.2).toEquiv
private def particleSitePerm {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q) :
    Equiv.Perm (Fin n) := σ.extendDomain (posSiteEquiv μ)

/-- Permute the $q$ occupied entries of `μ : DASEPState n p q` via `σ : Equiv.Perm (Fin q)`
along `orderIsoOfFin`, leaving $0$ entries fixed at $0$. -/
def particlePerm {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q) : DASEPState n p q :=
  permDASEP (particleSitePerm σ μ) μ
/-- Definitional formula for `particlePerm` via `permDASEP` and `Equiv.Perm.extendDomain`. -/
theorem particlePerm_def {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q) :
    particlePerm σ μ = permDASEP (σ.extendDomain
      ((univ.filter fun k : Fin n ↦ 0 < μ.1 k).orderIsoOfFin μ.2.2).toEquiv) μ := by rfl

/-- Value of `particlePerm σ μ` at an occupied site `k` (`0 < μ.1 k`). -/
theorem particlePerm_val_pos {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q)
    {k : Fin n} (hk : 0 < μ.1 k) :
    (particlePerm σ μ).1 k =
      μ.1 (((univ.filter fun j : Fin n ↦ 0 < μ.1 j).orderIsoOfFin μ.2.2)
        (σ.symm (((univ.filter fun j : Fin n ↦ 0 < μ.1 j).orderIsoOfFin μ.2.2).symm
          ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩))).1 := by
  rw [particlePerm, permDASEP_val, particleSitePerm, ← Equiv.Perm.inv_def,
    Equiv.Perm.extendDomain_inv]
  exact congrArg μ.1 (Equiv.Perm.extendDomain_apply_subtype (e := σ⁻¹) (f := posSiteEquiv μ)
    (mem_filter.mpr ⟨mem_univ k, hk⟩))

/-- Value of `particlePerm σ μ` at an empty site `k` (`μ.1 k = 0`). -/
theorem particlePerm_val_zero {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q)
    {k : Fin n} (hk : μ.1 k = 0) : (particlePerm σ μ).1 k = 0 := by
  rw [particlePerm, permDASEP_val, particleSitePerm, ← Equiv.Perm.inv_def,
    Equiv.Perm.extendDomain_inv]
  have hnot : k ∉ posSites μ := fun hm ↦ by have := (mem_filter.mp hm).2; omega
  rw [Equiv.Perm.extendDomain_apply_not_subtype σ⁻¹ (posSiteEquiv μ) hnot]; exact hk

private lemma posSites_particlePerm {n p q : ℕ} (σ : Equiv.Perm (Fin q))
    (μ : DASEPState n p q) : posSites (particlePerm σ μ) = posSites μ := by
  ext k; simp only [posSites, mem_filter, mem_univ, true_and]
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hnot; rw [particlePerm_val_zero σ μ (Nat.eq_zero_of_not_pos hnot)] at hpos
    exact Nat.lt_irrefl 0 hpos
  · rw [particlePerm_val_pos σ μ hpos]
    exact (mem_filter.mp ((univ.filter fun j : Fin n ↦ 0 < μ.1 j).orderIsoOfFin μ.2.2 _).2).2
private lemma orderIsoOfFin_extendDomain_congr {n q : ℕ} {S₁ S₂ : Finset (Fin n)}
    (h₁ : S₁.card = q) (h₂ : S₂.card = q) (hS : S₁ = S₂) (σ : Equiv.Perm (Fin q)) :
    σ.extendDomain (S₁.orderIsoOfFin h₁).toEquiv =
      σ.extendDomain (S₂.orderIsoOfFin h₂).toEquiv := by subst hS; rfl
private lemma particleSitePerm_particlePerm {n p q : ℕ} (σ τ : Equiv.Perm (Fin q))
    (μ : DASEPState n p q) : particleSitePerm σ (particlePerm τ μ) = particleSitePerm σ μ :=
  orderIsoOfFin_extendDomain_congr _ _ (posSites_particlePerm τ μ) σ

/-- Identity law for `particlePerm`. -/
@[simp, grind =] theorem particlePerm_one {n p q : ℕ} (μ : DASEPState n p q) :
    particlePerm (1 : Equiv.Perm (Fin q)) μ = μ := by
  rw [particlePerm, particleSitePerm, Equiv.Perm.extendDomain_one, permDASEP_one]
/-- Associativity law for `particlePerm`. -/
@[simp, grind =] theorem particlePerm_mul {n p q : ℕ} (σ τ : Equiv.Perm (Fin q))
    (μ : DASEPState n p q) : particlePerm (σ * τ) μ = particlePerm σ (particlePerm τ μ) := by
  rw [particlePerm, particlePerm, particleSitePerm_particlePerm, particlePerm, ← permDASEP_mul,
    particleSitePerm, particleSitePerm, particleSitePerm, Equiv.Perm.extendDomain_mul]
/-- `particlePerm` preserves `dasepToWord`. -/
@[simp, grind =] theorem dasepToWord_particlePerm {n p q : ℕ} (σ : Equiv.Perm (Fin q))
    (μ : DASEPState n p q) : dasepToWord (particlePerm σ μ) = dasepToWord μ := by
  ext k
  have hk_iff : 0 < (particlePerm σ μ).1 k ↔ 0 < μ.1 k := by
    simpa [posSites] using congrArg (k ∈ ·) (posSites_particlePerm σ μ)
  simp only [dasepToWord_val, hk_iff]
/-- Site permutations `permDASEP` preserve `dasepToPartition`. -/
@[simp, grind =] theorem dasepToPartition_permDASEP {n p q : ℕ} (σ : Equiv.Perm (Fin n))
    (μ : DASEPState n p q) : dasepToPartition (permDASEP σ μ) = dasepToPartition μ := by
  refine RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_
  rw [partMult_dasepToPartition _ hi, partMult_dasepToPartition _ hi, card_filter, card_filter]
  exact Fintype.sum_equiv σ.symm _ _ fun k ↦ by rw [permDASEP_val]
/-- `particlePerm` preserves `dasepToPartition`. -/
@[simp, grind =] theorem dasepToPartition_particlePerm {n p q : ℕ} (σ : Equiv.Perm (Fin q))
    (μ : DASEPState n p q) : dasepToPartition (particlePerm σ μ) = dasepToPartition μ :=
  dasepToPartition_permDASEP _ μ

namespace ParticleAction
/-- Scoped group action of `Equiv.Perm (Fin q)` on `DASEPState n p q` via `particlePerm`. -/
scoped instance instMulActionParticlePerm (n p q : ℕ) :
    MulAction (Equiv.Perm (Fin q)) (DASEPState n p q) where
  smul := particlePerm; one_smul := particlePerm_one; mul_smul := particlePerm_mul
/-- Definitional expansion of the `ParticleAction` scalar multiplication. -/
theorem smul_def {n p q : ℕ} (σ : Equiv.Perm (Fin q)) (μ : DASEPState n p q) :
    σ • μ = particlePerm σ μ := by rfl
end ParticleAction

namespace SiteAction
/-- Scoped group action of `Equiv.Perm (Fin n)` on `DASEPState n p q` via `permDASEP`. -/
scoped instance instMulActionSitePerm (n p q : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (DASEPState n p q) where
  smul := permDASEP; one_smul := permDASEP_one; mul_smul := permDASEP_mul
/-- Definitional expansion of the `SiteAction` scalar multiplication. -/
theorem smul_def {n p q : ℕ} (σ : Equiv.Perm (Fin n)) (μ : DASEPState n p q) :
    σ • μ = permDASEP σ μ := by rfl
end SiteAction

private lemma exists_perm_comp_eq_of_card_fiber_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {f g : α → β}
    (hcard : ∀ b : β, Fintype.card { x : α // f x = b } = Fintype.card { x : α // g x = b }) :
    ∃ σ : Equiv.Perm α, ∀ x : α, f (σ.symm x) = g x := by
  let eFib : ∀ b : β, { x : α // f x = b } ≃ { x : α // g x = b } :=
    fun b ↦ Fintype.equivOfCardEq (hcard b)
  let σInv : Equiv.Perm α :=
    ((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight fun b ↦ (eFib b).symm)).trans
      (Equiv.sigmaFiberEquiv f)
  refine ⟨σInv.symm, fun x ↦ ?_⟩
  change f (σInv x) = g x; exact ((eFib (g x)).symm ⟨x, rfl⟩).2
private lemma orbitAvg_eval_one_eq {G S : Type*} [Group G] [MulAction G S]
    (f : S → MvPolynomial (Fin 2) ℚ) (t₀ : ℚ) (x : S) (hfin : (MulAction.orbit G x).Finite) :
    Combinatorics.orbitAvg ℚ (fun y ↦ MvPolynomial.eval ![1, t₀] (f y)) x hfin =
      MvPolynomial.eval ![1, t₀] (Combinatorics.orbitAvg ℚ f x hfin) := by
  simp only [Combinatorics.orbitAvg_def, MvPolynomial.smul_eq_C_mul, smul_eq_mul,
    map_mul, MvPolynomial.eval_C, map_sum]
end Actions

/-! ### 3. Corollary 5.3: $S_q$ particle-permutation homomesy -/
section ParticleHomomesy
open scoped ParticleAction

private lemma posSites_eq_of_dasepToWord {n p q : ℕ} {μ ν : DASEPState n p q}
    (hw : dasepToWord ν = dasepToWord μ) : posSites ν = posSites μ := by
  ext k; simp only [posSites, mem_filter, mem_univ, true_and]
  have h := iff_of_eq (congrArg (fun w : BinaryWord n q ↦ 0 < w.1 k) hw)
  simpa only [dasepToWord_pos_iff] using h
private lemma card_fiber_of_posSites_eq {n p q : ℕ} {μ ν : DASEPState n p q}
    (hS : posSites ν = posSites μ) {i : ℕ} (hi : 0 < i) :
    Fintype.card { r : Fin q // ν.1 (((posSites μ).orderIsoOfFin μ.2.2) r).1 = i } =
      (univ.filter fun k : Fin n ↦ ν.1 k = i).card := by
  let o := (posSites μ).orderIsoOfFin μ.2.2
  have hmem : ∀ k : Fin n, ν.1 k = i → k ∈ posSites μ := fun k hk ↦ by
    rw [← hS]; exact mem_filter.mpr ⟨mem_univ k, hk.symm ▸ hi⟩
  let e : { r : Fin q // ν.1 (o r).1 = i } ≃ { k : Fin n // ν.1 k = i } :=
    { toFun := fun ⟨r, hr⟩ ↦ ⟨(o r).1, hr⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨o.symm ⟨k, hmem k hk⟩, by simp [hk]⟩
      left_inv := fun ⟨r, hr⟩ ↦ Subtype.ext <|
        (congrArg o.symm (Subtype.ext rfl : (⟨(o r).1, hmem _ hr⟩ : posSites μ) = o r)).trans
          (o.symm_apply_apply r)
      right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp) }
  rw [Fintype.card_congr e, Fintype.card_subtype]
private lemma card_fiber_particle {n p q : ℕ} {μ ν : DASEPState n p q}
    (hw : dasepToWord ν = dasepToWord μ) (hpart : dasepToPartition ν = dasepToPartition μ)
    (i : ℕ) :
    Fintype.card { r : Fin q // μ.1 (((posSites μ).orderIsoOfFin μ.2.2) r).1 = i } =
      Fintype.card { r : Fin q // ν.1 (((posSites μ).orderIsoOfFin μ.2.2) r).1 = i } := by
  let o := (posSites μ).orderIsoOfFin μ.2.2
  have hS : posSites ν = posSites μ := posSites_eq_of_dasepToWord hw
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have he₁ : IsEmpty { r : Fin q // μ.1 (o r).1 = 0 } :=
      ⟨fun ⟨r, _⟩ ↦ by have := (mem_filter.mp (o r).2).2; omega⟩
    have he₂ : IsEmpty { r : Fin q // ν.1 (o r).1 = 0 } :=
      ⟨fun ⟨r, _⟩ ↦ by
        have hm : (o r).1 ∈ posSites ν := by rw [hS]; exact (o r).2
        have := (mem_filter.mp hm).2; omega⟩
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  · rw [card_fiber_of_posSites_eq rfl hi, card_fiber_of_posSites_eq hS hi,
      ← partMult_dasepToPartition μ hi, ← partMult_dasepToPartition ν hi, hpart]

/-- The $S_q$-orbit of $\mu \in \Gamma_n^{p,q}$ under `particlePerm` is $S_n^w(\lambda)$ with
$w = \mathrm{dasepToWord}(\mu)$ and $\lambda = \mathrm{dasepToPartition}(\mu)$. -/
theorem orbit_particlePerm_eq (n p q : ℕ) (μ : DASEPState n p q) :
    MulAction.orbit (Equiv.Perm (Fin q)) μ =
      (alignedPermSet n p q (dasepToWord μ) (dasepToPartition μ) : Set (DASEPState n p q)) := by
  ext ν
  simp only [MulAction.mem_orbit_iff, ParticleAction.smul_def, SetLike.mem_coe,
    mem_alignedPermSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩; exact ⟨dasepToWord_particlePerm σ μ, dasepToPartition_particlePerm σ μ⟩
  · rintro ⟨hw, hpart⟩
    let o := (posSites μ).orderIsoOfFin μ.2.2
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_fiber_eq (card_fiber_particle hw hpart)
    refine ⟨σ, Subtype.ext (funext fun k ↦ ?_)⟩
    by_cases hk : 0 < μ.1 k
    · have hm : k ∈ posSites μ := mem_filter.mpr ⟨mem_univ k, hk⟩
      have hres := hσ (o.symm ⟨k, hm⟩)
      rw [congrArg Subtype.val (o.apply_symm_apply ⟨k, hm⟩)] at hres
      rw [particlePerm_val_pos σ μ hk]; exact hres
    · have hk0 : μ.1 k = 0 := Nat.eq_zero_of_not_pos hk
      have hkν0 : ν.1 k = 0 := by
        rw [← dasepToWord_eq_zero_iff, hw, dasepToWord_eq_zero_iff]; exact hk0
      rw [particlePerm_val_zero σ μ hk0, hkν0]
private lemma orbitFinset_particlePerm_eq {n p q : ℕ} (μ : DASEPState n p q)
    (hfin : (MulAction.orbit (Equiv.Perm (Fin q)) μ).Finite) :
    Combinatorics.orbitFinset (Equiv.Perm (Fin q)) μ hfin =
      alignedPermSet n p q (dasepToWord μ) (dasepToPartition μ) := by
  ext ν; rw [Combinatorics.mem_orbitFinset_iff, orbit_particlePerm_eq, SetLike.mem_coe]

/-- When $\lambda = 1^q \in \chi^{p,q}$, the $S_q$-orbit of `w.toDASEPState hp` has size $1$. -/
theorem card_orbitFinset_particlePerm_trivialRectDiagram {n p q : ℕ} (hp : 1 ≤ p)
    (w : BinaryWord n q)
    (hfin : (MulAction.orbit (Equiv.Perm (Fin q)) (w.toDASEPState hp)).Finite) :
    (Combinatorics.orbitFinset (Equiv.Perm (Fin q)) (w.toDASEPState hp) hfin).card = 1 := by
  rw [orbitFinset_particlePerm_eq, dasepToWord_toDASEPState, dasepToPartition_toDASEPState,
    alignedPermSet_toDASEPState hp w, card_singleton]
/-- Orbit average of `dasepStationaryPolyℚ` under the `S_q` particle action (`dasep.tex:659`). -/
theorem orbitAvg_particlePerm_dasepStationaryPolyℚ {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin q)) μ).Finite) :
    Combinatorics.orbitAvg ℚ (dasepStationaryPolyℚ hp hqn) μ hfin =
      dasepUℚ ^ ((dasepToPartition μ).1.card - q) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  rw [Combinatorics.orbitAvg_eq_iff, ← Combinatorics.orbitFinset_def, orbitFinset_particlePerm_eq,
    sum_alignedPermSet_dasepStationaryPolyℚ, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.C_eq_natCast]; ring
/-- `MvPolynomial.X 0` form of `orbitAvg_particlePerm_dasepStationaryPolyℚ`. -/
theorem orbitAvg_particlePerm_dasepStationaryPolyℚ_eq_X {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin q)) μ).Finite) :
    Combinatorics.orbitAvg ℚ (dasepStationaryPolyℚ hp hqn) μ hfin =
      MvPolynomial.X 0 ^ ((dasepToPartition μ).1.card - q) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, dasepUℚ_def]

/-- **Corollary 5.3** (`dasep.tex:652–660`): under $S_q$, `dasepStationaryPolyℚ` exhibits
polynomial homomesy on $\mathrm{DASEP}(n, p, q)$. -/
theorem isPolynomialHomomesic_particlePerm {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    Combinatorics.IsPolynomialHomomesic (Equiv.Perm (Fin q))
      (dasepStationaryPolyℚ (n := n) (p := p) (q := q) hp hqn) := by
  classical
  refine Combinatorics.isPolynomialHomomesic_of_sum_eq_prod_X (Equiv.Perm (Fin q))
    (dasepStationaryPolyℚ hp hqn)
    (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)) fun μ ↦ ?_
  refine ⟨![(dasepToPartition μ).1.card - q, 0], ?_⟩
  have hflt : (univ.filter fun ν ↦ MulAction.orbitRel (Equiv.Perm (Fin q))
      (DASEPState n p q) ν μ) = alignedPermSet n p q (dasepToWord μ) (dasepToPartition μ) := by
    ext ν; simp only [mem_filter, mem_univ, true_and, MulAction.orbitRel_apply,
      orbit_particlePerm_eq, SetLike.mem_coe]
  rw [hflt, sum_alignedPermSet_dasepStationaryPolyℚ, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, ← dasepUℚ_def,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_natCast]; ring

/-- Orbit average at $u = 1$, $t = t_0$ under the $S_q$ particle action. -/
theorem orbitAvg_particlePerm_eval_one {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (t₀ : ℚ)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin q)) μ).Finite) :
    Combinatorics.orbitAvg ℚ
        (fun ν ↦ MvPolynomial.eval ![1, t₀] (dasepStationaryPolyℚ hp hqn ν)) μ hfin =
      MvPolynomial.eval ![1, t₀]
        (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)) := by
  rw [orbitAvg_eval_one_eq, orbitAvg_particlePerm_dasepStationaryPolyℚ, map_mul, map_pow,
    eval_dasepUℚ, Matrix.cons_val_zero, one_pow, one_mul]
/-- Specialization of Corollary 5.3 at $u = 1$: $\mathbb{Q}$-group homomesy under $S_q$. -/
theorem isGroupHomomesic_particlePerm_eval_one {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (t₀ : ℚ) :
    Combinatorics.IsGroupHomomesic ℚ (Equiv.Perm (Fin q))
      (fun μ ↦ MvPolynomial.eval ![1, t₀]
        (dasepStationaryPolyℚ (n := n) (p := p) (q := q) hp hqn μ)) :=
  ⟨fun _ ↦ Set.toFinite _,
    MvPolynomial.eval ![1, t₀]
      (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)),
    fun μ hfin ↦ orbitAvg_particlePerm_eval_one hp hqn t₀ μ hfin⟩
end ParticleHomomesy

/-! ### 4. Corollary 5.4: $S_n$ site-permutation homomesy -/
section SiteHomomesy
open scoped SiteAction

private lemma card_fiber_zero {n p q : ℕ} (μ : DASEPState n p q) :
    (univ.filter fun k : Fin n ↦ μ.1 k = 0).card + q = n := by
  have hflt : (univ.filter fun k : Fin n ↦ ¬ 0 < μ.1 k) =
      univ.filter fun k : Fin n ↦ μ.1 k = 0 := by ext k; simp [Nat.pos_iff_ne_zero]
  have hsum := Finset.card_filter_add_card_filter_not (s := univ) (p := fun k : Fin n ↦ 0 < μ.1 k)
  rw [μ.2.2, hflt, card_univ, Fintype.card_fin] at hsum; omega
private lemma card_fiber_site {n p q : ℕ} {μ ν : DASEPState n p q}
    (hpart : dasepToPartition ν = dasepToPartition μ) (i : ℕ) :
    Fintype.card { k : Fin n // μ.1 k = i } = Fintype.card { k : Fin n // ν.1 k = i } := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hμ := card_fiber_zero μ; have hν := card_fiber_zero ν; omega
  · rw [← partMult_dasepToPartition μ hi, ← partMult_dasepToPartition ν hi, hpart]

/-- The $S_n$-orbit of $\mu \in \Gamma_n^{p,q}$ under site permutations (`permDASEP`) is the full
permutation fiber $S_n(\lambda)$ with $\lambda = \mathrm{dasepToPartition}(\mu)$. -/
theorem orbit_sitePerm_eq (n p q : ℕ) (μ : DASEPState n p q) :
    MulAction.orbit (Equiv.Perm (Fin n)) μ =
      (partPermSet n p q (dasepToPartition μ) : Set (DASEPState n p q)) := by
  ext ν
  simp only [MulAction.mem_orbit_iff, SiteAction.smul_def, SetLike.mem_coe, mem_partPermSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩; exact dasepToPartition_permDASEP σ μ
  · intro hpart
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_card_fiber_eq (card_fiber_site hpart)
    exact ⟨σ, Subtype.ext (funext hσ)⟩
private lemma orbitFinset_sitePerm_eq {n p q : ℕ} (μ : DASEPState n p q)
    (hfin : (MulAction.orbit (Equiv.Perm (Fin n)) μ).Finite) :
    Combinatorics.orbitFinset (Equiv.Perm (Fin n)) μ hfin =
      partPermSet n p q (dasepToPartition μ) := by
  ext ν; rw [Combinatorics.mem_orbitFinset_iff, orbit_sitePerm_eq, SetLike.mem_coe]

/-- For $\lambda = 1^q$, the $S_n$-orbit average equals $\pi_{\mathrm{DASEP}}(1^q 0^{n-q})$
(`dasep.tex:668`). -/
theorem orbitAvg_sitePerm_trivialRectDiagram {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (hfin : (MulAction.orbit (Equiv.Perm (Fin n))
      ((trivialBinaryWord n q hqn.le).toDASEPState hp)).Finite) :
    Combinatorics.orbitAvg ℚ (dasepStationaryPolyℚ hp hqn)
        ((trivialBinaryWord n q hqn.le).toDASEPState hp) hfin =
      dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  rw [Combinatorics.orbitAvg_eq_iff, ← Combinatorics.orbitFinset_def, orbitFinset_sitePerm_eq,
    dasepToPartition_toDASEPState, sum_partPermSet_dasepStationaryPolyℚ,
    card_trivialRectDiagram, Nat.sub_self, pow_zero, one_mul,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_natCast]
/-- Orbit average of `dasepStationaryPolyℚ` under the `S_n` site action (`dasep.tex:670`). -/
theorem orbitAvg_sitePerm_dasepStationaryPolyℚ {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin n)) μ).Finite) :
    Combinatorics.orbitAvg ℚ (dasepStationaryPolyℚ hp hqn) μ hfin =
      dasepUℚ ^ ((dasepToPartition μ).1.card - q) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  rw [Combinatorics.orbitAvg_eq_iff, ← Combinatorics.orbitFinset_def, orbitFinset_sitePerm_eq,
    sum_partPermSet_dasepStationaryPolyℚ, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.C_eq_natCast]; ring
/-- `MvPolynomial.X 0` form of `orbitAvg_sitePerm_dasepStationaryPolyℚ`. -/
theorem orbitAvg_sitePerm_dasepStationaryPolyℚ_eq_X {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin n)) μ).Finite) :
    Combinatorics.orbitAvg ℚ (dasepStationaryPolyℚ hp hqn) μ hfin =
      MvPolynomial.X 0 ^ ((dasepToPartition μ).1.card - q) *
        dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp) := by
  rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, dasepUℚ_def]

/-- **Corollary 5.4** (`dasep.tex:662–671`): under $S_n$, `dasepStationaryPolyℚ` exhibits
polynomial homomesy on $\mathrm{DASEP}(n, p, q)$. -/
theorem isPolynomialHomomesic_sitePerm {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) :
    Combinatorics.IsPolynomialHomomesic (Equiv.Perm (Fin n))
      (dasepStationaryPolyℚ (n := n) (p := p) (q := q) hp hqn) := by
  classical
  refine Combinatorics.isPolynomialHomomesic_of_sum_eq_prod_X (Equiv.Perm (Fin n))
    (dasepStationaryPolyℚ hp hqn)
    (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)) fun μ ↦ ?_
  refine ⟨![(dasepToPartition μ).1.card - q, 0], ?_⟩
  have hflt : (univ.filter fun ν ↦ MulAction.orbitRel (Equiv.Perm (Fin n))
      (DASEPState n p q) ν μ) = partPermSet n p q (dasepToPartition μ) := by
    ext ν; simp only [mem_filter, mem_univ, true_and, MulAction.orbitRel_apply,
      orbit_sitePerm_eq, SetLike.mem_coe]
  rw [hflt, sum_partPermSet_dasepStationaryPolyℚ, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, ← dasepUℚ_def,
    MvPolynomial.smul_eq_C_mul, MvPolynomial.C_eq_natCast]; ring

/-- Orbit average at $u = 1$, $t = t_0$ under the $S_n$ site action. -/
theorem orbitAvg_sitePerm_eval_one {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (t₀ : ℚ)
    (μ : DASEPState n p q) (hfin : (MulAction.orbit (Equiv.Perm (Fin n)) μ).Finite) :
    Combinatorics.orbitAvg ℚ
        (fun ν ↦ MvPolynomial.eval ![1, t₀] (dasepStationaryPolyℚ hp hqn ν)) μ hfin =
      MvPolynomial.eval ![1, t₀]
        (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)) := by
  rw [orbitAvg_eval_one_eq, orbitAvg_sitePerm_dasepStationaryPolyℚ, map_mul, map_pow,
    eval_dasepUℚ, Matrix.cons_val_zero, one_pow, one_mul]
/-- Specialization of Corollary 5.4 at $u = 1$: $\mathbb{Q}$-group homomesy under $S_n$. -/
theorem isGroupHomomesic_sitePerm_eval_one {n p q : ℕ} (hp : 1 ≤ p) (hqn : q < n) (t₀ : ℚ) :
    Combinatorics.IsGroupHomomesic ℚ (Equiv.Perm (Fin n))
      (fun μ ↦ MvPolynomial.eval ![1, t₀]
        (dasepStationaryPolyℚ (n := n) (p := p) (q := q) hp hqn μ)) :=
  ⟨fun _ ↦ Set.toFinite _,
    MvPolynomial.eval ![1, t₀]
      (dasepStationaryPolyℚ hp hqn ((trivialBinaryWord n q hqn.le).toDASEPState hp)),
    fun μ hfin ↦ orbitAvg_sitePerm_eval_one hp hqn t₀ μ hfin⟩
end SiteHomomesy

/-! ### 5. Non-vacuity check on `DASEPState 3 2 2` -/
section NonVacuity

/-- Rectangular Young diagram $\lambda = (2, 2) \in \chi^{2, 2}$. -/
def lam22 : RectDiagram 2 2 :=
  (RectDiagram.equivAntitoneTuple 2 2).symm
    ⟨![2, 2], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩
/-- Definitional formula for `lam22`. -/
theorem lam22_def : lam22 = (RectDiagram.equivAntitoneTuple 2 2).symm
    ⟨![2, 2], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩ := by rfl

private abbrev st110 : DASEPState 3 2 2 :=
  (trivialBinaryWord 3 2 (by decide)).toDASEPState (by decide)
private def st210 : DASEPState 3 2 2 := ⟨![2, 1, 0], by decide⟩
private def st220 : DASEPState 3 2 2 := ⟨![2, 2, 0], by decide⟩

private lemma dasepToPartition_st220 : dasepToPartition st220 = lam22 := by
  have hrow22 (r : Fin 2) : lam22.1.rowLen r = 2 := by
    rw [← RectDiagram.equivAntitoneTuple_apply 2 2, lam22_def, Equiv.apply_symm_apply]
    fin_cases r <;> rfl
  refine RectDiagram.eq_of_partMult_eq fun i hi ↦ ?_
  rw [partMult_dasepToPartition _ hi, partMult_eq_card_filter]; simp_rw [hrow22]
  rcases lt_or_ge 2 i with hi2 | hi2
  · rw [show (univ.filter fun k : Fin 3 ↦ st220.1 k = i) = ∅ from
        filter_eq_empty_iff.mpr fun k _ hk ↦ by have := st220.2.1 k; omega,
      show (univ.filter fun _ : Fin 2 ↦ (2 : ℕ) = i) = ∅ from
        filter_eq_empty_iff.mpr fun _ _ ↦ by omega, card_empty, card_empty]
  · interval_cases i <;> decide

private lemma dasep322_eval_sep :
    let c := dasepStationaryPolyℚ (n := 3) (p := 2) (q := 2) (by decide) (by decide) st110
    c ≠ dasepUℚ ^ 1 * c ∧ dasepUℚ ^ 1 * c ≠ dasepUℚ ^ 2 * c ∧ c ≠ dasepUℚ ^ 2 * c := by
  intro c
  have hp := dasepStationaryPoly_eval_pos (n := 3) (p := 2) (q := 2) (by decide) (by decide)
    (u := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) st110
  have hc : 0 < MvPolynomial.eval ![1 / 2, 1 / 2] (c.map (algebraMap ℚ ℝ)) := by
    simpa only [c, dasepStationaryPolyℚ_apply, MvPolynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℝ)] using hp
  have hmap (k : ℕ) : MvPolynomial.eval ![1 / 2, 1 / 2] ((dasepUℚ ^ k * c).map (algebraMap ℚ ℝ)) =
      (1 / 2 : ℝ) ^ k * MvPolynomial.eval ![1 / 2, 1 / 2] (c.map (algebraMap ℚ ℝ)) := by
    simp [dasepUℚ_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h' := congrArg (fun P ↦ MvPolynomial.eval ![1 / 2, 1 / 2] (P.map (algebraMap ℚ ℝ))) h
  · rw [hmap 1] at h'; linarith
  · rw [hmap 1, hmap 2] at h'; linarith
  · rw [hmap 2] at h'; linarith

private lemma card_part_sub_322 :
    (dasepToPartition st110).1.card - 2 = 0 ∧ (dasepToPartition st210).1.card - 2 = 1 ∧
      (dasepToPartition st220).1.card - 2 = 2 := by
  refine ⟨by rw [st110, dasepToPartition_toDASEPState, card_trivialRectDiagram], ?_, ?_⟩ <;>
    simp only [card_dasepToPartition, st210, st220, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> decide

private lemma not_isGroupHomomesic_of_avg_ne {G S : Type*} [Group G] [MulAction G S]
    {f : S → MvPolynomial (Fin 2) ℚ} {x y : S} {a b : MvPolynomial (Fin 2) ℚ} (hne : a ≠ b)
    (hx : ∀ h : (MulAction.orbit G x).Finite, Combinatorics.orbitAvg ℚ f x h = a)
    (hy : ∀ h : (MulAction.orbit G y).Finite, Combinatorics.orbitAvg ℚ f y h = b) :
    ¬ Combinatorics.IsGroupHomomesic ℚ G f := by
  rintro ⟨hfin, _, hc⟩
  exact hne ((hx (hfin x)).symm.trans ((hc x _).trans (hc y _).symm) |>.trans (hy (hfin y)))

section
open scoped ParticleAction

/-- Non-vacuity witness on `DASEPState 3 2 2` for `ParticleAction`: states with `1^2`, card `3`,
and `lam22` achieve distinct $S_2$-orbit averages `c`, `u * c`, `u^2 * c`, satisfying
`IsPolynomialHomomesic` while failing unspecialized `IsGroupHomomesic`. -/
theorem nonvacuity_dasep322_particle :
    let π := dasepStationaryPolyℚ (n := 3) (p := 2) (q := 2) (by decide) (by decide)
    let c := π ((trivialBinaryWord 3 2 (by decide)).toDASEPState (by decide))
    Combinatorics.IsPolynomialHomomesic (Equiv.Perm (Fin 2)) π ∧
      ¬ Combinatorics.IsGroupHomomesic ℚ (Equiv.Perm (Fin 2)) π ∧
      (∃ μ₀ μ₁ μ₂ : DASEPState 3 2 2, dasepToPartition μ₀ = trivialRectDiagram 2 2 (by decide) ∧
        (dasepToPartition μ₁).1.card = 3 ∧ dasepToPartition μ₂ = lam22 ∧
        (∀ h₀ : (MulAction.orbit (Equiv.Perm (Fin 2)) μ₀).Finite,
          Combinatorics.orbitAvg ℚ π μ₀ h₀ = c) ∧
        (∀ h₁ : (MulAction.orbit (Equiv.Perm (Fin 2)) μ₁).Finite,
          Combinatorics.orbitAvg ℚ π μ₁ h₁ = dasepUℚ ^ 1 * c) ∧
        (∀ h₂ : (MulAction.orbit (Equiv.Perm (Fin 2)) μ₂).Finite,
          Combinatorics.orbitAvg ℚ π μ₂ h₂ = dasepUℚ ^ 2 * c) ∧
        c ≠ dasepUℚ ^ 1 * c ∧ dasepUℚ ^ 1 * c ≠ dasepUℚ ^ 2 * c ∧ c ≠ dasepUℚ ^ 2 * c) := by
  dsimp only; obtain ⟨hc01, hc12, hc02⟩ := dasep322_eval_sep
  obtain ⟨h0, h1, h2⟩ := card_part_sub_322
  refine ⟨isPolynomialHomomesic_particlePerm _ _,
    not_isGroupHomomesic_of_avg_ne hc01
      (fun _ ↦ by rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, h0, pow_zero, one_mul])
      (fun _ ↦ by rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, h1]),
    st110, st210, st220, dasepToPartition_toDASEPState _ _, by omega, dasepToPartition_st220,
    fun _ ↦ by rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, h0, pow_zero, one_mul],
    fun _ ↦ by rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, h1],
    fun _ ↦ by rw [orbitAvg_particlePerm_dasepStationaryPolyℚ, h2], hc01, hc12, hc02⟩
end

section
open scoped SiteAction

/-- Non-vacuity witness on `DASEPState 3 2 2` for `SiteAction`: states with `1^2`, card `3`,
and `lam22` achieve distinct $S_3$-orbit averages `c`, `u * c`, `u^2 * c`, satisfying
`IsPolynomialHomomesic` while failing unspecialized `IsGroupHomomesic`. -/
theorem nonvacuity_dasep322_site :
    let π := dasepStationaryPolyℚ (n := 3) (p := 2) (q := 2) (by decide) (by decide)
    let c := π ((trivialBinaryWord 3 2 (by decide)).toDASEPState (by decide))
    Combinatorics.IsPolynomialHomomesic (Equiv.Perm (Fin 3)) π ∧
      ¬ Combinatorics.IsGroupHomomesic ℚ (Equiv.Perm (Fin 3)) π ∧
      (∃ μ₀ μ₁ μ₂ : DASEPState 3 2 2, dasepToPartition μ₀ = trivialRectDiagram 2 2 (by decide) ∧
        (dasepToPartition μ₁).1.card = 3 ∧ dasepToPartition μ₂ = lam22 ∧
        (∀ h₀ : (MulAction.orbit (Equiv.Perm (Fin 3)) μ₀).Finite,
          Combinatorics.orbitAvg ℚ π μ₀ h₀ = c) ∧
        (∀ h₁ : (MulAction.orbit (Equiv.Perm (Fin 3)) μ₁).Finite,
          Combinatorics.orbitAvg ℚ π μ₁ h₁ = dasepUℚ ^ 1 * c) ∧
        (∀ h₂ : (MulAction.orbit (Equiv.Perm (Fin 3)) μ₂).Finite,
          Combinatorics.orbitAvg ℚ π μ₂ h₂ = dasepUℚ ^ 2 * c) ∧
        c ≠ dasepUℚ ^ 1 * c ∧ dasepUℚ ^ 1 * c ≠ dasepUℚ ^ 2 * c ∧ c ≠ dasepUℚ ^ 2 * c) := by
  dsimp only; obtain ⟨hc01, hc12, hc02⟩ := dasep322_eval_sep
  obtain ⟨h0, h1, h2⟩ := card_part_sub_322
  refine ⟨isPolynomialHomomesic_sitePerm _ _,
    not_isGroupHomomesic_of_avg_ne hc01
      (fun _ ↦ by rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, h0, pow_zero, one_mul])
      (fun _ ↦ by rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, h1]),
    st110, st210, st220, dasepToPartition_toDASEPState _ _, by omega, dasepToPartition_st220,
    fun _ ↦ by rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, h0, pow_zero, one_mul],
    fun _ ↦ by rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, h1],
    fun _ ↦ by rw [orbitAvg_sitePerm_dasepStationaryPolyℚ, h2], hc01, hc12, hc02⟩
end

end NonVacuity

end Papers.arxiv_2312_09427
