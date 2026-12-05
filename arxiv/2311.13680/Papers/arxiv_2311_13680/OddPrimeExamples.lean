module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.CliffordEquivalence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Isometry Pullback and Odd Prime-Power Examples ($B_{q^r}$, $B_3$, and $B_9$)

Formalization of isometry pullback of higher-gauging data (`higherGaugingComap`) together with the
odd prime-power Chern–Simons examples $B_{q^r}$, $B_3$ (Section 2.3.1, Fig. 4), and $B_9$
(Section 2.3.2, Fig. 5, `Qudit_codes_and_CFTs_arXiv.tex`, lines 605–746) of Matthew Buican and
Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological Surfaces*
(`arXiv:2311.13680v1`), proved from standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13680

open TauCeti

universe u v

/-! ### 0. Isometry Pullback of Higher-Gauging Data -/

section Comap

/-- Pull back a `HigherGauging B` along a quadratic isometry `ψ : A ≃_q B`. -/
@[expose] def higherGaugingComap {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B) : HigherGauging A where
  Q := D.Q.comap ψ.toAddEquiv.toAddMonoidHom
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ D.ξ ⟨ψ g.1, g.2⟩ ⟨ψ h.1, h.2⟩) fun h₁ h₂ ↦ by
        have heq : (⟨ψ (h₁ + h₂).1, (h₁ + h₂).2⟩ : D.Q) =
            ⟨ψ h₁.1, h₁.2⟩ + ⟨ψ h₂.1, h₂.2⟩ := Subtype.ext (map_add ψ h₁.1 h₂.1)
        rw [heq, map_add])
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      have heq : (⟨ψ (g₁ + g₂).1, (g₁ + g₂).2⟩ : D.Q) =
          ⟨ψ g₁.1, g₁.2⟩ + ⟨ψ g₂.1, g₂.2⟩ := Subtype.ext (map_add ψ g₁.1 g₂.1)
      change D.ξ ⟨ψ (g₁ + g₂).1, (g₁ + g₂).2⟩ ⟨ψ h.1, h.2⟩ =
        D.ξ ⟨ψ g₁.1, g₁.2⟩ ⟨ψ h.1, h.2⟩ + D.ξ ⟨ψ g₂.1, g₂.2⟩ ⟨ψ h.1, h.2⟩
      rw [heq, map_add]; rfl
  diag_eq g := (D.diag_eq ⟨ψ g.1, g.2⟩).trans (ψ.map_app g.1)

@[simp] theorem higherGaugingComap_Q
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B) :
    (higherGaugingComap ψ D).Q = D.Q.comap ψ.toAddEquiv.toAddMonoidHom := by rfl

@[simp] theorem higherGaugingComap_xi
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B)
    (g h : (higherGaugingComap ψ D).Q) :
    (higherGaugingComap ψ D).ξ g h = D.ξ ⟨ψ g.1, g.2⟩ ⟨ψ h.1, h.2⟩ := by rfl

@[simp]
theorem mem_orbifoldSubgroup_higherGaugingComap_iff
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B) (pq : foldedBulk A) :
    pq ∈ orbifoldSubgroup (higherGaugingComap ψ D) ↔ (ψ pq.1, ψ pq.2) ∈ orbifoldSubgroup D := by
  rw [mem_orbifoldSubgroup_iff, mem_orbifoldSubgroup_iff]
  have hdiff : ψ (pq.2 - pq.1) = ψ pq.2 - ψ pq.1 := map_sub ψ pq.2 pq.1
  constructor
  · rintro ⟨hq, hsec⟩
    have hq' : ψ pq.2 - ψ pq.1 ∈ D.Q := by
      change ψ (pq.2 - pq.1) ∈ D.Q at hq; rwa [← hdiff]
    refine ⟨hq', (mem_orbifoldSector_iff_pairing D ⟨ψ pq.2 - ψ pq.1, hq'⟩ (ψ pq.1)).mpr fun h ↦ ?_⟩
    let h' : (higherGaugingComap ψ D).Q := ⟨ψ.symm h.1, by
      change ψ (ψ.symm h.1) ∈ D.Q; rw [ψ.apply_symm_apply]; exact h.2⟩
    have h0 := (mem_orbifoldSector_iff_pairing (higherGaugingComap ψ D) ⟨pq.2 - pq.1, hq⟩ pq.1).mp
      hsec h'
    have hpair : B.toFiniteBilinearModule.pairing h.1 (ψ pq.1) =
        A.toFiniteBilinearModule.pairing h'.1 pq.1 := by
      have hm := ψ.toHom.map_pairing h'.1 pq.1
      simp only [FiniteQuadraticModule.Isometry.toHom_apply] at hm
      rw [show ψ h'.1 = h.1 from ψ.apply_symm_apply h.1] at hm
      exact hm
    have hxi : (higherGaugingComap ψ D).ξ h' ⟨pq.2 - pq.1, hq⟩ =
        D.ξ h ⟨ψ pq.2 - ψ pq.1, hq'⟩ := by
      rw [higherGaugingComap_xi,
        show (⟨ψ h'.1, h'.2⟩ : D.Q) = h from Subtype.ext (ψ.apply_symm_apply h.1),
        show (⟨ψ (pq.2 - pq.1), hq⟩ : D.Q) = ⟨ψ pq.2 - ψ pq.1, hq'⟩ from Subtype.ext hdiff]
    rw [hpair, ← hxi]; exact h0
  · rintro ⟨hq, hsec⟩
    have hq' : pq.2 - pq.1 ∈ (higherGaugingComap ψ D).Q := by
      change ψ (pq.2 - pq.1) ∈ D.Q; rwa [hdiff]
    refine ⟨hq', (mem_orbifoldSector_iff_pairing (higherGaugingComap ψ D)
      ⟨pq.2 - pq.1, hq'⟩ pq.1).mpr fun h ↦ ?_⟩
    have h0 := (mem_orbifoldSector_iff_pairing D ⟨ψ pq.2 - ψ pq.1, hq⟩ (ψ pq.1)).mp hsec
      ⟨ψ h.1, h.2⟩
    have hpair : A.toFiniteBilinearModule.pairing h.1 pq.1 =
        B.toFiniteBilinearModule.pairing (ψ h.1) (ψ pq.1) := by
      have hm := ψ.toHom.map_pairing h.1 pq.1
      simp only [FiniteQuadraticModule.Isometry.toHom_apply] at hm
      exact hm.symm
    have hxi : (higherGaugingComap ψ D).ξ h ⟨pq.2 - pq.1, hq'⟩ =
        D.ξ ⟨ψ h.1, h.2⟩ ⟨ψ pq.2 - ψ pq.1, hq⟩ := by
      rw [higherGaugingComap_xi,
        show (⟨ψ (pq.2 - pq.1), hq'⟩ : D.Q) = ⟨ψ pq.2 - ψ pq.1, hq⟩ from Subtype.ext hdiff]
    rw [hpair, hxi]; exact h0

theorem isSelfDualSurface_higherGaugingComap_iff
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B) :
    IsSelfDualSurface (higherGaugingComap ψ D) ↔ IsSelfDualSurface D := by
  rw [isSelfDualSurface_iff, isSelfDualSurface_iff, orbifoldSubgroup_dualGauging,
    orbifoldSubgroup_dualGauging]
  constructor
  · intro h; ext ⟨p, q⟩
    have hpq := eq_iff_iff.mp
      (congrArg (fun H : AddSubgroup (foldedBulk A) ↦ (ψ.symm p, ψ.symm q) ∈ H) h)
    rw [mem_dualSubgroup_iff, mem_orbifoldSubgroup_higherGaugingComap_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff, ψ.apply_symm_apply, ψ.apply_symm_apply] at hpq
    rwa [mem_dualSubgroup_iff]
  · intro h; ext ⟨p, q⟩
    have hpq := eq_iff_iff.mp
      (congrArg (fun H : AddSubgroup (foldedBulk B) ↦ (ψ p, ψ q) ∈ H) h)
    rw [mem_dualSubgroup_iff] at hpq
    rwa [mem_dualSubgroup_iff, mem_orbifoldSubgroup_higherGaugingComap_iff,
      mem_orbifoldSubgroup_higherGaugingComap_iff]

theorem isInvertibleSurface_higherGaugingComap_iff
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (ψ : FiniteQuadraticModule.Isometry A B) (D : HigherGauging B) :
    IsInvertibleSurface (higherGaugingComap ψ D) ↔ IsInvertibleSurface D := by
  rw [isInvertibleSurface_iff hA, isInvertibleSurface_iff hB]
  constructor
  · intro h g hg
    have hg' : ψ.symm g.1 ∈ (higherGaugingComap ψ D).Q := by
      change ψ (ψ.symm g.1) ∈ D.Q; rw [ψ.apply_symm_apply]; exact g.2
    have h0 := h ⟨ψ.symm g.1, hg'⟩ fun k ↦ by
      have hk := hg ⟨ψ k.1, k.2⟩
      rwa [higherGaugingComap_xi,
        show (⟨ψ (ψ.symm g.1), hg'⟩ : D.Q) = g from Subtype.ext (ψ.apply_symm_apply g.1)]
    have hval : ψ.symm g.1 = 0 := congrArg Subtype.val h0
    exact Subtype.ext (by rw [← ψ.apply_symm_apply g.1, hval, map_zero]; rfl)
  · intro h g hg
    have h0 := h ⟨ψ g.1, g.2⟩ fun k ↦ by
      have hk' : ψ.symm k.1 ∈ (higherGaugingComap ψ D).Q := by
        change ψ (ψ.symm k.1) ∈ D.Q; rw [ψ.apply_symm_apply]; exact k.2
      have hk := hg ⟨ψ.symm k.1, hk'⟩
      rwa [higherGaugingComap_xi,
        show (⟨ψ (ψ.symm k.1), hk'⟩ : D.Q) = k from Subtype.ext (ψ.apply_symm_apply k.1)] at hk
    have hval : ψ g.1 = 0 := congrArg Subtype.val h0
    exact Subtype.ext (ψ.injective (hval.trans (map_zero ψ).symm))

/-- Canonical quadratic isometry between `(⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule` and
`b.toModule`. -/
@[expose] noncomputable def fin1BlockIsometry (b : PrimeBlock) :
    FiniteQuadraticModule.Isometry (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule b.toModule where
  toLinearEquiv :=
    { toFun := (· 0), invFun := fun x _ ↦ x
      left_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' x := by dsimp; rw [FiniteQuadraticModule.pi_quadratic, Fintype.sum_unique]; rfl

end Comap

/-! ### 1. Odd Prime-Power Theories $B_{q^r}$ and Section 2.3 Examples ($B_3$, $B_9$) -/

/-- Canonical additive equivalence identifying `FiniteQuadraticModule.oddCyclic m hm θ` with
`ZMod m`, preventing `(oddCyclic ...).carrier` opacity under `module` transparency. -/
@[expose] def oddCyclicEquivZMod (m : ℕ) (hm : Odd m) (θ : ℤ) :
    FiniteQuadraticModule.oddCyclic m hm θ ≃+ ZMod m where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem oddCyclic_quadratic_apply {m : ℕ} (hm : Odd m) (θ : ℤ)
    (x : FiniteQuadraticModule.oddCyclic m hm θ) :
    (FiniteQuadraticModule.oddCyclic m hm θ).quadratic x =
      ZMod.toRatAddCircle m ((θ : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) *
        oddCyclicEquivZMod m hm θ x ^ 2) :=
  FiniteQuadraticModule.oddCyclic_quadratic m hm θ (oddCyclicEquivZMod m hm θ x)

private theorem oddCyclic_pairing_apply {m : ℕ} (hm : Odd m) (θ : ℤ)
    (x y : FiniteQuadraticModule.oddCyclic m hm θ) :
    (FiniteQuadraticModule.oddCyclic m hm θ).toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle m ((θ : ZMod m) * oddCyclicEquivZMod m hm θ x *
        oddCyclicEquivZMod m hm θ y) :=
  FiniteQuadraticModule.oddCyclic_pairing m hm θ (oddCyclicEquivZMod m hm θ x)
    (oddCyclicEquivZMod m hm θ y)

/-- Odd prime-power `PrimeBlock` realizing `B_{q^{r+1}}` (`L = 2`). -/
abbrev bOddBlock (q r : ℕ) (hq : Odd q) : PrimeBlock :=
  .odd q r hq 2 <| by
    obtain ⟨t, ht⟩ := hq.pow (n := r + 1)
    refine ⟨1, -t, ?_⟩
    have hcast : ((q ^ (r + 1) : ℕ) : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    linarith

/-- Odd prime-power `PrimeBlock` realizing `A_{q^{r+1}}` (`L = 4`). -/
abbrev aOddBlock (q r : ℕ) (hq : Odd q) : PrimeBlock :=
  .odd q r hq 4 <| by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    obtain ⟨t, ht⟩ := hq.pow (n := r + 1)
    refine IsCoprime.pow_right ⟨1, -t, ?_⟩
    have hcast : ((q ^ (r + 1) : ℕ) : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    linarith

theorem oddCyclic_two_quadratic {m : ℕ} (hm : Odd m)
    (p : FiniteQuadraticModule.oddCyclic m hm 2) :
    (FiniteQuadraticModule.oddCyclic m hm 2).quadratic p =
      ZMod.toRatAddCircle m (oddCyclicEquivZMod m hm 2 p ^ 2) := by
  rw [oddCyclic_quadratic_apply]
  congr 1
  have hmul : (2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
    have hnat : 2 * ((m + 1) / 2) = m + 1 := by
      obtain ⟨t, rfl⟩ := hm
      omega
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_one,
      CharP.cast_eq_zero, zero_add]
  calc ((2 : ℤ) : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m) * oddCyclicEquivZMod m hm 2 p ^ 2
      = ((2 : ZMod m) * (((m + 1) / 2 : ℕ) : ZMod m)) * oddCyclicEquivZMod m hm 2 p ^ 2 := by
        push_cast; rfl
    _ = oddCyclicEquivZMod m hm 2 p ^ 2 := by rw [hmul, one_mul]

theorem topSpin_oddCyclic_two {m : ℕ} (hm : Odd m)
    (p : FiniteQuadraticModule.oddCyclic m hm 2) :
    topSpin (FiniteQuadraticModule.oddCyclic m hm 2) p =
      expCircle (ZMod.toRatAddCircle m (oddCyclicEquivZMod m hm 2 p ^ 2)) := by
  rw [topSpin_apply, oddCyclic_two_quadratic hm p]

/-- Every odd-cardinality Abelian MTC (in particular `B_{q^r}`) has trivial $F$-symbols in
every cyclic basis (`Qudit_codes_and_CFTs_arXiv.tex`, L615). -/
theorem fSymbol_eq_one_of_odd_card {A : FiniteQuadraticModule.{u}} (hodd : Odd (Nat.card A))
    (B : CyclicBasis A) (g h k : A) : fSymbol B g h k = 1 := by
  rw [← expCircle_fPhase, fPhase_def]
  dsimp only
  have hzero : (∑ i : Fin B.m,
      (coord B g i * (if coord B h i + coord B k i < B.n i then 0 else B.n i)) •
        A.quadratic (basisElem B i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hdvd : B.n i ∣ Nat.card A := by
      have hcard : Nat.card A = ∏ j : Fin B.m, B.n j := by
        rw [Nat.card_congr B.equiv.symm.toEquiv, Nat.card_pi]
        simp
      rw [hcard]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hni_odd : Odd (B.n i) := hodd.of_dvd_nat hdvd
    have hq : B.n i • A.quadratic (basisElem B i) = 0 :=
      A.nsmul_quadratic_of_odd hni_odd (basisElem B i) (nsmul_basisElem B i)
    split_ifs
    · simp
    · rw [mul_nsmul', hq, smul_zero]
  rw [hzero, AddChar.map_zero_eq_one]

/-- Higher gauging of an arbitrary subgroup $Q \le \mathbb{Z}_m$ in $B_m$ (`L = 2`, odd $m$)
with trivial discrete torsion. -/
noncomputable def bOddGauging {m : ℕ} (hm : Odd m)
    (Q : AddSubgroup (FiniteQuadraticModule.oddCyclic m hm 2)) :
    HigherGauging (FiniteQuadraticModule.oddCyclic m hm 2) where
  Q := Q
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle m
        (oddCyclicEquivZMod m hm 2 g.1 * oddCyclicEquivZMod m hm 2 h.1)) fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        simp only [AddSubgroup.coe_add, map_add, mul_add])
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle m
          (oddCyclicEquivZMod m hm 2 (g₁ + g₂).1 * oddCyclicEquivZMod m hm 2 h.1) =
        ZMod.toRatAddCircle m (oddCyclicEquivZMod m hm 2 g₁.1 * oddCyclicEquivZMod m hm 2 h.1) +
          ZMod.toRatAddCircle m (oddCyclicEquivZMod m hm 2 g₂.1 * oddCyclicEquivZMod m hm 2 h.1)
      rw [← map_add]; congr 1
      simp only [AddSubgroup.coe_add, map_add, add_mul]
  diag_eq g := by
    change ZMod.toRatAddCircle m
        (oddCyclicEquivZMod m hm 2 g.1 * oddCyclicEquivZMod m hm 2 g.1) =
      (FiniteQuadraticModule.oddCyclic m hm 2).quadratic g.1
    rw [oddCyclic_two_quadratic hm g.1, sq]

@[simp] theorem bOddGauging_Q {m : ℕ} (hm : Odd m)
    (Q : AddSubgroup (FiniteQuadraticModule.oddCyclic m hm 2)) :
    (bOddGauging hm Q).Q = Q := by rfl

@[simp] theorem bOddGauging_xi {m : ℕ} (hm : Odd m)
    (Q : AddSubgroup (FiniteQuadraticModule.oddCyclic m hm 2))
    (g h : (bOddGauging hm Q).Q) :
    (bOddGauging hm Q).ξ g h =
      ZMod.toRatAddCircle m (oddCyclicEquivZMod m hm 2 g.1 * oddCyclicEquivZMod m hm 2 h.1) := by
  rfl

theorem mem_orbifoldSubgroup_bOddGauging_iff {m : ℕ} (hm : Odd m)
    (Q : AddSubgroup (FiniteQuadraticModule.oddCyclic m hm 2))
    (pq : foldedBulk (FiniteQuadraticModule.oddCyclic m hm 2)) :
    pq ∈ orbifoldSubgroup (bOddGauging hm Q) ↔
      pq.2 - pq.1 ∈ Q ∧ ∀ h ∈ Q,
        oddCyclicEquivZMod m hm 2 h *
          (oddCyclicEquivZMod m hm 2 pq.1 + oddCyclicEquivZMod m hm 2 pq.2) = 0 := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  rw [mem_orbifoldSubgroup_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ⟨hq, fun h hh ↦ ?_⟩, fun ⟨hq, hsec⟩ ↦ ⟨hq, ?_⟩⟩
  · have hp := (mem_orbifoldSector_iff_pairing _ _ _).mp hsec ⟨h, hh⟩
    rw [oddCyclic_pairing_apply, bOddGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero,
      map_sub] at hp
    have hid : ((2 : ℤ) : ZMod m) * oddCyclicEquivZMod m hm 2 h *
          oddCyclicEquivZMod m hm 2 pq.1 +
        oddCyclicEquivZMod m hm 2 h *
          (oddCyclicEquivZMod m hm 2 pq.2 - oddCyclicEquivZMod m hm 2 pq.1) =
        oddCyclicEquivZMod m hm 2 h *
          (oddCyclicEquivZMod m hm 2 pq.1 + oddCyclicEquivZMod m hm 2 pq.2) := by
      push_cast; ring
    exact hid ▸ hp
  · rw [mem_orbifoldSector_iff_pairing]; intro h
    rw [oddCyclic_pairing_apply, bOddGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero, map_sub]
    have hid : ((2 : ℤ) : ZMod m) * oddCyclicEquivZMod m hm 2 h.1 *
          oddCyclicEquivZMod m hm 2 pq.1 +
        oddCyclicEquivZMod m hm 2 h.1 *
          (oddCyclicEquivZMod m hm 2 pq.2 - oddCyclicEquivZMod m hm 2 pq.1) =
        oddCyclicEquivZMod m hm 2 h.1 *
          (oddCyclicEquivZMod m hm 2 pq.1 + oddCyclicEquivZMod m hm 2 pq.2) := by
      push_cast; ring
    exact hid.symm ▸ hsec h.1 h.2

/-- Single-qudit decomposition for $B_3$ (`SU(3)_1`). -/
abbrev b3Decomp : MTCDecomposition := ⟨1, fun _ ↦ bOddBlock 3 0 (by decide)⟩

private theorem zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [left; (right; left); (right; right)] <;> rfl

private theorem zmod9_subgroup_cases (Q : AddSubgroup (ZMod 9)) :
    Q = ⊥ ∨ Q = AddSubgroup.zmultiples (3 : ZMod 9) ∨ Q = ⊤ := by
  have hgen1 : ∀ x : ZMod 9, IsUnit x → AddSubgroup.zmultiples x = ⊤ := fun x hx ↦ by
    rw [eq_top_iff]; intro y _
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(((hx.unit⁻¹ : (ZMod 9)ˣ) * y).val : ℤ), ?_⟩
    calc ((((hx.unit⁻¹ : (ZMod 9)ˣ) * y).val : ℤ) • x)
        = x * (((hx.unit⁻¹ : (ZMod 9)ˣ) : ZMod 9) * y) := by
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
      _ = ((hx.unit * hx.unit⁻¹ : (ZMod 9)ˣ) : ZMod 9) * y := by
          rw [Units.val_mul, hx.unit_spec, mul_assoc]
      _ = y := by simp
  by_cases hunit : ∃ x ∈ Q, IsUnit x
  · obtain ⟨x, hx, hxu⟩ := hunit
    right; right; exact eq_top_iff.mpr ((hgen1 x hxu) ▸ AddSubgroup.zmultiples_le.mpr hx)
  · push Not at hunit
    have h3dvd : ∀ x ∈ Q, (3 : ZMod 9) = x ∨ x = 0 ∨ (6 : ZMod 9) = x := fun x hx ↦ by
      have hnu := hunit x hx
      fin_cases x
      · right; left; rfl
      · exact absurd (by decide : IsUnit (1 : ZMod 9)) hnu
      · exact absurd (by decide : IsUnit (2 : ZMod 9)) hnu
      · left; rfl
      · exact absurd (by decide : IsUnit (4 : ZMod 9)) hnu
      · exact absurd (by decide : IsUnit (5 : ZMod 9)) hnu
      · right; right; rfl
      · exact absurd (by decide : IsUnit (7 : ZMod 9)) hnu
      · exact absurd (by decide : IsUnit (8 : ZMod 9)) hnu
    by_cases h3 : (3 : ZMod 9) ∈ Q
    · right; left; refine le_antisymm (fun x hx ↦ ?_) (AddSubgroup.zmultiples_le.mpr h3)
      rcases h3dvd x hx with rfl | rfl | rfl
      · exact AddSubgroup.mem_zmultiples (3 : ZMod 9)
      · exact AddSubgroup.zero_mem _
      · exact (show (6 : ZMod 9) = (2 : ℤ) • (3 : ZMod 9) by decide) ▸
          AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples (3 : ZMod 9)) 2
    · by_cases h6 : (6 : ZMod 9) ∈ Q
      · exact absurd ((show (3 : ZMod 9) = -(6 : ZMod 9) by decide) ▸ Q.neg_mem h6) h3
      · left; rw [eq_bot_iff]; intro x hx
        rcases h3dvd x hx with rfl | rfl | rfl
        · exact absurd hx h3
        · rfl
        · exact absurd hx h6

/-- Topological spins in $B_3$ (`SU(3)_1`): $h_0 = 0$, $h_1 = h_2 = 1/3$. -/
theorem topSpin_b3 (p : FiniteQuadraticModule.oddCyclic 3 (by decide) 2) :
    (oddCyclicEquivZMod 3 (by decide) 2 p = 0 →
      topSpin (FiniteQuadraticModule.oddCyclic 3 (by decide) 2) p = 1) ∧
    (oddCyclicEquivZMod 3 (by decide) 2 p = 1 ∨ oddCyclicEquivZMod 3 (by decide) 2 p = 2 →
      topSpin (FiniteQuadraticModule.oddCyclic 3 (by decide) 2) p =
        expCircle ((1 / 3 : ℚ) : AddCircle (1 : ℚ))) := by
  refine ⟨fun hp ↦ by
      have hp0 : p = 0 :=
        (oddCyclicEquivZMod 3 (by decide) 2).injective
          (hp.trans (oddCyclicEquivZMod 3 (by decide) 2).map_zero.symm)
      subst hp0; exact topSpin_zero _,
    fun hp ↦ ?_⟩
  rw [topSpin_oddCyclic_two]
  rcases hp with h | h <;> rw [h]
  · rw [show (1 : ZMod 3) ^ 2 = ((1 : ℕ) : ZMod 3) by decide, ZMod.toRatAddCircle_natCast]; rfl
  · rw [show (2 : ZMod 3) ^ 2 = ((1 : ℕ) : ZMod 3) by decide, ZMod.toRatAddCircle_natCast]; rfl

/-- Exhaustive description of the two orbifold subgroups of $B_3$ (`L622-L625`):
$\mathcal{T} = \{(0,0),(1,1),(2,2)\}$ and $\mathcal{T}/\mathbb{Z}_3 = \{(0,0),(1,2),(2,1)\}$. -/
theorem b3_orbifoldSubgroup_mem
    (pq : foldedBulk (FiniteQuadraticModule.oddCyclic 3 (by decide) 2)) :
    (pq ∈ orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊥) ↔
      oddCyclicEquivZMod 3 (by decide) 2 pq.1 = oddCyclicEquivZMod 3 (by decide) 2 pq.2) ∧
    (pq ∈ orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊤) ↔
      oddCyclicEquivZMod 3 (by decide) 2 pq.2 = -oddCyclicEquivZMod 3 (by decide) 2 pq.1) := by
  let e := oddCyclicEquivZMod 3 (by decide) 2
  refine ⟨?_, ?_⟩
  · rw [mem_orbifoldSubgroup_bOddGauging_iff]
    constructor
    · rintro ⟨hq, _⟩
      exact (sub_eq_zero.mp (by rw [← map_sub e, (AddSubgroup.mem_bot.mp hq), map_zero])).symm
    · intro h
      refine ⟨sub_eq_zero.mpr (e.injective (h.symm)), fun h' hh' ↦ ?_⟩
      rw [AddSubgroup.mem_bot.mp hh', map_zero, zero_mul]
  · rw [mem_orbifoldSubgroup_bOddGauging_iff]
    refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun hq ↦ ⟨trivial, fun _ _ ↦ by rw [hq, add_neg_cancel, mul_zero]⟩⟩
    have h1 := hsec (e.symm 1) trivial
    rw [e.apply_symm_apply, one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1

/-- Exhaustive classification of all Lagrangian subgroups of $B_3 \times \overline{B_3}$:
only the Cardy boundary ($\mathcal{T}$) and the $\mathbb{Z}_3$ orbifold
($\mathcal{T}/\mathbb{Z}_3$). -/
theorem b3_lagrangian_exhaustive
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.oddCyclic 3 (by decide) 2)) //
      (foldedBulk (FiniteQuadraticModule.oddCyclic 3 (by decide) 2)).IsLagrangian L}) :
    L.1 = orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊥) ∨
      L.1 = orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊤) := by
  let e := oddCyclicEquivZMod 3 (by decide) 2
  let A := FiniteQuadraticModule.oddCyclic 3 (by decide) 2
  have nd : A.IsNondegenerate :=
    (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 3 (by decide) 2).mpr (by decide)
  have hsub_eq : ∀ H : AddSubgroup (foldedBulk A),
      Nat.card H = 3 → L.1 ≤ H → L.1 = H := fun H hH hle ↦ by
    have hLcard : Nat.card L.1 = 3 := by
      have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ L.2.toFiniteBilinearModule
        ((isNondegenerate_foldedBulk _).mpr nd)
      change Nat.card L.1 ^ 2 = Nat.card (A × A) at hsq
      rw [Nat.card_prod, FiniteQuadraticModule.natCard_oddCyclic] at hsq
      nlinarith
    let _ : Fintype L.1 := Fintype.ofFinite _
    let _ : Fintype H := Fintype.ofFinite _
    exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hH, hLcard])
  have hQcard : ∀ Q : AddSubgroup (ZMod 3), Q = ⊥ ∨ Q = ⊤ := fun Q ↦ by
    by_cases h1 : (1 : ZMod 3) ∈ Q
    · right; rw [eq_top_iff]; intro x _
      rcases zmod3_cases x with rfl | rfl | rfl
      · exact Q.zero_mem
      · exact h1
      · exact (show (2 : ZMod 3) = 1 + 1 by decide) ▸ Q.add_mem h1 h1
    · by_cases h2 : (2 : ZMod 3) ∈ Q
      · exact absurd ((show (1 : ZMod 3) = -2 by decide) ▸ Q.neg_mem h2) h1
      · left; rw [eq_bot_iff]; intro x hx
        rcases zmod3_cases x with rfl | rfl | rfl
        · rfl
        · exact absurd hx h1
        · exact absurd hx h2
  let diff : foldedBulk A →+ ZMod 3 :=
    AddMonoidHom.mk' (fun pq ↦ e pq.2 - e pq.1) fun x y ↦ by
      change e (x.2 + y.2) - e (x.1 + y.1) = _; simp only [map_add]; ring
  have hIsoQ : ∀ pq ∈ L.1, e pq.1 ^ 2 = e pq.2 ^ 2 := fun pq hpq ↦ by
    have hq := ((foldedBulk A).isIsotropic_def).mp L.2.isIsotropic pq hpq
    rw [foldedBulk_quadratic, oddCyclic_two_quadratic, oddCyclic_two_quadratic, sub_eq_zero] at hq
    exact ZMod.toRatAddCircle_injective 3 hq
  rcases hQcard (L.1.map diff) with hbot | htop
  · left
    refine hsub_eq _ (by rw [card_orbifoldSubgroup nd, FiniteQuadraticModule.natCard_oddCyclic])
      fun pq hpq ↦ ?_
    rw [(b3_orbifoldSubgroup_mem pq).1]
    exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp
      (hbot ▸ AddSubgroup.mem_map_of_mem diff hpq))).symm
  · right
    refine hsub_eq _ (by rw [card_orbifoldSubgroup nd, FiniteQuadraticModule.natCard_oddCyclic])
      fun pq hpq ↦ ?_
    rw [(b3_orbifoldSubgroup_mem pq).2]
    obtain ⟨w, hw, hwd⟩ := (htop ▸ trivial : (1 : ZMod 3) ∈ L.1.map diff)
    change e w.2 - e w.1 = 1 at hwd
    have hwq : e w.2 = e w.1 + 1 := by linear_combination hwd
    have hwsq := hIsoQ w hw; rw [hwq] at hwsq
    have hw1 : e w.1 = 1 := by
      rcases zmod3_cases (e w.1) with h | h | h
      · rw [h] at hwsq; exact absurd hwsq (by decide)
      · exact h
      · rw [h] at hwsq; exact absurd hwsq (by decide)
    have hw2 : e w.2 = 2 := by rw [hwq, hw1]; decide
    have hb := ((foldedBulk A).toFiniteBilinearModule.isIsotropic_def).mp
      L.2.isIsotropic.toFiniteBilinearModule pq hpq w hw
    rw [foldedBulk_pairing, oddCyclic_pairing_apply, oddCyclic_pairing_apply, sub_eq_zero] at hb
    have hbin := ZMod.toRatAddCircle_injective 3 hb
    rw [hw1, hw2] at hbin
    rcases zmod3_cases (e pq.1) with hp | hp | hp <;>
      rcases zmod3_cases (e pq.2) with hq | hq | hq <;>
      rw [hp, hq] at hbin ⊢
    all_goals first | rfl | exact absurd hbin (by decide)

/-- Explicit graph embedding of Fig. 4 (`Qudit_codes_and_CFTs_arXiv.tex`, L649-L666) mapping
$\mathcal{T} \mapsto \langle X_{(3)} \rangle$ and
$\mathcal{T}/\mathbb{Z}_3 \mapsto \langle Z_{(3)} \rangle$. -/
noncomputable def fig4B3CodeEquiv :
    foldedBulk (FiniteQuadraticModule.oddCyclic 3 (by decide) 2) ≃+
      AbelianPauli (fun _ : Fin 1 ↦ 3) where
  toFun pq :=
    let e := oddCyclicEquivZMod 3 (by decide) 2
    (fun _ ↦ 2 * (e pq.1 + e pq.2), fun _ ↦ 2 * (e pq.1 - e pq.2))
  invFun uv :=
    let e := oddCyclicEquivZMod 3 (by decide) 2
    (e.symm (uv.1 0 + uv.2 0), e.symm (uv.1 0 - uv.2 0))
  left_inv pq := by
    let e := oddCyclicEquivZMod 3 (by decide) 2
    have h4 : (4 : ZMod 3) = 1 := by decide
    refine Prod.ext (e.injective ?_) (e.injective ?_) <;> dsimp <;> rw [e.apply_symm_apply]
    · calc 2 * (e pq.1 + e pq.2) + 2 * (e pq.1 - e pq.2) = 4 * e pq.1 := by ring
        _ = e pq.1 := by rw [h4, one_mul]
    · calc 2 * (e pq.1 + e pq.2) - 2 * (e pq.1 - e pq.2) = 4 * e pq.2 := by ring
        _ = e pq.2 := by rw [h4, one_mul]
  right_inv uv := by
    let e := oddCyclicEquivZMod 3 (by decide) 2
    have h4 : (4 : ZMod 3) = 1 := by decide
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      rw [Fin.eq_zero i] <;> dsimp <;> rw [e.apply_symm_apply, e.apply_symm_apply]
    · calc 2 * ((uv.1 0 + uv.2 0) + (uv.1 0 - uv.2 0)) = 4 * uv.1 0 := by ring
        _ = uv.1 0 := by rw [h4, one_mul]
    · calc 2 * ((uv.1 0 + uv.2 0) - (uv.1 0 - uv.2 0)) = 4 * uv.2 0 := by ring
        _ = uv.2 0 := by rw [h4, one_mul]
  map_add' x y := Prod.ext
    (funext fun _ ↦ by dsimp; simp only [map_add]; ring)
    (funext fun _ ↦ by dsimp; simp only [map_add]; ring)

@[simp] theorem fig4B3CodeEquiv_symm_apply (uv : AbelianPauli (fun _ : Fin 1 ↦ 3)) :
    fig4B3CodeEquiv.symm uv =
      ((oddCyclicEquivZMod 3 (by decide) 2).symm (uv.1 0 + uv.2 0),
       (oddCyclicEquivZMod 3 (by decide) 2).symm (uv.1 0 - uv.2 0)) := by rfl

theorem fig4B3_orbifolds_disjoint_and_images :
    let L₀ := orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊥)
    let L₁ := orbifoldSubgroup (bOddGauging (by decide : Odd 3) ⊤)
    let nd := (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 3 (by decide) 2).mpr (by decide)
    ¬ (orbifoldGraph _).Adj ⟨L₀, isLagrangian_orbifoldSubgroup nd _⟩
        ⟨L₁, isLagrangian_orbifoldSubgroup nd _⟩ ∧
    L₀.map fig4B3CodeEquiv.toAddMonoidHom = AddSubgroup.zmultiples (fun _ ↦ 1, 0) ∧
    L₁.map fig4B3CodeEquiv.toAddMonoidHom = AddSubgroup.zmultiples (0, fun _ ↦ 1) := by
  intro L₀ L₁ nd
  let e := oddCyclicEquivZMod 3 (by decide) 2
  have hinf : L₀ ⊓ L₁ = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨p, q⟩ hpq
    rw [AddSubgroup.mem_inf] at hpq
    rcases hpq with ⟨h0, h1⟩
    dsimp only [L₀] at h0; dsimp only [L₁] at h1
    rw [(b3_orbifoldSubgroup_mem (p, q)).1] at h0
    rw [(b3_orbifoldSubgroup_mem (p, q)).2] at h1
    rcases zmod3_cases (e p) with hp | hp | hp
    · have hq0 : e q = 0 := h0.symm.trans hp
      exact Prod.ext (e.injective (hp.trans (map_zero e).symm))
        (e.injective (hq0.trans (map_zero e).symm))
    · have h12 : (1 : ZMod 3) = -1 := hp.symm.trans (h0.trans (h1.trans (congrArg _ hp)))
      exact absurd h12 (by decide)
    · have h21 : (2 : ZMod 3) = -2 := hp.symm.trans (h0.trans (h1.trans (congrArg _ hp)))
      exact absurd h21 (by decide)
  refine ⟨fun h ↦ by
      rw [orbifoldGraph_adj_iff] at h; have hc := h.2; rw [hinf] at hc; simp at hc,
    ?_, ?_⟩
  · ext ⟨α, β⟩
    rw [AddSubgroup.mem_map_equiv, fig4B3CodeEquiv_symm_apply, (b3_orbifoldSubgroup_mem _).1,
      AddSubgroup.mem_zmultiples_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    constructor
    · intro heq
      have hβ : β 0 = 0 := by
        have h2 : (2 : ZMod 3) * β 0 = 0 := by linear_combination sub_eq_zero.mpr heq
        rcases zmod3_cases (β 0) with h | h | h
        · exact h
        · rw [h] at h2; exact absurd h2 (by decide)
        · rw [h] at h2; exact absurd h2 (by decide)
      refine ⟨((α 0).val : ℤ), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rw [Fin.eq_zero i]; change ((α 0).val : ℤ) • (1 : ZMod 3) = α 0; simp
      · rw [Fin.eq_zero i]; change ((α 0).val : ℤ) • (0 : ZMod 3) = β 0; simp [hβ]
    · rintro ⟨k, hk⟩
      have hβ := congrFun (congrArg Prod.snd hk) 0
      change k • (0 : ZMod 3) = β 0 at hβ; simp only [smul_zero] at hβ
      dsimp only; rw [← hβ, add_zero, sub_zero]
  · ext ⟨α, β⟩
    rw [AddSubgroup.mem_map_equiv, fig4B3CodeEquiv_symm_apply, (b3_orbifoldSubgroup_mem _).2,
      AddSubgroup.mem_zmultiples_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    constructor
    · intro heq
      have hα : α 0 = 0 := by
        have h2 : (2 : ZMod 3) * α 0 = 0 := by linear_combination heq
        rcases zmod3_cases (α 0) with h | h | h
        · exact h
        · rw [h] at h2; exact absurd h2 (by decide)
        · rw [h] at h2; exact absurd h2 (by decide)
      refine ⟨((β 0).val : ℤ), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rw [Fin.eq_zero i]; change ((β 0).val : ℤ) • (0 : ZMod 3) = α 0; simp [hα]
      · rw [Fin.eq_zero i]; change ((β 0).val : ℤ) • (1 : ZMod 3) = β 0; simp
    · rintro ⟨k, hk⟩
      have hα := congrFun (congrArg Prod.fst hk) 0
      change k • (0 : ZMod 3) = α 0 at hα; simp only [smul_zero] at hα
      dsimp only; rw [← hα, zero_add, zero_sub]

/-- Single-qudit decomposition for $B_9$. -/
abbrev b9Decomp : MTCDecomposition := ⟨1, fun _ ↦ bOddBlock 3 1 (by decide)⟩

/-- Exact characterization of the three orbifold subgroups of $B_9$ (`L673-L676`). -/
theorem b9_orbifoldSubgroup_mem
    (pq : foldedBulk (FiniteQuadraticModule.oddCyclic 9 (by decide) 2)) :
    let e := oddCyclicEquivZMod 9 (by decide) 2
    (pq ∈ orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊥) ↔ e pq.1 = e pq.2) ∧
    (pq ∈ orbifoldSubgroup (bOddGauging (by decide : Odd 9)
      (AddSubgroup.zmultiples (e.symm 3))) ↔
        (3 : ZMod 9) * e pq.1 = 0 ∧ (3 : ZMod 9) * e pq.2 = 0) ∧
    (pq ∈ orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊤) ↔ e pq.2 = -e pq.1) := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_orbifoldSubgroup_bOddGauging_iff]
    constructor
    · rintro ⟨hq, _⟩
      exact (sub_eq_zero.mp (by rw [← map_sub e, (AddSubgroup.mem_bot.mp hq), map_zero])).symm
    · intro h
      refine ⟨sub_eq_zero.mpr (e.injective (h.symm)), fun h' hh' ↦ ?_⟩
      rw [AddSubgroup.mem_bot.mp hh', map_zero, zero_mul]
  · rw [mem_orbifoldSubgroup_bOddGauging_iff]
    constructor
    · rintro ⟨hq, hsec⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      have hk' := congrArg e hk
      rw [map_zsmul, e.apply_symm_apply, map_sub] at hk'
      have h3q : (3 : ZMod 9) * (e pq.2 - e pq.1) = 0 := by
        rw [← hk', zsmul_eq_mul]
        calc (3 : ZMod 9) * ((k : ZMod 9) * 3) = (k : ZMod 9) * (3 * 3) := by ring
          _ = 0 := by rw [show (3 * 3 : ZMod 9) = 0 by decide, mul_zero]
      have h3sum := hsec (e.symm 3) (AddSubgroup.mem_zmultiples _)
      rw [e.apply_symm_apply] at h3sum
      have h6p : (6 : ZMod 9) * e pq.1 = 0 := by
        have h : (3 : ZMod 9) * (e pq.1 + e pq.2) - (3 : ZMod 9) * (e pq.2 - e pq.1) =
            6 * e pq.1 := by ring
        rw [← h, h3sum, h3q, sub_zero]
      have hp : (3 : ZMod 9) * e pq.1 = 0 := by
        have h : (3 : ZMod 9) * e pq.1 = -((6 : ZMod 9) * e pq.1) := by
          rw [show (3 : ZMod 9) = -(6 : ZMod 9) by decide]; ring
        rw [h, h6p, neg_zero]
      exact ⟨hp, by linear_combination h3q + hp⟩
    · rintro ⟨hp, hq⟩
      have h3diff : (3 : ZMod 9) * (e pq.2 - e pq.1) = 0 := by linear_combination hq - hp
      have hmem : pq.2 - pq.1 ∈ AddSubgroup.zmultiples (e.symm 3) := by
        have hfin : ∀ x : ZMod 9, (3 : ZMod 9) * x = 0 →
            x ∈ AddSubgroup.zmultiples (3 : ZMod 9) := fun x hx ↦ by
          have hcases : ∀ y : ZMod 9, (3 : ZMod 9) * y = 0 → y = 0 ∨ y = 3 ∨ y = 6 := by decide
          rw [AddSubgroup.mem_zmultiples_iff]
          rcases hcases x hx with rfl | rfl | rfl
          · exact ⟨0, by rw [zero_zsmul]⟩
          · exact ⟨1, by rw [one_zsmul]⟩
          · exact ⟨2, by rw [zsmul_eq_mul]; exact (by decide : ((2 : ℤ) : ZMod 9) * 3 = 6)⟩
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hfin _ h3diff)
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, e.injective ?_⟩
        rw [map_zsmul, e.apply_symm_apply, map_sub]; exact hk
      refine ⟨hmem, fun h hh ↦ ?_⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
      rw [map_zsmul, e.apply_symm_apply, zsmul_eq_mul]
      calc (k : ZMod 9) * 3 * (e pq.1 + e pq.2) =
          (k : ZMod 9) * ((3 : ZMod 9) * e pq.1 + 3 * e pq.2) := by ring
        _ = 0 := by rw [hp, hq, add_zero, mul_zero]
  · rw [mem_orbifoldSubgroup_bOddGauging_iff]
    refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun hq ↦ ⟨trivial, fun _ _ ↦ by rw [hq, add_neg_cancel, mul_zero]⟩⟩
    have h1 := hsec (e.symm 1) trivial
    rw [e.apply_symm_apply, one_mul] at h1
    exact eq_neg_of_add_eq_zero_right h1

/-- Exhaustive classification of all Lagrangian subgroups of $B_9 \times \overline{B_9}$:
only the three orbifolds $\mathcal{T}, \mathcal{T}/\mathbb{Z}_3, \mathcal{T}/\mathbb{Z}_9$. -/
theorem b9_lagrangian_exhaustive
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.oddCyclic 9 (by decide) 2)) //
      (foldedBulk (FiniteQuadraticModule.oddCyclic 9 (by decide) 2)).IsLagrangian L}) :
    let e := oddCyclicEquivZMod 9 (by decide) 2
    L.1 = orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊥) ∨
    L.1 = orbifoldSubgroup (bOddGauging (by decide : Odd 9)
      (AddSubgroup.zmultiples (e.symm 3))) ∨
    L.1 = orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊤) := by
  intro e
  let A := FiniteQuadraticModule.oddCyclic 9 (by decide) 2
  have nd : A.IsNondegenerate :=
    (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 9 (by decide) 2).mpr (by decide)
  have hsub_eq : ∀ H : AddSubgroup (foldedBulk A),
      Nat.card H = 9 → L.1 ≤ H → L.1 = H := fun H hH hle ↦ by
    have hLcard : Nat.card L.1 = 9 := by
      have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ L.2.toFiniteBilinearModule
        ((isNondegenerate_foldedBulk _).mpr nd)
      change Nat.card L.1 ^ 2 = Nat.card (A × A) at hsq
      rw [Nat.card_prod, FiniteQuadraticModule.natCard_oddCyclic] at hsq
      nlinarith
    let _ : Fintype L.1 := Fintype.ofFinite _
    let _ : Fintype H := Fintype.ofFinite _
    exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [hH, hLcard])
  let diff : foldedBulk A →+ ZMod 9 :=
    AddMonoidHom.mk' (fun pq ↦ e pq.2 - e pq.1) fun x y ↦ by
      change e (x.2 + y.2) - e (x.1 + y.1) = _; simp only [map_add]; ring
  have hIsoQ : ∀ pq ∈ L.1, e pq.1 ^ 2 = e pq.2 ^ 2 := fun pq hpq ↦ by
    have hq := ((foldedBulk A).isIsotropic_def).mp L.2.isIsotropic pq hpq
    rw [foldedBulk_quadratic, oddCyclic_two_quadratic, oddCyclic_two_quadratic, sub_eq_zero] at hq
    exact ZMod.toRatAddCircle_injective 9 hq
  rcases zmod9_subgroup_cases (L.1.map diff) with hbot | h3 | htop
  · left
    refine hsub_eq _ (by rw [card_orbifoldSubgroup nd, FiniteQuadraticModule.natCard_oddCyclic])
      fun pq hpq ↦ ?_
    rw [(b9_orbifoldSubgroup_mem pq).1]
    exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp
      (hbot ▸ AddSubgroup.mem_map_of_mem diff hpq))).symm
  · right; left
    refine hsub_eq _ (by rw [card_orbifoldSubgroup nd, FiniteQuadraticModule.natCard_oddCyclic])
      fun pq hpq ↦ ?_
    rw [(b9_orbifoldSubgroup_mem pq).2.1]
    obtain ⟨w, hw, hwd⟩ :=
      (h3 ▸ AddSubgroup.mem_zmultiples (3 : ZMod 9) : (3 : ZMod 9) ∈ L.1.map diff)
    change e w.2 - e w.1 = 3 at hwd
    have hwq : e w.2 = e w.1 + 3 := by linear_combination hwd
    have hwsq := hIsoQ w hw; rw [hwq] at hwsq
    have h6w1 : (6 : ZMod 9) * e w.1 = 0 := by
      have h : (e w.1 + 3) ^ 2 - e w.1 ^ 2 = 6 * e w.1 := calc
        (e w.1 + 3) ^ 2 - e w.1 ^ 2 = 6 * e w.1 + 9 := by ring
        _ = 6 * e w.1 := by rw [show (9 : ZMod 9) = 0 by decide, add_zero]
      linear_combination -(hwsq + h)
    have h3w1 : (3 : ZMod 9) * e w.1 = 0 := by
      have h : (3 : ZMod 9) * e w.1 = -((6 : ZMod 9) * e w.1) := by
        rw [show (3 : ZMod 9) = -(6 : ZMod 9) by decide]; ring
      rw [h, h6w1, neg_zero]
    have hb := ((foldedBulk A).toFiniteBilinearModule.isIsotropic_def).mp
      L.2.isIsotropic.toFiniteBilinearModule pq hpq w hw
    rw [foldedBulk_pairing, oddCyclic_pairing_apply, oddCyclic_pairing_apply, sub_eq_zero] at hb
    have hbin : ((2 : ℤ) : ZMod 9) * e pq.1 * e w.1 - ((2 : ℤ) : ZMod 9) * e pq.2 * e w.2 = 0 :=
      sub_eq_zero.mpr (ZMod.toRatAddCircle_injective 9 hb)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (h3 ▸ AddSubgroup.mem_map_of_mem diff hpq)
    change k • (3 : ZMod 9) = e pq.2 - e pq.1 at hk
    have hdiff3 : (3 : ZMod 9) * (e pq.2 - e pq.1) = 0 := by
      rw [← hk, zsmul_eq_mul, show (3 : ZMod 9) * ((k : ZMod 9) * 3) = k * (3 * 3) by ring,
        show (3 * 3 : ZMod 9) = 0 by decide, mul_zero]
    have hprod : e w.1 * (e pq.2 - e pq.1) = 0 := by
      rw [← hk, zsmul_eq_mul, mul_comm (k : ZMod 9) 3, ← mul_assoc, mul_comm (e w.1) 3,
        h3w1, zero_mul]
    have h6q : (6 : ZMod 9) * e pq.2 = 0 := by
      have hid : ((2 : ℤ) : ZMod 9) * e pq.1 * e w.1 - ((2 : ℤ) : ZMod 9) * e pq.2 * e w.2 =
          -(2 * (e w.1 * (e pq.2 - e pq.1))) - 6 * e pq.2 := by
        rw [hwq]; norm_num; ring
      rw [hid, hprod, mul_zero, neg_zero, zero_sub, neg_eq_zero] at hbin
      exact hbin
    have hq3 : (3 : ZMod 9) * e pq.2 = 0 := by
      have h : (3 : ZMod 9) * e pq.2 = -((6 : ZMod 9) * e pq.2) := by
        rw [show (3 : ZMod 9) = -(6 : ZMod 9) by decide]; ring
      rw [h, h6q, neg_zero]
    exact ⟨by linear_combination hq3 - hdiff3, hq3⟩
  · right; right
    refine hsub_eq _ (by rw [card_orbifoldSubgroup nd, FiniteQuadraticModule.natCard_oddCyclic])
      fun pq hpq ↦ ?_
    rw [(b9_orbifoldSubgroup_mem pq).2.2]
    obtain ⟨w, hw, hwd⟩ := (htop ▸ trivial : (1 : ZMod 9) ∈ L.1.map diff)
    change e w.2 - e w.1 = 1 at hwd
    have hwq : e w.2 = e w.1 + 1 := by linear_combination hwd
    have hwsq := hIsoQ w hw; rw [hwq] at hwsq
    have hw1 : e w.1 = 4 := by
      have hfin : ∀ x : ZMod 9, x ^ 2 = (x + 1) ^ 2 → x = 4 := fun x hx ↦ by
        fin_cases x <;> first | rfl | exact absurd hx (by decide)
      exact hfin (e w.1) hwsq
    have hw2 : e w.2 = 5 := by rw [hwq, hw1]; decide
    have hb := ((foldedBulk A).toFiniteBilinearModule.isIsotropic_def).mp
      L.2.isIsotropic.toFiniteBilinearModule pq hpq w hw
    rw [foldedBulk_pairing, oddCyclic_pairing_apply, oddCyclic_pairing_apply, sub_eq_zero] at hb
    have hbin := ZMod.toRatAddCircle_injective 9 hb
    rw [hw1, hw2] at hbin
    have h8 : ((2 : ℤ) : ZMod 9) * 4 = -1 := by decide
    have h10 : ((2 : ℤ) : ZMod 9) * 5 = 1 := by decide
    linear_combination e pq.1 * h8 - e pq.2 * h10 - hbin

/-- Orbifold graph structure for $B_9$: a 3-vertex path $\mathcal{T} - \mathcal{T}/\mathbb{Z}_3
- \mathcal{T}/\mathbb{Z}_9$ with $\mathbb{Z}_3$ edge labels. -/
theorem b9_orbifoldGraph_path :
    let e := oddCyclicEquivZMod 9 (by decide) 2
    let A := FiniteQuadraticModule.oddCyclic 9 (by decide) 2
    let nd : A.IsNondegenerate :=
      (FiniteQuadraticModule.isNondegenerate_oddCyclic_iff 9 (by decide) 2).mpr (by decide)
    let L₀ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} :=
      ⟨orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊥), isLagrangian_orbifoldSubgroup nd _⟩
    let L₁ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} :=
      ⟨orbifoldSubgroup (bOddGauging (by decide : Odd 9) (AddSubgroup.zmultiples (e.symm 3))),
        isLagrangian_orbifoldSubgroup nd _⟩
    let L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} :=
      ⟨orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊤), isLagrangian_orbifoldSubgroup nd _⟩
    (orbifoldGraph A).Adj L₀ L₁ ∧
    (orbifoldGraph A).Adj L₁ L₂ ∧
    ¬ (orbifoldGraph A).Adj L₀ L₂ ∧
    orbifoldEdgeLabel L₀ L₁ = AddSubgroup.zmultiples (e.symm 3, e.symm 3) ∧
    orbifoldEdgeLabel L₁ L₂ = AddSubgroup.zmultiples (e.symm 3, e.symm 6) := by
  intro e A nd L₀ L₁ L₂
  have hmul3 : ∀ x : ZMod 9, (3 : ZMod 9) * x = 0 → ∃ k : ℤ, k • (3 : ZMod 9) = x :=
    fun x hx ↦ by
      have hcases : ∀ y : ZMod 9, (3 : ZMod 9) * y = 0 → y = 0 ∨ y = 3 ∨ y = 6 := by decide
      rcases hcases x hx with rfl | rfl | rfl
      · exact ⟨0, by rw [zero_zsmul]⟩
      · exact ⟨1, by rw [one_zsmul]⟩
      · exact ⟨2, by rw [zsmul_eq_mul]; exact (by decide : ((2 : ℤ) : ZMod 9) * 3 = 6)⟩
  have h01 : orbifoldEdgeLabel L₀ L₁ = AddSubgroup.zmultiples (e.symm 3, e.symm 3) := by
    ext ⟨p, q⟩
    rw [orbifoldEdgeLabel_apply, AddSubgroup.mem_inf, (b9_orbifoldSubgroup_mem _).1,
      (b9_orbifoldSubgroup_mem _).2.1, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨hpq, h3, _⟩
      obtain ⟨k, hk⟩ := hmul3 (e p) h3
      refine ⟨k, Prod.ext (e.injective ?_) (e.injective ?_)⟩
      · change e (k • e.symm 3) = e p
        rw [map_zsmul, e.apply_symm_apply]; exact hk
      · change e (k • e.symm 3) = e q
        rw [map_zsmul, e.apply_symm_apply]; exact hk.trans hpq
    · rintro ⟨k, hk⟩
      have h1 : k • (3 : ZMod 9) = e p := by
        simpa [map_zsmul, e.apply_symm_apply] using congrArg (fun z : A × A ↦ e z.1) hk
      have h2 : k • (3 : ZMod 9) = e q := by
        simpa [map_zsmul, e.apply_symm_apply] using congrArg (fun z : A × A ↦ e z.2) hk
      have hpq : e p = e q := h1.symm.trans h2
      refine ⟨hpq, ?_, ?_⟩ <;> [rw [← h1]; rw [← h2]] <;>
        exact (by rw [zsmul_eq_mul, show (3 : ZMod 9) * ((k : ZMod 9) * 3) = k * (3 * 3) by ring,
          show (3 * 3 : ZMod 9) = 0 by decide, mul_zero])
  have h12 : orbifoldEdgeLabel L₁ L₂ = AddSubgroup.zmultiples (e.symm 3, e.symm 6) := by
    ext ⟨p, q⟩
    rw [orbifoldEdgeLabel_apply, AddSubgroup.mem_inf, (b9_orbifoldSubgroup_mem _).2.1,
      (b9_orbifoldSubgroup_mem _).2.2, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨h3, _⟩, hneg⟩
      obtain ⟨k, hk⟩ := hmul3 (e p) h3
      refine ⟨k, Prod.ext (e.injective ?_) (e.injective ?_)⟩
      · change e (k • e.symm 3) = e p
        rw [map_zsmul, e.apply_symm_apply]; exact hk
      · change e (k • e.symm 6) = e q
        rw [map_zsmul, e.apply_symm_apply]
        calc k • (6 : ZMod 9) = -(k • (3 : ZMod 9)) := by
              rw [zsmul_eq_mul, zsmul_eq_mul, show (6 : ZMod 9) = -3 by decide]; ring
          _ = -e p := by rw [hk]
          _ = e q := hneg.symm
    · rintro ⟨k, hk⟩
      have h1 : k • (3 : ZMod 9) = e p := by
        simpa [map_zsmul, e.apply_symm_apply] using congrArg (fun z : A × A ↦ e z.1) hk
      have h2 : k • (6 : ZMod 9) = e q := by
        simpa [map_zsmul, e.apply_symm_apply] using congrArg (fun z : A × A ↦ e z.2) hk
      have hneg : e q = -e p := by
        rw [← h1, ← h2, zsmul_eq_mul, zsmul_eq_mul, show (6 : ZMod 9) = -3 by decide]; ring
      have h3p : (3 : ZMod 9) * e p = 0 := by
        rw [← h1, zsmul_eq_mul, show (3 : ZMod 9) * ((k : ZMod 9) * 3) = k * (3 * 3) by ring,
          show (3 * 3 : ZMod 9) = 0 by decide, mul_zero]
      exact ⟨⟨h3p, by rw [hneg, mul_neg, h3p, neg_zero]⟩, hneg⟩
  have h02 : L₀.1 ⊓ L₂.1 = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨p, q⟩ hpq
    rw [AddSubgroup.mem_inf] at hpq
    rcases hpq with ⟨h0, h2⟩
    dsimp only [L₀] at h0; dsimp only [L₂] at h2
    rw [(b9_orbifoldSubgroup_mem _).1] at h0
    rw [(b9_orbifoldSubgroup_mem _).2.2] at h2
    have h2p : (2 : ZMod 9) * e p = 0 := by
      have hpq : e p = -e p := h0.trans h2
      linear_combination hpq
    have hp0 : e p = 0 := by
      have hfin : ∀ x : ZMod 9, (2 : ZMod 9) * x = 0 → x = 0 := fun x hx ↦ by
        fin_cases x <;> first | rfl | exact absurd hx (by decide)
      exact hfin (e p) h2p
    exact Prod.ext (e.injective (hp0.trans (map_zero e).symm))
      (e.injective ((h0.symm.trans hp0).trans (map_zero e).symm))
  have hne01 : L₀ ≠ L₁ := fun heq ↦ by
    have hmem : (e.symm 1, e.symm 1) ∈ L₁.1 :=
      heq ▸ ((b9_orbifoldSubgroup_mem (e.symm 1, e.symm 1)).1.mpr rfl)
    have h3 := ((b9_orbifoldSubgroup_mem (e.symm 1, e.symm 1)).2.1.mp hmem).1
    rw [e.apply_symm_apply] at h3; revert h3; decide
  have hne12 : L₁ ≠ L₂ := fun heq ↦ by
    have hmem : (e.symm 1, e.symm 8) ∈ L₁.1 :=
      heq.symm ▸ ((b9_orbifoldSubgroup_mem (e.symm 1, e.symm 8)).2.2.mpr (by
        rw [e.apply_symm_apply, e.apply_symm_apply]; decide))
    have h3 := ((b9_orbifoldSubgroup_mem (e.symm 1, e.symm 8)).2.1.mp hmem).1
    rw [e.apply_symm_apply] at h3; revert h3; decide
  have hc01 : 1 < Nat.card ↥(L₀.1 ⊓ L₁.1) := by
    rw [← orbifoldEdgeLabel_apply L₀ L₁, h01]
    exact Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨(e.symm 3, e.symm 3), AddSubgroup.mem_zmultiples _⟩, 0, fun h ↦ by
        have h1 := congrArg (fun z : ↥(AddSubgroup.zmultiples (e.symm 3, e.symm 3)) ↦ e z.1.1) h
        simp only [ZeroMemClass.coe_zero, Prod.fst_zero, map_zero, e.apply_symm_apply] at h1
        revert h1; decide⟩⟩
  have hc12 : 1 < Nat.card ↥(L₁.1 ⊓ L₂.1) := by
    rw [← orbifoldEdgeLabel_apply L₁ L₂, h12]
    exact Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨(e.symm 3, e.symm 6), AddSubgroup.mem_zmultiples _⟩, 0, fun h ↦ by
        have h1 := congrArg (fun z : ↥(AddSubgroup.zmultiples (e.symm 3, e.symm 6)) ↦ e z.1.1) h
        simp only [ZeroMemClass.coe_zero, Prod.fst_zero, map_zero, e.apply_symm_apply] at h1
        revert h1; decide⟩⟩
  exact ⟨(orbifoldGraph_adj_iff A L₀ L₁).mpr ⟨hne01, hc01⟩,
    (orbifoldGraph_adj_iff A L₁ L₂).mpr ⟨hne12, hc12⟩,
    fun h ↦ by rw [orbifoldGraph_adj_iff] at h; have hc := h.2; rw [h02] at hc; simp at hc,
    h01, h12⟩

/-- Explicit Fig. 5 / Eq. 744 embedding mapping $B_9$'s $\mathcal{T}, \mathcal{T}/\mathbb{Z}_3,
\mathcal{T}/\mathbb{Z}_9$ to $\langle X_{(9)} \rangle, \langle X_{(9)}^3, Z_{(9)}^3 \rangle,
\langle Z_{(9)} \rangle$. -/
noncomputable def fig5B9CodeEquiv :
    foldedBulk (FiniteQuadraticModule.oddCyclic 9 (by decide) 2) ≃+
      AbelianPauli (fun _ : Fin 1 ↦ 9) where
  toFun pq :=
    let e := oddCyclicEquivZMod 9 (by decide) 2
    (fun _ ↦ 5 * (e pq.1 + e pq.2), fun _ ↦ 5 * (e pq.1 - e pq.2))
  invFun uv :=
    let e := oddCyclicEquivZMod 9 (by decide) 2
    (e.symm (uv.1 0 + uv.2 0), e.symm (uv.1 0 - uv.2 0))
  left_inv pq := by
    let e := oddCyclicEquivZMod 9 (by decide) 2
    have h10 : (10 : ZMod 9) = 1 := by decide
    refine Prod.ext (e.injective ?_) (e.injective ?_) <;> dsimp <;> rw [e.apply_symm_apply]
    · calc 5 * (e pq.1 + e pq.2) + 5 * (e pq.1 - e pq.2) = 10 * e pq.1 := by ring
        _ = e pq.1 := by rw [h10, one_mul]
    · calc 5 * (e pq.1 + e pq.2) - 5 * (e pq.1 - e pq.2) = 10 * e pq.2 := by ring
        _ = e pq.2 := by rw [h10, one_mul]
  right_inv uv := by
    let e := oddCyclicEquivZMod 9 (by decide) 2
    have h10 : (10 : ZMod 9) = 1 := by decide
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      rw [Fin.eq_zero i] <;> dsimp <;> rw [e.apply_symm_apply, e.apply_symm_apply]
    · calc 5 * ((uv.1 0 + uv.2 0) + (uv.1 0 - uv.2 0)) = 10 * uv.1 0 := by ring
        _ = uv.1 0 := by rw [h10, one_mul]
    · calc 5 * ((uv.1 0 + uv.2 0) - (uv.1 0 - uv.2 0)) = 10 * uv.2 0 := by ring
        _ = uv.2 0 := by rw [h10, one_mul]
  map_add' x y := Prod.ext
    (funext fun _ ↦ by dsimp; simp only [map_add]; ring)
    (funext fun _ ↦ by dsimp; simp only [map_add]; ring)

@[simp] theorem fig5B9CodeEquiv_symm_apply (uv : AbelianPauli (fun _ : Fin 1 ↦ 9)) :
    fig5B9CodeEquiv.symm uv =
      ((oddCyclicEquivZMod 9 (by decide) 2).symm (uv.1 0 + uv.2 0),
       (oddCyclicEquivZMod 9 (by decide) 2).symm (uv.1 0 - uv.2 0)) := by rfl

theorem fig5B9_images :
    let e := oddCyclicEquivZMod 9 (by decide) 2
    (orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊥)).map fig5B9CodeEquiv.toAddMonoidHom =
      AddSubgroup.zmultiples (fun _ ↦ 1, 0) ∧
    (orbifoldSubgroup (bOddGauging (by decide : Odd 9) ⊤)).map fig5B9CodeEquiv.toAddMonoidHom =
      AddSubgroup.zmultiples (0, fun _ ↦ 1) ∧
    (orbifoldSubgroup (bOddGauging (by decide : Odd 9)
      (AddSubgroup.zmultiples (e.symm 3)))).map fig5B9CodeEquiv.toAddMonoidHom =
      AddSubgroup.closure {(fun _ ↦ 3, 0), (0, fun _ ↦ 3)} := by
  intro e
  have hmul2 : ∀ x : ZMod 9, (2 : ZMod 9) * x = 0 → x = 0 := fun x hx ↦ by
    fin_cases x <;> first | rfl | exact absurd hx (by decide)
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨α, β⟩
    rw [AddSubgroup.mem_map_equiv, fig5B9CodeEquiv_symm_apply, (b9_orbifoldSubgroup_mem _).1,
      AddSubgroup.mem_zmultiples_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    constructor
    · intro heq
      have hβ : β 0 = 0 := hmul2 (β 0) (by linear_combination sub_eq_zero.mpr heq)
      refine ⟨((α 0).val : ℤ), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rw [Fin.eq_zero i]; change ((α 0).val : ℤ) • (1 : ZMod 9) = α 0; simp
      · rw [Fin.eq_zero i]; change ((α 0).val : ℤ) • (0 : ZMod 9) = β 0; simp [hβ]
    · rintro ⟨k, hk⟩
      have hβ := congrFun (congrArg Prod.snd hk) 0
      change k • (0 : ZMod 9) = β 0 at hβ; simp only [smul_zero] at hβ
      dsimp only; rw [← hβ, add_zero, sub_zero]
  · ext ⟨α, β⟩
    rw [AddSubgroup.mem_map_equiv, fig5B9CodeEquiv_symm_apply, (b9_orbifoldSubgroup_mem _).2.2,
      AddSubgroup.mem_zmultiples_iff, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    constructor
    · intro heq
      have hα : α 0 = 0 := hmul2 (α 0) (by linear_combination heq)
      refine ⟨((β 0).val : ℤ), Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
      · rw [Fin.eq_zero i]; change ((β 0).val : ℤ) • (0 : ZMod 9) = α 0; simp [hα]
      · rw [Fin.eq_zero i]; change ((β 0).val : ℤ) • (1 : ZMod 9) = β 0; simp
    · rintro ⟨k, hk⟩
      have hα := congrFun (congrArg Prod.fst hk) 0
      change k • (0 : ZMod 9) = α 0 at hα; simp only [smul_zero] at hα
      dsimp only; rw [← hα, zero_add, zero_sub]
  · ext ⟨α, β⟩
    rw [AddSubgroup.mem_map_equiv, fig5B9CodeEquiv_symm_apply, (b9_orbifoldSubgroup_mem _).2.1,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have hα3 : (3 : ZMod 9) * α 0 = 0 := by
        have h : 3 * (α 0 + β 0) + 3 * (α 0 - β 0) = 6 * α 0 := by ring
        have h6 : (6 : ZMod 9) * α 0 = 0 := by rw [← h, h1, h2, add_zero]
        have h3 : (3 : ZMod 9) * α 0 = -((6 : ZMod 9) * α 0) := by
          rw [show (3 : ZMod 9) = -(6 : ZMod 9) by decide]; ring
        rw [h3, h6, neg_zero]
      have hβ3 : (3 : ZMod 9) * β 0 = 0 := by linear_combination h1 - hα3
      have hk : ∀ x : ZMod 9, (3 : ZMod 9) * x = 0 →
          ∃ k : ℕ, k • (3 : ZMod 9) = x := fun x hx ↦ by
        have hcases : ∀ y : ZMod 9, (3 : ZMod 9) * y = 0 → y = 0 ∨ y = 3 ∨ y = 6 := by decide
        rcases hcases x hx with rfl | rfl | rfl
        · exact ⟨0, by rw [zero_nsmul]⟩
        · exact ⟨1, by rw [one_nsmul]⟩
        · exact ⟨2, by rw [nsmul_eq_mul]; exact (by decide : ((2 : ℕ) : ZMod 9) * 3 = 6)⟩
      obtain ⟨k₁, hk₁⟩ := hk (α 0) hα3
      obtain ⟨k₂, hk₂⟩ := hk (β 0) hβ3
      have heq : (α, β) = k₁ • (fun _ : Fin 1 ↦ (3 : ZMod 9), 0) +
          k₂ • (0, fun _ : Fin 1 ↦ (3 : ZMod 9)) :=
        Prod.ext
          (funext fun i ↦ by
            rw [Fin.eq_zero i]
            change α 0 = k₁ • (3 : ZMod 9) + k₂ • (0 : ZMod 9)
            rw [hk₁, smul_zero, add_zero])
          (funext fun i ↦ by
            rw [Fin.eq_zero i]
            change β 0 = k₁ • (0 : ZMod 9) + k₂ • (3 : ZMod 9)
            rw [hk₂, smul_zero, zero_add])
      rw [heq]
      refine AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure ?_) _)
        (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure ?_) _) <;> simp
    · intro hmem
      have hall : ∀ ab ∈ AddSubgroup.closure
            ({(fun _ : Fin 1 ↦ (3 : ZMod 9), 0), (0, fun _ : Fin 1 ↦ (3 : ZMod 9))} :
              Set (AbelianPauli (fun _ : Fin 1 ↦ 9))),
          (3 : ZMod 9) * (ab.1 0 + ab.2 0) = 0 ∧ (3 : ZMod 9) * (ab.1 0 - ab.2 0) = 0 := by
        intro ab hab
        induction hab using AddSubgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl <;> exact ⟨by decide, by decide⟩
        | zero => simp
        | add u v _ _ ihu ihv =>
          refine ⟨?_, ?_⟩
          · calc (3 : ZMod 9) * ((u.1 0 + v.1 0) + (u.2 0 + v.2 0)) =
                3 * (u.1 0 + u.2 0) + 3 * (v.1 0 + v.2 0) := by ring
              _ = 0 := by rw [ihu.1, ihv.1, add_zero]
          · calc (3 : ZMod 9) * ((u.1 0 + v.1 0) - (u.2 0 + v.2 0)) =
                3 * (u.1 0 - u.2 0) + 3 * (v.1 0 - v.2 0) := by ring
              _ = 0 := by rw [ihu.2, ihv.2, add_zero]
        | neg u _ ih =>
          refine ⟨?_, ?_⟩
          · calc (3 : ZMod 9) * (-u.1 0 + -u.2 0) = -(3 * (u.1 0 + u.2 0)) := by ring
              _ = 0 := by rw [ih.1, neg_zero]
          · calc (3 : ZMod 9) * (-u.1 0 - -u.2 0) = -(3 * (u.1 0 - u.2 0)) := by ring
              _ = 0 := by rw [ih.2, neg_zero]
      exact hall (α, β) hmem

end Papers.arxiv_2311_13680
