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

public import Papers.arxiv_2311_13680.HigherGauging
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Graph
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

/-!
# Folded Bulk Gapped Boundaries, Surface Fusion, and the Orbifold Graph

Formalization of orbifold sectors $B_g$, the folded bulk Chern-Simons theory $\mathcal{I} \times
\overline{\mathcal{I}}$, the bijection between `HigherGauging` and Lagrangian subgroups,
dual/self-dual/invertible surface operators, relational surface fusion, the orbifold graph
$\Gamma_{\mathbb{V}}$, and the 1+1d slab TQFT anomaly-connectivity characterization from
Sections 2.2.1, 3.3, 5.1, 5.2, and 5.3 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 490–573,
896–1005, 1153–1228, 1708–1765) of `arXiv:2311.13680v1`, proved from standard Lean axioms.

## Main declarations

- `orbifoldSector`, `ncard_orbifoldSector`: orbifold sectors $B_g$ and their cardinality.
- `foldedBulk`, `orbifoldSubgroup`, `higherGaugingEquivLagrangian`: bijection between
  `HigherGauging A` and Lagrangian subgroups of $A \times \overline{A}$.
- `dualSubgroup`, `dualGauging`, `IsSelfDualSurface`, `isSelfDualSurface_iff_xi_symm`:
  orientation reversal and symmetry of $\xi$.
- `IsInvertibleSurface`, `isInvertibleSurface_iff`, `fuseSurface`: invertible surfaces as
  auto-isometry graphs and relational surface fusion.
- `orbifoldGraph`, `orbifoldEdgeLabel`, `slabLocalOps`, `slabTwistedOps`, `HasBoundaryAnomaly`,
  `hasBoundaryAnomaly_iff_forall_adj_orbifoldGraph`: orbifold graph and boundary anomaly
  equivalence.
-/

public section

open TauCeti

universe u

namespace Papers.arxiv_2311_13680

section

variable {A : FiniteQuadraticModule.{u}}

private theorem characterModule_add_apply {M : Type*} [AddCommGroup M]
    (c₁ c₂ : CharacterModule M) (x : M) : (c₁ + c₂) x = c₁ x + c₂ x := rfl

/-! ### 1. Orbifold Sectors, Folded Bulk, and the Gapped Boundary Bijection -/

/-- Orbifold sector $B_g = \{p \in A \mid \forall h \in Q,\, S_{h, p} \Xi(h, g) = 1\}$. -/
def orbifoldSector (D : HigherGauging A) (g : D.Q) : Set A :=
  {p : A | ∀ h : D.Q, sMatrix A h.1 p * D.xiComplex h g = 1}

theorem orbifoldSector_def (D : HigherGauging A) (g : D.Q) :
    orbifoldSector D g = {p : A | ∀ h : D.Q, sMatrix A h.1 p * D.xiComplex h g = 1} := by rfl

@[simp]
theorem mem_orbifoldSector_iff (D : HigherGauging A) (g : D.Q) (p : A) :
    p ∈ orbifoldSector D g ↔ ∀ h : D.Q, sMatrix A h.1 p * D.xiComplex h g = 1 := by rfl

theorem mem_orbifoldSector_iff_pairing (D : HigherGauging A) (g : D.Q) (p : A) :
    p ∈ orbifoldSector D g ↔ ∀ h : D.Q, A.toFiniteBilinearModule.pairing h.1 p + D.ξ h g = 0 := by
  simp_rw [mem_orbifoldSector_iff, sMatrix_apply, HigherGauging.xiComplex_apply,
    ← AddChar.map_add_eq_mul, expCircle_eq_one_iff]

theorem orbifoldSector_nonempty (hA : A.IsNondegenerate) (D : HigherGauging A) (g : D.Q) :
    (orbifoldSector D g).Nonempty := by
  let χ : CharacterModule D.Q := AddMonoidHom.mk' (fun h ↦ -D.ξ h g) fun h₁ h₂ ↦ by
    rw [map_add, characterModule_add_apply, neg_add]
  obtain ⟨p, hp⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
    A.toFiniteBilinearModule hA D.Q χ
  refine ⟨p, (mem_orbifoldSector_iff_pairing D g p).mpr fun h ↦ ?_⟩
  have hph : A.pairing p h.1 = -D.ξ h g := by
    rw [← A.toFiniteBilinearModule.pairingRestrict_apply D.Q p h, hp]; rfl
  rw [A.pairing_comm, hph, neg_add_cancel]

private noncomputable def orbifoldSectorEquivOrthogonal (hA : A.IsNondegenerate)
    (D : HigherGauging A) (g : D.Q) :
    A.toFiniteBilinearModule.orthogonalComplement D.Q ≃ orbifoldSector D g :=
  let p₀ := Classical.choose (orbifoldSector_nonempty hA D g)
  have hp₀ := (mem_orbifoldSector_iff_pairing D g p₀).mp
    (Classical.choose_spec (orbifoldSector_nonempty hA D g))
  { toFun := fun z ↦ ⟨p₀ + z.1, (mem_orbifoldSector_iff_pairing D g _).mpr fun h ↦ by
      have hz := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff D.Q z.1).mp z.2 h.1 h.2
      rw [map_add, A.pairing_comm h.1 z.1, hz, add_zero, hp₀ h]⟩
    invFun := fun y ↦ ⟨y.1 - p₀,
      (A.toFiniteBilinearModule.mem_orthogonalComplement_iff D.Q _).mpr fun k hk ↦ by
        have hy := (mem_orbifoldSector_iff_pairing D g y.1).mp y.2 ⟨k, hk⟩
        have h0 := hp₀ ⟨k, hk⟩; rw [A.pairing_comm, sub_eq_add_neg, map_add, map_neg]
        exact eq_of_sub_eq_zero ((by abel : A.pairing k y.1 + -A.pairing k p₀ - 0 =
          (A.pairing k y.1 + D.ξ ⟨k, hk⟩ g) - (A.pairing k p₀ + D.ξ ⟨k, hk⟩ g)).trans
          (by rw [hy, h0, sub_self]))⟩
    left_inv := fun _ ↦ Subtype.ext (by dsimp; abel)
    right_inv := fun _ ↦ Subtype.ext (by dsimp; abel) }

theorem ncard_orbifoldSector (hA : A.IsNondegenerate) (D : HigherGauging A) (g : D.Q) :
    (orbifoldSector D g).ncard * Nat.card D.Q = Nat.card A := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (orbifoldSectorEquivOrthogonal hA D g), mul_comm,
    hA.card_mul_card_orthogonalComplement]

/-- Folded bulk Abelian Chern-Simons theory $\mathcal{I} \times \overline{\mathcal{I}}$ modeled by
`A.prod A.neg`, with carrier reducible to `A × A`. -/
abbrev foldedBulk (A : FiniteQuadraticModule.{u}) : FiniteQuadraticModule.{u} where
  toFiniteBilinearModule := A.toFiniteBilinearModule.prod A.toFiniteBilinearModule.neg
  quadratic := A.quadratic.prod (-A.quadratic)
  polar_eq_pairing' := (A.prod A.neg).polar_eq_pairing'

theorem foldedBulk_def (A : FiniteQuadraticModule.{u}) : foldedBulk A = A.prod A.neg := by rfl

theorem foldedBulk_quadratic (A : FiniteQuadraticModule.{u}) (pq : foldedBulk A) :
    (foldedBulk A).quadratic pq = A.quadratic pq.1 - A.quadratic pq.2 :=
  (sub_eq_add_neg (A.quadratic pq.1) (A.quadratic pq.2)).symm

theorem foldedBulk_pairing (A : FiniteQuadraticModule.{u}) (x y : foldedBulk A) :
    (foldedBulk A).toFiniteBilinearModule.pairing x y =
      A.toFiniteBilinearModule.pairing x.1 y.1 - A.toFiniteBilinearModule.pairing x.2 y.2 :=
  (sub_eq_add_neg (A.pairing x.1 y.1) (A.pairing x.2 y.2)).symm

theorem isNondegenerate_foldedBulk (A : FiniteQuadraticModule.{u}) :
    (foldedBulk A).IsNondegenerate ↔ A.IsNondegenerate := by
  rw [foldedBulk_def, FiniteQuadraticModule.isNondegenerate_prod,
    FiniteQuadraticModule.isNondegenerate_neg, and_self]

/-- Subgroup $K_{(Q, [\sigma])} \le A \times \overline{A}$ of primary operators $(p, p + g)$ with
$g \in Q$ and $p \in B_g$ ending on the folded gapped boundary $\mathcal{B}(Q, [\sigma])$. -/
def orbifoldSubgroup (D : HigherGauging A) : AddSubgroup (foldedBulk A) where
  carrier := {pq : A × A | ∃ h : pq.2 - pq.1 ∈ D.Q, pq.1 ∈ orbifoldSector D ⟨pq.2 - pq.1, h⟩}
  zero_mem' := by
    have hz0 : (0 : A × A).2 - (0 : A × A).1 ∈ D.Q := by simp
    refine ⟨hz0, (mem_orbifoldSector_iff_pairing D ⟨_, hz0⟩ 0).mpr fun h ↦ ?_⟩
    rw [(Subtype.ext (sub_self (0 : A)) : (⟨(0 : A × A).2 - (0 : A × A).1, hz0⟩ : D.Q) = 0),
      map_zero, map_zero, add_zero]
  add_mem' := fun {x y} ⟨hxQ, hxp⟩ ⟨hyQ, hyp⟩ ↦ by
    have hxy : (x + y).2 - (x + y).1 = (x.2 - x.1) + (y.2 - y.1) := by
      change (x.2 + y.2) - (x.1 + y.1) = _; abel
    refine ⟨hxy ▸ D.Q.add_mem hxQ hyQ, (mem_orbifoldSector_iff_pairing D _ _).mpr fun h ↦ ?_⟩
    have h1 := (mem_orbifoldSector_iff_pairing D ⟨x.2 - x.1, hxQ⟩ x.1).mp hxp h
    have h2 := (mem_orbifoldSector_iff_pairing D ⟨y.2 - y.1, hyQ⟩ y.1).mp hyp h
    rw [(Subtype.ext hxy : (⟨(x + y).2 - (x + y).1, hxy ▸ D.Q.add_mem hxQ hyQ⟩ : D.Q) =
      ⟨x.2 - x.1, hxQ⟩ + ⟨y.2 - y.1, hyQ⟩), map_add, Prod.fst_add, map_add]
    exact (by abel : _ = (A.pairing h.1 x.1 + D.ξ h ⟨x.2 - x.1, hxQ⟩) +
      (A.pairing h.1 y.1 + D.ξ h ⟨y.2 - y.1, hyQ⟩)).trans (by rw [h1, h2, add_zero])
  neg_mem' := fun {x} ⟨hxQ, hxp⟩ ↦ by
    have hnx : (-x).2 - (-x).1 = -(x.2 - x.1) := by change -x.2 - -x.1 = _; abel
    refine ⟨hnx ▸ D.Q.neg_mem hxQ, (mem_orbifoldSector_iff_pairing D _ _).mpr fun h ↦ ?_⟩
    have h1 := (mem_orbifoldSector_iff_pairing D ⟨x.2 - x.1, hxQ⟩ x.1).mp hxp h
    rw [(Subtype.ext hnx : (⟨(-x).2 - (-x).1, hnx ▸ D.Q.neg_mem hxQ⟩ : D.Q) = -⟨x.2 - x.1, hxQ⟩),
      map_neg, Prod.fst_neg, map_neg, ← neg_add, h1, neg_zero]

@[simp]
theorem mem_orbifoldSubgroup_iff (D : HigherGauging A) (pq : foldedBulk A) :
    pq ∈ orbifoldSubgroup D ↔
      ∃ h : pq.2 - pq.1 ∈ D.Q, pq.1 ∈ orbifoldSector D ⟨pq.2 - pq.1, h⟩ := by rfl

theorem orbifoldSubgroup_quadratic_eq_zero (D : HigherGauging A) {pq : foldedBulk A}
    (hpq : pq ∈ orbifoldSubgroup D) : (foldedBulk A).quadratic pq = 0 := by
  obtain ⟨hg, hp⟩ := hpq; let g : D.Q := ⟨pq.2 - pq.1, hg⟩
  have hsec := (mem_orbifoldSector_iff_pairing D g pq.1).mp hp g; rw [D.diag_eq g] at hsec
  have hpq2 : pq.2 = pq.1 + g.1 := by change pq.2 = pq.1 + (pq.2 - pq.1); abel
  have hpolar := A.polar_eq_pairing pq.1 g.1; simp only [QuadraticMap.polar] at hpolar
  rw [foldedBulk_quadratic, hpq2]
  exact (by rw [A.pairing_comm g.1 pq.1, ← hpolar]; abel :
    A.quadratic pq.1 - A.quadratic (pq.1 + g.1) = -(A.pairing g.1 pq.1 + A.quadratic g.1)).trans
    (by rw [hsec, neg_zero])

theorem topSpin_div_eq_one_of_mem_orbifoldSubgroup (D : HigherGauging A) {pq : foldedBulk A}
    (hpq : pq ∈ orbifoldSubgroup D) : topSpin A pq.1 / topSpin A pq.2 = 1 := by
  have hq := orbifoldSubgroup_quadratic_eq_zero D hpq
  rw [foldedBulk_quadratic, sub_eq_zero] at hq
  rw [div_eq_one_iff_eq (topSpin_ne_zero A pq.2), topSpin_apply, topSpin_apply, hq]

theorem isIsotropic_orbifoldSubgroup (D : HigherGauging A) :
    (foldedBulk A).IsIsotropic (orbifoldSubgroup D) :=
  ((foldedBulk A).isIsotropic_def).mpr fun _ hpq ↦ orbifoldSubgroup_quadratic_eq_zero D hpq

theorem card_orbifoldSubgroup (hA : A.IsNondegenerate) (D : HigherGauging A) :
    Nat.card (orbifoldSubgroup D) = Nat.card A := by
  let e : D.Q × A.toFiniteBilinearModule.orthogonalComplement D.Q ≃ orbifoldSubgroup D :=
    { toFun := fun ⟨g, z⟩ ↦
        let y := orbifoldSectorEquivOrthogonal hA D g z
        have hg1 : y.1 + g.1 - y.1 ∈ D.Q := by rw [add_sub_cancel_left]; exact g.2
        have hg2 : (⟨y.1 + g.1 - y.1, hg1⟩ : D.Q) = g := Subtype.ext (add_sub_cancel_left y.1 g.1)
        ⟨(y.1, y.1 + g.1), ⟨hg1, hg2.symm ▸ y.2⟩⟩
      invFun := fun x ↦
        let g : D.Q := ⟨x.1.2 - x.1.1, x.2.1⟩
        (g, (orbifoldSectorEquivOrthogonal hA D g).symm ⟨x.1.1, x.2.2⟩)
      left_inv := fun ⟨g, z⟩ ↦ by
        let y := orbifoldSectorEquivOrthogonal hA D g z
        have hg1 : y.1 + g.1 - y.1 ∈ D.Q := by rw [add_sub_cancel_left]; exact g.2
        have hg2 : (⟨y.1 + g.1 - y.1, hg1⟩ : D.Q) = g := Subtype.ext (add_sub_cancel_left y.1 g.1)
        refine Prod.ext hg2 (Subtype.ext ?_)
        have hcongr : ∀ (g' : D.Q) (hg' : g' = g),
            ((orbifoldSectorEquivOrthogonal hA D g').symm ⟨y.1, hg'.symm ▸ y.2⟩).1 = z.1 := by
          rintro g' rfl
          exact congrArg Subtype.val ((orbifoldSectorEquivOrthogonal hA D g').symm_apply_apply z)
        exact hcongr _ hg2
      right_inv := fun ⟨⟨p, q⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (by dsimp [orbifoldSectorEquivOrthogonal]; abel)
        (by dsimp [orbifoldSectorEquivOrthogonal]; abel) }
  rw [Nat.card_congr e.symm, Nat.card_prod, hA.card_mul_card_orthogonalComplement]

theorem isLagrangian_orbifoldSubgroup (hA : A.IsNondegenerate) (D : HigherGauging A) :
    (foldedBulk A).IsLagrangian (orbifoldSubgroup D) := by
  refine FiniteQuadraticModule.IsIsotropic.isLagrangian_of_card_sq_eq (foldedBulk A)
    (isIsotropic_orbifoldSubgroup D) ((isNondegenerate_foldedBulk A).mpr hA) ?_
  rw [card_orbifoldSubgroup hA D, sq]; exact (Nat.card_prod A A).symm

private def foldedDiffHom (A : FiniteQuadraticModule.{u}) : foldedBulk A →+ A :=
  AddMonoidHom.mk' (fun pq : A × A ↦ pq.2 - pq.1) fun x y ↦ by
    change (x.2 + y.2) - (x.1 + y.1) = (x.2 - x.1) + (y.2 - y.1); abel

private theorem lagrangianWitness_exists (L : AddSubgroup (foldedBulk A))
    (g : L.map (foldedDiffHom A)) : ∃ p : A, (p, p + g.1) ∈ L := by
  obtain ⟨⟨p, q⟩, hpq, hdiff⟩ := g.2
  have hq : p + g.1 = q := by change q - p = g.1 at hdiff; rw [← hdiff]; abel
  exact ⟨p, (Prod.ext rfl hq : (p, p + g.1) = (p, q)).symm ▸ hpq⟩

private noncomputable def lagrangianWitness (L : AddSubgroup (foldedBulk A))
    (g : L.map (foldedDiffHom A)) : A := Classical.choose (lagrangianWitness_exists L g)

private theorem lagrangianWitness_mem (L : AddSubgroup (foldedBulk A))
    (g : L.map (foldedDiffHom A)) :
    (lagrangianWitness L g, lagrangianWitness L g + g.1) ∈ L :=
  Classical.choose_spec (lagrangianWitness_exists L g)

private theorem pairing_eq_of_mem_lagrangian {L : AddSubgroup (foldedBulk A)}
    (hL : (foldedBulk A).IsLagrangian L) {p p' r g k : A} (hp : (p, p + g) ∈ L)
    (hp' : (p', p' + g) ∈ L) (hr : (r, r + k) ∈ L) : A.pairing k p = A.pairing k p' := by
  have hdiff : (p - p', p - p') ∈ L :=
    (Prod.ext rfl (by abel : p - p' = (p + g) - (p' + g)) :
      ((p - p', p - p') : A × A) = (p, p + g) - (p', p' + g)) ▸ L.sub_mem hp hp'
  have horth := ((foldedBulk A).toFiniteBilinearModule.isIsotropic_def).mp
    hL.isIsotropic.toFiniteBilinearModule (p - p', p - p') hdiff (r, r + k) hr
  rw [foldedBulk_pairing, map_add, show A.pairing (p - p') r -
      (A.pairing (p - p') r + A.pairing (p - p') k) = -A.pairing (p - p') k by abel,
    neg_eq_zero, A.pairing_comm, map_sub] at horth
  exact sub_eq_zero.mp horth

/-- Inverse construction extracting `HigherGauging A` from a Lagrangian subgroup of the folded
bulk `foldedBulk A`. -/
noncomputable def higherGaugingOfLagrangian (L : AddSubgroup (foldedBulk A))
    (hL : (foldedBulk A).IsLagrangian L) : HigherGauging A where
  Q := L.map (foldedDiffHom A)
  ξ := AddMonoidHom.mk' (fun h ↦ AddMonoidHom.mk'
    (fun g ↦ -A.pairing h.1 (lagrangianWitness L g)) fun g₁ g₂ ↦ by
      have heq : ((lagrangianWitness L g₁ + lagrangianWitness L g₂,
          (lagrangianWitness L g₁ + lagrangianWitness L g₂) + (g₁ + g₂).1) : A × A) =
          (lagrangianWitness L g₁, lagrangianWitness L g₁ + g₁.1) +
            (lagrangianWitness L g₂, lagrangianWitness L g₂ + g₂.1) :=
        Prod.ext rfl (show lagrangianWitness L g₁ + lagrangianWitness L g₂ + (g₁ + g₂).1 =
          (lagrangianWitness L g₁ + g₁.1) + (lagrangianWitness L g₂ + g₂.1) by
          rw [AddSubgroup.coe_add]; abel)
      rw [pairing_eq_of_mem_lagrangian hL (lagrangianWitness_mem L (g₁ + g₂))
        (heq.symm ▸ L.add_mem (lagrangianWitness_mem L g₁) (lagrangianWitness_mem L g₂))
        (lagrangianWitness_mem L h), map_add, neg_add])
    (fun h₁ h₂ ↦ CharacterModule.ext _ fun g ↦ by
      change -A.pairing (h₁ + h₂).1 (lagrangianWitness L g) =
        -A.pairing h₁.1 (lagrangianWitness L g) + -A.pairing h₂.1 (lagrangianWitness L g)
      rw [AddSubgroup.coe_add, A.pairing_add_left, neg_add])
  diag_eq g := by
    have hq := ((foldedBulk A).isIsotropic_def).mp hL.isIsotropic _ (lagrangianWitness_mem L g)
    have hpolar := A.polar_eq_pairing (lagrangianWitness L g) g.1
    simp only [QuadraticMap.polar] at hpolar
    rw [foldedBulk_quadratic, sub_eq_zero] at hq; rw [← hq, sub_self, zero_sub] at hpolar
    change -A.pairing g.1 (lagrangianWitness L g) = A.quadratic g.1
    rw [A.pairing_comm, ← hpolar, neg_neg]

/-- **Gapped Boundary Bijection Theorem**: `HigherGauging A` is in canonical bijection with
Lagrangian subgroups of the folded bulk $\mathcal{I} \times \overline{\mathcal{I}}$. -/
noncomputable def higherGaugingEquivLagrangian (hA : A.IsNondegenerate) :
    HigherGauging A ≃ {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} where
  toFun D := ⟨orbifoldSubgroup D, isLagrangian_orbifoldSubgroup hA D⟩
  invFun L := higherGaugingOfLagrangian L.1 L.2
  left_inv D := by
    have hQ : (higherGaugingOfLagrangian (orbifoldSubgroup D)
        (isLagrangian_orbifoldSubgroup hA D)).Q = D.Q := by
      ext g; refine ⟨fun ⟨pq, ⟨hg, _⟩, h⟩ ↦ h ▸ hg, fun hg ↦ ?_⟩
      obtain ⟨p, hp⟩ := orbifoldSector_nonempty hA D ⟨g, hg⟩
      have hg1 : p + g - p ∈ D.Q := by rw [add_sub_cancel_left]; exact hg
      have hg2 : (⟨p + g - p, hg1⟩ : D.Q) = ⟨g, hg⟩ := Subtype.ext (add_sub_cancel_left p g)
      exact ⟨(p, p + g), ⟨hg1, hg2.symm ▸ hp⟩, add_sub_cancel_left p g⟩
    refine HigherGauging.ext hQ fun k g hk hg ↦ ?_
    let gL : (orbifoldSubgroup D).map (foldedDiffHom A) := ⟨g, hg⟩
    change -A.pairing k (lagrangianWitness (orbifoldSubgroup D) gL) =
      D.ξ ⟨k, hQ ▸ hk⟩ ⟨g, hQ ▸ hg⟩
    obtain ⟨hgw, hsec⟩ := lagrangianWitness_mem (orbifoldSubgroup D) gL
    rw [(Subtype.ext (add_sub_cancel_left _ g) : (⟨lagrangianWitness (orbifoldSubgroup D) gL + g -
      lagrangianWitness (orbifoldSubgroup D) gL, hgw⟩ : D.Q) = ⟨g, hQ ▸ hg⟩)] at hsec
    have h0 := (mem_orbifoldSector_iff_pairing D ⟨g, hQ ▸ hg⟩
      (lagrangianWitness (orbifoldSubgroup D) gL)).mp hsec ⟨k, hQ ▸ hk⟩
    exact eq_of_sub_eq_zero ((by abel :
      -A.pairing k (lagrangianWitness (orbifoldSubgroup D) gL) - D.ξ ⟨k, hQ ▸ hk⟩ ⟨g, hQ ▸ hg⟩ =
      -(A.pairing k (lagrangianWitness (orbifoldSubgroup D) gL) +
        D.ξ ⟨k, hQ ▸ hk⟩ ⟨g, hQ ▸ hg⟩)).trans (by rw [h0, neg_zero]))
  right_inv L := by
    apply Subtype.ext; let D := higherGaugingOfLagrangian L.1 L.2
    have hle : L.1 ≤ orbifoldSubgroup D := fun ⟨p, q⟩ hpq ↦ by
      have hg : q - p ∈ D.Q := ⟨(p, q), hpq, rfl⟩
      refine ⟨hg, (mem_orbifoldSector_iff_pairing D ⟨q - p, hg⟩ p).mpr fun h ↦ ?_⟩
      obtain ⟨⟨r, s⟩, hrs, hdiff⟩ := h.2
      have hs : r + h.1 = s := by change s - r = h.1 at hdiff; rw [← hdiff]; abel
      have hr' : (r, r + h.1) ∈ L.1 := (Prod.ext rfl hs : (r, r + h.1) = (r, s)).symm ▸ hrs
      have hp' : (p, p + (q - p)) ∈ L.1 :=
        (Prod.ext rfl (by abel : p + (q - p) = q) : (p, p + (q - p)) = (p, q)).symm ▸ hpq
      change A.pairing h.1 p + -A.pairing h.1 (lagrangianWitness L.1 ⟨q - p, hg⟩) = 0
      rw [← pairing_eq_of_mem_lagrangian L.2 (lagrangianWitness_mem L.1 ⟨q - p, hg⟩) hp' hr',
        add_neg_cancel]
    have hge : orbifoldSubgroup D ≤ L.1 := by
      rw [L.2.eq_orthogonalComplement,
        (isLagrangian_orbifoldSubgroup hA D).eq_orthogonalComplement]
      exact (foldedBulk A).toFiniteBilinearModule.orthogonalComplement_anti hle
    exact le_antisymm hge hle

/-- Trivial higher-gauging data $(Q = 0, \xi = 0)$ corresponding to the Cardy / charge-conjugation
RCFT $\mathcal{T}$. -/
def cardyGauging (A : FiniteQuadraticModule.{u}) : HigherGauging A where
  Q := ⊥; ξ := 0
  diag_eq g := by
    change (0 : AddCircle (1 : ℚ)) = A.quadratic g.1; rw [(g.2 : g.1 = 0), A.quadratic.map_zero]

@[simp]
theorem cardyGauging_Q (A : FiniteQuadraticModule.{u}) :
    (cardyGauging A).Q = ⊥ := by rfl

@[simp]
theorem mem_orbifoldSubgroup_cardyGauging_iff (A : FiniteQuadraticModule.{u})
    (pq : foldedBulk A) : pq ∈ orbifoldSubgroup (cardyGauging A) ↔ pq.1 = pq.2 := by
  rw [mem_orbifoldSubgroup_iff]; constructor
  · rintro ⟨hg, _⟩; exact (sub_eq_zero.mp (hg : pq.2 - pq.1 = 0)).symm
  · intro heq
    have hmem : pq.2 - pq.1 ∈ (cardyGauging A).Q := by
      rw [← heq, sub_self]; exact AddSubgroup.zero_mem _
    refine ⟨hmem, (mem_orbifoldSector_iff_pairing _ _ _).mpr fun h ↦ ?_⟩
    change A.pairing h.1 pq.1 + 0 = 0; rw [(h.2 : h.1 = 0), A.pairing_zero_left, add_zero]

/-- For the Cardy RCFT $(Q = 0)$, the primary fusion group $K_{(0, [1])}$ is isomorphic to $A$. -/
def cardyOrbifoldAddEquiv (A : FiniteQuadraticModule.{u}) :
    orbifoldSubgroup (cardyGauging A) ≃+ A where
  toFun x := x.1.1
  invFun p := ⟨(p, p), (mem_orbifoldSubgroup_cardyGauging_iff A (p, p)).mpr rfl⟩
  left_inv x := Subtype.ext <| Prod.ext rfl
    ((mem_orbifoldSubgroup_cardyGauging_iff A x.1).mp x.2)
  right_inv _ := rfl; map_add' _ _ := rfl

theorem nonempty_orbifoldSubgroup_cardy_addEquiv (A : FiniteQuadraticModule.{u}) :
    Nonempty (orbifoldSubgroup (cardyGauging A) ≃+ A) := ⟨cardyOrbifoldAddEquiv A⟩

/-! ### 2. Dual, Self-Dual, and Invertible Surfaces, Surface Fusion, and the Orbifold Graph -/

/-- Orientation-reversed folded subgroup via factor swap $(p, q) \mapsto (q, p)$. -/
def dualSubgroup (L : AddSubgroup (foldedBulk A)) : AddSubgroup (foldedBulk A) :=
  L.comap (AddEquiv.prodComm : A × A ≃+ A × A).toAddMonoidHom

theorem dualSubgroup_def (L : AddSubgroup (foldedBulk A)) :
    dualSubgroup L = L.comap (AddEquiv.prodComm : A × A ≃+ A × A).toAddMonoidHom := by rfl

@[simp]
theorem mem_dualSubgroup_iff (L : AddSubgroup (foldedBulk A)) (pq : foldedBulk A) :
    pq ∈ dualSubgroup L ↔ (pq.2, pq.1) ∈ L := by rfl

/-- Orientation-reversed higher-gauging data $(Q, \xi^{\mathrm{op}})$ with
$\xi^{\mathrm{op}}(g, h) = \xi(h, g)$. -/
def dualGauging (D : HigherGauging A) : HigherGauging A where
  Q := D.Q
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk' (fun h ↦ D.ξ h g) fun h₁ h₂ ↦ by
      rw [map_add, characterModule_add_apply])
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ map_add (D.ξ h) g₁ g₂
  diag_eq := D.diag_eq

@[simp]
theorem dualGauging_Q (D : HigherGauging A) :
    (dualGauging D).Q = D.Q := by rfl

@[simp]
theorem dualGauging_xi (D : HigherGauging A) (g h : (dualGauging D).Q) :
    (dualGauging D).ξ g h =
      D.ξ ⟨h.1, (dualGauging_Q D) ▸ h.2⟩ ⟨g.1, (dualGauging_Q D) ▸ g.2⟩ := by rfl

private theorem xi_congr_of_eq {D₁ D₂ : HigherGauging A} (h : D₁ = D₂) (g k : A)
    (hg₁ : g ∈ D₁.Q) (hk₁ : k ∈ D₁.Q) :
    D₁.ξ ⟨g, hg₁⟩ ⟨k, hk₁⟩ = D₂.ξ ⟨g, h ▸ hg₁⟩ ⟨k, h ▸ hk₁⟩ := by subst h; rfl

theorem orbifoldSubgroup_dualGauging (D : HigherGauging A) :
    orbifoldSubgroup (dualGauging D) = dualSubgroup (orbifoldSubgroup D) := by
  ext ⟨p, q⟩; rw [mem_dualSubgroup_iff, ← AddSubgroup.neg_mem_iff (orbifoldSubgroup D)]
  change (p, q) ∈ orbifoldSubgroup (dualGauging D) ↔ (-q, -p) ∈ orbifoldSubgroup D
  rw [mem_orbifoldSubgroup_iff, mem_orbifoldSubgroup_iff]
  have hdiff : (-p) - (-q) = q - p := by abel
  constructor
  · rintro ⟨hg, hp⟩; have hgD : q - p ∈ D.Q := hg
    refine ⟨hdiff.symm ▸ hgD, (mem_orbifoldSector_iff_pairing D _ (-q)).mpr fun h ↦ ?_⟩
    have h1 : A.pairing h.1 p + D.ξ ⟨q - p, hgD⟩ h = 0 :=
      (mem_orbifoldSector_iff_pairing (dualGauging D) ⟨q - p, hg⟩ p).mp hp ⟨h.1, h.2⟩
    have hg_eq : (⟨(-p) - (-q), hdiff.symm ▸ hgD⟩ : D.Q) = ⟨q - p, hgD⟩ := Subtype.ext hdiff
    have hnq : -q = -p - (q - p) := by abel
    rw [hg_eq, hnq, sub_eq_add_neg, map_add, map_neg, map_neg]
    have hswap := D.xi_add_swap h ⟨q - p, hgD⟩
    exact eq_of_sub_eq_zero ((by abel : -A.pairing h.1 p + -A.pairing h.1 (q - p) +
        D.ξ h ⟨q - p, hgD⟩ - 0 = -(A.pairing h.1 p + D.ξ ⟨q - p, hgD⟩ h) -
        (A.pairing h.1 (q - p) - (D.ξ h ⟨q - p, hgD⟩ + D.ξ ⟨q - p, hgD⟩ h))).trans
      (by rw [h1, ← hswap, sub_self, neg_zero, sub_zero]))
  · rintro ⟨hg, hp⟩; have hg' : q - p ∈ D.Q := hdiff ▸ hg
    refine ⟨hg', (mem_orbifoldSector_iff_pairing (dualGauging D) ⟨q - p, hg'⟩ p).mpr
      fun h ↦ ?_⟩
    let hD : D.Q := ⟨h.1, h.2⟩
    have h1 := (mem_orbifoldSector_iff_pairing D ⟨(-p) - (-q), hg⟩ (-q)).mp hp hD
    have hg_eq : (⟨(-p) - (-q), hg⟩ : D.Q) = ⟨q - p, hg'⟩ := Subtype.ext hdiff
    have hnq : -q = -p - (q - p) := by abel
    rw [hg_eq, hnq, sub_eq_add_neg, map_add, map_neg, map_neg] at h1
    have hswap := D.xi_add_swap hD ⟨q - p, hg'⟩
    change A.pairing hD.1 p + D.ξ ⟨q - p, hg'⟩ hD = 0
    exact neg_eq_zero.mp ((by abel : -(A.pairing hD.1 p + D.ξ ⟨q - p, hg'⟩ hD) =
        (-A.pairing hD.1 p + -A.pairing hD.1 (q - p) + D.ξ hD ⟨q - p, hg'⟩) +
        (A.pairing hD.1 (q - p) - (D.ξ hD ⟨q - p, hg'⟩ + D.ξ ⟨q - p, hg'⟩ hD))).trans
      (by rw [h1, ← hswap, sub_self, add_zero]))

/-- A topological surface $S(Q, [\sigma])$ is self-dual when $\overline{S} = S$. -/
def IsSelfDualSurface (D : HigherGauging A) : Prop :=
  orbifoldSubgroup (dualGauging D) = orbifoldSubgroup D

theorem isSelfDualSurface_def (D : HigherGauging A) :
    IsSelfDualSurface D = (orbifoldSubgroup (dualGauging D) = orbifoldSubgroup D) := by rfl

@[simp]
theorem isSelfDualSurface_iff (D : HigherGauging A) :
    IsSelfDualSurface D ↔ orbifoldSubgroup (dualGauging D) = orbifoldSubgroup D := by rfl

theorem isSelfDualSurface_iff_xi_symm (hA : A.IsNondegenerate) (D : HigherGauging A) :
    IsSelfDualSurface D ↔ ∀ g h : D.Q, D.ξ g h = D.ξ h g := by
  rw [isSelfDualSurface_iff]; constructor
  · intro hsub
    have hD := (higherGaugingEquivLagrangian hA).injective (Subtype.ext hsub :
      higherGaugingEquivLagrangian hA (dualGauging D) = higherGaugingEquivLagrangian hA D)
    exact fun g h ↦ (xi_congr_of_eq hD.symm g.1 h.1 g.2 h.2).trans (dualGauging_xi D _ _)
  · intro hsym
    have hD : dualGauging D = D :=
      HigherGauging.ext (dualGauging_Q D) fun g h hg hh ↦
        (dualGauging_xi D _ _).trans (hsym ⟨h, hh⟩ ⟨g, hg⟩)
    rw [hD]

/-- A topological surface $S(Q, [\sigma])$ is invertible when its folded subgroup is the graph
of a quadratic auto-isometry $\varphi : A \simeq_q A$. -/
def IsInvertibleSurface (D : HigherGauging A) : Prop :=
  ∃ φ : FiniteQuadraticModule.Isometry A A, ∀ p q : A, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q

theorem isInvertibleSurface_def (D : HigherGauging A) :
    IsInvertibleSurface D = ∃ φ : FiniteQuadraticModule.Isometry A A,
      ∀ p q : A, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q := by rfl

@[simp]
theorem isInvertibleSurface_iff_exists (D : HigherGauging A) :
    IsInvertibleSurface D ↔ ∃ φ : FiniteQuadraticModule.Isometry A A,
      ∀ p q : A, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q := by rfl

private def negNegIsometry (A : FiniteQuadraticModule.{u}) :
    FiniteQuadraticModule.Isometry A.neg.neg A where
  toLinearEquiv :=
    { toFun := fun x : A.neg.neg ↦ (x : A), invFun := fun x : A ↦ (x : A.neg.neg)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_app' x := (neg_neg (A.quadratic x)).symm

theorem isInvertibleSurface_iff (hA : A.IsNondegenerate) (D : HigherGauging A) :
    IsInvertibleSurface D ↔ ∀ g : D.Q, (∀ h : D.Q, D.ξ h g = 0) → g = 0 := by
  constructor
  · rintro ⟨φ, hφ⟩ g hg
    have hg0 : g.1 - (0 : A) ∈ D.Q := by rw [sub_zero]; exact g.2
    have hmem : ((0 : A), g.1) ∈ orbifoldSubgroup D :=
      ⟨hg0, (mem_orbifoldSector_iff_pairing D _ 0).mpr fun h ↦ by
        have hsub : (⟨g.1 - 0, hg0⟩ : D.Q) = g := Subtype.ext (sub_zero g.1)
        rw [A.pairing_zero_right, zero_add, hsub]; exact hg h⟩
    have h0 : φ 0 = g.1 := (hφ 0 g.1).mp hmem
    rw [map_zero] at h0; exact Subtype.ext h0.symm
  · intro hker
    have hright : ∀ y : A, ((0 : A), y) ∈ orbifoldSubgroup D → y = 0 := fun y ⟨hyQ, hsec⟩ ↦ by
      have hg0 : (⟨y - 0, hyQ⟩ : D.Q) = 0 := hker _ fun h ↦ by
        have h0 := (mem_orbifoldSector_iff_pairing D ⟨y - 0, hyQ⟩ 0).mp hsec h
        rwa [A.pairing_zero_right, zero_add] at h0
      exact sub_zero y ▸ congrArg Subtype.val hg0
    have hleft : ∀ x : A, (x, (0 : A)) ∈ orbifoldSubgroup D → x = 0 := fun x ⟨hxQ, hsec⟩ ↦ by
      let ξFlip : D.Q →+ CharacterModule D.Q :=
        AddMonoidHom.mk' (fun k ↦ AddMonoidHom.mk' (fun h ↦ D.ξ h k) fun h₁ h₂ ↦ by
          rw [map_add, characterModule_add_apply])
          fun k₁ k₂ ↦ CharacterModule.ext _ fun h ↦ map_add (D.ξ h) k₁ k₂
      have hinj : Function.Injective ξFlip :=
        (injective_iff_map_eq_zero ξFlip).mpr fun k hk ↦ hker k fun h ↦ DFunLike.congr_fun hk h
      have hsurj : Function.Surjective ξFlip := ((Nat.bijective_iff_injective_and_card ξFlip).mpr
        ⟨hinj, (TauCeti.natCard_characterModule D.Q).symm⟩).2
      let g : D.Q := ⟨(0 : A) - x, hxQ⟩
      have hgx : x = -g.1 := by change x = -((0 : A) - x); abel
      have hg_kill : ∀ k : D.Q, D.ξ g k = 0 := fun k ↦ by
        have h0 := (mem_orbifoldSector_iff_pairing D g x).mp hsec k
        rw [hgx, map_neg] at h0; exact neg_eq_zero.mp (by rw [← h0, ← D.xi_add_swap k g]; abel)
      have heval : AddMonoidHom.eval g = (0 : CharacterModule (CharacterModule D.Q)) :=
        CharacterModule.ext _ fun χ ↦ by obtain ⟨k, rfl⟩ := hsurj χ; exact hg_kill k
      have hg0 : g = 0 := TauCeti.CharacterModule.eval_injective D.Q
        (heval.trans (map_zero AddMonoidHom.eval).symm)
      rw [hgx, congrArg Subtype.val hg0, AddSubgroup.coe_zero, neg_zero]
    obtain ⟨e, he⟩ := FiniteQuadraticModule.exists_isometry_neg_mem_iff_of_isLagrangian
      A A.neg (isLagrangian_orbifoldSubgroup hA D) hleft hright
    exact ⟨e.trans (negNegIsometry A), he⟩

theorem IsInvertibleSurface.equiv_carrier {D : HigherGauging A} (h : IsInvertibleSurface D) :
    Nonempty (orbifoldSubgroup D ≃+ A) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨{ toFun := fun x ↦ x.1.1, invFun := fun p ↦ ⟨(p, φ p), (hφ p (φ p)).mpr rfl⟩
           left_inv := fun ⟨⟨p, q⟩, hpq⟩ ↦ Subtype.ext <| Prod.ext rfl ((hφ p q).mp hpq)
           right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }⟩

/-- Relational surface fusion $L_1 \circ L_2 = \{(p, r) \mid \exists q,\, (p, q) \in L_1 \wedge
(q, r) \in L_2\}$ of folded subgroups. -/
def fuseSurface (L₁ L₂ : AddSubgroup (foldedBulk A)) : AddSubgroup (foldedBulk A) where
  carrier := {pr : A × A | ∃ q : A, (pr.1, q) ∈ L₁ ∧ (q, pr.2) ∈ L₂}
  zero_mem' := ⟨0, L₁.zero_mem, L₂.zero_mem⟩
  add_mem' := fun ⟨q₁, h₁, k₁⟩ ⟨q₂, h₂, k₂⟩ ↦ ⟨q₁ + q₂, L₁.add_mem h₁ h₂, L₂.add_mem k₁ k₂⟩
  neg_mem' := fun ⟨q, h, k⟩ ↦ ⟨-q, L₁.neg_mem h, L₂.neg_mem k⟩

theorem fuseSurface_def (L₁ L₂ : AddSubgroup (foldedBulk A)) :
    (fuseSurface L₁ L₂ : Set (foldedBulk A)) =
      {pr : A × A | ∃ q : A, (pr.1, q) ∈ L₁ ∧ (q, pr.2) ∈ L₂} := by rfl

@[simp]
theorem mem_fuseSurface_iff (L₁ L₂ : AddSubgroup (foldedBulk A)) (pr : foldedBulk A) :
    pr ∈ fuseSurface L₁ L₂ ↔ ∃ q : A, (pr.1, q) ∈ L₁ ∧ (q, pr.2) ∈ L₂ := by rfl

theorem fuseSurface_assoc (L₁ L₂ L₃ : AddSubgroup (foldedBulk A)) :
    fuseSurface (fuseSurface L₁ L₂) L₃ = fuseSurface L₁ (fuseSurface L₂ L₃) := by
  ext ⟨p, s⟩
  exact ⟨fun ⟨r, ⟨q, h₁, h₂⟩, h₃⟩ ↦ ⟨q, h₁, r, h₂, h₃⟩,
    fun ⟨q, h₁, r, h₂, h₃⟩ ↦ ⟨r, ⟨q, h₁, h₂⟩, h₃⟩⟩

@[simp]
theorem fuseSurface_cardy_left (L : AddSubgroup (foldedBulk A)) :
    fuseSurface (orbifoldSubgroup (cardyGauging A)) L = L := by
  ext ⟨p, r⟩; rw [mem_fuseSurface_iff]; refine ⟨fun ⟨q, hq, hL⟩ ↦ ?_, fun hL ↦
    ⟨p, (mem_orbifoldSubgroup_cardyGauging_iff A (p, p)).mpr rfl, hL⟩⟩
  have hpq : p = q := (mem_orbifoldSubgroup_cardyGauging_iff A (p, q)).mp hq; rwa [hpq]

@[simp]
theorem fuseSurface_cardy_right (L : AddSubgroup (foldedBulk A)) :
    fuseSurface L (orbifoldSubgroup (cardyGauging A)) = L := by
  ext ⟨p, r⟩; rw [mem_fuseSurface_iff]; refine ⟨fun ⟨q, hL, hq⟩ ↦ ?_, fun hL ↦
    ⟨r, hL, (mem_orbifoldSubgroup_cardyGauging_iff A (r, r)).mpr rfl⟩⟩
  have hqr : q = r := (mem_orbifoldSubgroup_cardyGauging_iff A (q, r)).mp hq; rwa [← hqr]

/-- Folded bulk auto-isometry `(p, q) ↦ (p, φ q)` induced by an auto-isometry `φ` of `A`. -/
def foldedRightIsometry (φ : FiniteQuadraticModule.Isometry A A) :
    FiniteQuadraticModule.Isometry (foldedBulk A) (foldedBulk A) where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl ℤ A) φ.toLinearEquiv
  map_app' := fun ⟨p, q⟩ ↦ by
    change A.quadratic p + -A.quadratic (φ q) = A.quadratic p + -A.quadratic q; rw [φ.map_app q]

@[simp]
theorem foldedRightIsometry_apply (φ : FiniteQuadraticModule.Isometry A A)
    (pq : foldedBulk A) : foldedRightIsometry φ pq = (pq.1, φ pq.2) := by rfl

theorem fuseSurface_eq_map_of_graph (L₁ L₂ : AddSubgroup (foldedBulk A))
    (φ : FiniteQuadraticModule.Isometry A A) (hL₂ : ∀ q r : A, (q, r) ∈ L₂ ↔ φ q = r) :
    fuseSurface L₁ L₂ = L₁.map (foldedRightIsometry φ).toAddEquiv.toAddMonoidHom := by
  ext ⟨p, r⟩; rw [mem_fuseSurface_iff, AddSubgroup.mem_map]; constructor
  · rintro ⟨q, h₁, h₂⟩; exact ⟨(p, q), h₁, Prod.ext rfl ((hL₂ q r).mp h₂)⟩
  · rintro ⟨⟨p', q⟩, h₁, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, hr⟩; exact ⟨q, h₁, (hL₂ q r).mpr hr⟩

theorem isLagrangian_fuseSurface_of_graph {L₁ L₂ : AddSubgroup (foldedBulk A)}
    (hL₁ : (foldedBulk A).IsLagrangian L₁) (φ : FiniteQuadraticModule.Isometry A A)
    (hL₂ : ∀ q r : A, (q, r) ∈ L₂ ↔ φ q = r) :
    (foldedBulk A).IsLagrangian (fuseSurface L₁ L₂) := by
  rw [fuseSurface_eq_map_of_graph L₁ L₂ φ hL₂]
  exact (FiniteQuadraticModule.Isometry.isLagrangian_map_iff
    (foldedBulk A) (foldedRightIsometry φ) L₁).mpr hL₁

theorem equiv_fuseSurface_of_graph (L₁ L₂ : AddSubgroup (foldedBulk A))
    (φ : FiniteQuadraticModule.Isometry A A) (hL₂ : ∀ q r : A, (q, r) ∈ L₂ ↔ φ q = r) :
    Nonempty (fuseSurface L₁ L₂ ≃+ L₁) := by
  let e := (foldedRightIsometry φ).toAddEquiv
  have hmap := fuseSurface_eq_map_of_graph L₁ L₂ φ hL₂
  exact ⟨{ toFun := fun y ↦ ⟨e.symm y.1, by
             let yval : foldedBulk A := y.1
             have hy : yval ∈ fuseSurface L₁ L₂ := y.2
             rw [hmap, AddSubgroup.mem_map] at hy; obtain ⟨x, hx, heq⟩ := hy
             change e x = y.1 at heq; rw [← heq, e.symm_apply_apply]; exact hx⟩
           invFun := fun x ↦ ⟨e x.1, by
             rw [hmap]; exact AddSubgroup.mem_map_of_mem e.toAddMonoidHom x.2⟩
           left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
           right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
           map_add' := fun x y ↦ Subtype.ext (map_add e.symm x.1 y.1) }⟩

/-- **Orbifold Graph** $\Gamma_{\mathbb{V}}$ whose vertices are Lagrangian subgroups of the folded
bulk and whose edges connect distinct theories sharing nontrivial common primaries. -/
def orbifoldGraph (A : FiniteQuadraticModule.{u}) :
    SimpleGraph {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L} where
  Adj L₁ L₂ := L₁ ≠ L₂ ∧ 1 < Nat.card ↥(L₁.1 ⊓ L₂.1)
  symm := ⟨fun _ _ ⟨hne, hcard⟩ ↦ ⟨hne.symm, by rwa [inf_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp]
theorem orbifoldGraph_adj_iff (A : FiniteQuadraticModule.{u})
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    (orbifoldGraph A).Adj L₁ L₂ ↔ L₁ ≠ L₂ ∧ 1 < Nat.card ↥(L₁.1 ⊓ L₂.1) := by rfl

/-- Edge label $L_1 \cap L_2$ of an edge in the orbifold graph $\Gamma_{\mathbb{V}}$. -/
def orbifoldEdgeLabel
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    AddSubgroup (foldedBulk A) := L₁.1 ⊓ L₂.1

theorem orbifoldEdgeLabel_def
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    orbifoldEdgeLabel L₁ L₂ = L₁.1 ⊓ L₂.1 := by rfl

@[simp]
theorem orbifoldEdgeLabel_apply
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    orbifoldEdgeLabel L₁ L₂ = L₁.1 ⊓ L₂.1 := by rfl

/-- Genuine local operators $L_1 \cap L_2$ of the 1+1d slab TQFT bounded by $L_1$ and $L_2$. -/
def slabLocalOps (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    AddSubgroup (foldedBulk A) := L₁.1 ⊓ L₂.1

theorem slabLocalOps_def {A : FiniteQuadraticModule.{u}} :
    (slabLocalOps (A := A)) = fun L₁ L₂ ↦ L₁.1 ⊓ L₂.1 := by rfl

@[simp]
theorem slabLocalOps_apply
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    slabLocalOps L₁ L₂ = L₁.1 ⊓ L₂.1 := by rfl

/-- Non-genuine (twisted-sector) operators $L_2 \setminus L_1$ ending on $L_2$ but not $L_1$. -/
def slabTwistedOps (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    Set (foldedBulk A) := (L₂.1 : Set (foldedBulk A)) \ (L₁.1 : Set (foldedBulk A))

theorem slabTwistedOps_def {A : FiniteQuadraticModule.{u}} :
    (slabTwistedOps (A := A)) =
      fun L₁ L₂ ↦ (L₂.1 : Set (foldedBulk A)) \ (L₁.1 : Set (foldedBulk A)) := by rfl

@[simp]
theorem slabTwistedOps_apply
    (L₁ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    slabTwistedOps L₁ L₂ = (L₂.1 : Set (foldedBulk A)) \ (L₁.1 : Set (foldedBulk A)) := by rfl

/-- The symmetry realized on the gapped boundary $L_1$ is anomalous when no gapped boundary $L_2$
produces a trivially gapped 1+1d slab TQFT ($L_1 \cap L_2 = \{0\}$). -/
def HasBoundaryAnomaly (A : FiniteQuadraticModule.{u})
    (L₁ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) : Prop :=
  ¬ ∃ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}, L₁.1 ⊓ L₂.1 = ⊥

theorem hasBoundaryAnomaly_def (A : FiniteQuadraticModule.{u})
    (L₁ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    HasBoundaryAnomaly A L₁ =
      ¬ ∃ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L},
        L₁.1 ⊓ L₂.1 = ⊥ := by rfl

@[simp]
theorem hasBoundaryAnomaly_iff (A : FiniteQuadraticModule.{u})
    (L₁ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    HasBoundaryAnomaly A L₁ ↔
      ¬ ∃ L₂ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L},
        L₁.1 ⊓ L₂.1 = ⊥ := by rfl

private theorem one_lt_card_addSubgroup_iff {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) : 1 < Nat.card ↥H ↔ H ≠ ⊥ := by
  rw [Finite.one_lt_card_iff_nontrivial]; constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩ hbot
    rw [hbot] at hx hy; exact hne (Subtype.ext (hx.trans hy.symm))
  · intro hne
    have ⟨x, hx, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
      by_contra! hall; exact hne ((AddSubgroup.eq_bot_iff_forall H).mpr hall)
    exact ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩

theorem hasBoundaryAnomaly_iff_forall_adj_orbifoldGraph (hcard : 1 < Nat.card A)
    (L₁ : {L : AddSubgroup (foldedBulk A) // (foldedBulk A).IsLagrangian L}) :
    HasBoundaryAnomaly A L₁ ↔ ∀ L₂, L₂ ≠ L₁ → (orbifoldGraph A).Adj L₁ L₂ := by
  have hL₁_ne : L₁.1 ≠ ⊥ := fun hbot ↦ by
    have htop : (⊥ : AddSubgroup (foldedBulk A)) = ⊤ := by
      have heq := L₁.2.eq_orthogonalComplement
      rwa [hbot, (foldedBulk A).toFiniteBilinearModule.orthogonalComplement_bot] at heq
    have _ : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hmem : ((a, (0 : A)) : A × A) ∈ (⊥ : AddSubgroup (foldedBulk A)) := by rw [htop]; trivial
    exact ha (congrArg Prod.fst hmem)
  rw [hasBoundaryAnomaly_iff]; push Not
  exact ⟨fun hall L₂ hne ↦ ⟨hne.symm, (one_lt_card_addSubgroup_iff _).mpr (hall L₂)⟩,
    fun hadj L₂ ↦ by
      by_cases hne : L₂ = L₁
      · subst hne; rwa [inf_idem]
      · exact (one_lt_card_addSubgroup_iff _).mp (hadj L₂ hne).2⟩

end

end Papers.arxiv_2311_13680
