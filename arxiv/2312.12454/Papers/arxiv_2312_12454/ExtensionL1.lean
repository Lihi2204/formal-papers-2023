module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Azouzi, Marwa Masmoudi, "Some
   characterizations of ergodicity in Riesz spaces", arXiv:2312.12454,
   https://arxiv.org/abs/2312.12454. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12454.Preliminaries
public import PaperLib.Probability.Ergodic.Riesz.L1Space
public import PaperLib.Probability.Ergodic.Riesz.TUniversalComplete

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extension of Measure-Preserving Riesz Homomorphisms to $L^1(T)$

This module formalizes Section 4 of Azouzi and Masmoudi (`arXiv:2312.12454`), extending the
measure-preserving Riesz homomorphism `S : E →ₗ[ℝ] E` of a conditional expectation preserving
system `(E, T, S, e)` to the natural domain `L^1(T)` of the extended conditional expectation
`T̂` under standard Lean axioms:

1. **Positive-cone extension (`CondExpPreservingSystem.extL1ConeOp`)**:
   extension of `S` to `L^1(T)_+ = l1Cone` via lower approximation from `E_+`, preserving `l1Cone`
   and intertwining `extCondExpPos` (`extCondExpPos_extL1ConeOp`).
2. **Unique extension to `L^1(T)` (`CondExpPreservingSystem.extL1Op`, Theorem `\label{Ext}`)**:
   linear extension `Ŝ : ↥sys.triple.l1Space →ₗ[ℝ] ↥sys.triple.l1Space`, proved to be an
   order-continuous Riesz homomorphism (`isLatticeHom_extL1Op`, `isOrderContinuous_extL1Op`) that
   extends `S` along `l1Embed` (`extL1Op_l1Embed`), fixes `l1Unit` (`extL1Op_l1Unit`), preserves
   `extCondExp` (`extCondExp_extL1Op`), packages into `CondExpPreservingSystem.extL1System`, and
   is unique among order-continuous Riesz homomorphisms extending `S` (`extL1Op_unique`).
3. **Non-vacuity witnesses (`fin2SwapSystem`)**: instantiation of the `L^1(T)` extension and
   uniqueness theorem on `fin2SwapSystem`.

## Main declarations

* `CondExpPreservingSystem.extL1ConeOp`
* `CondExpPreservingSystem.extL1Op`, `CondExpPreservingSystem.extL1Op_l1Embed`,
  `CondExpPreservingSystem.extL1Op_l1Unit`, `CondExpPreservingSystem.extCondExp_extL1Op`
* `CondExpPreservingSystem.isLatticeHom_extL1Op`,
  `CondExpPreservingSystem.isOrderContinuous_extL1Op`
* `CondExpPreservingSystem.extL1System`, `CondExpPreservingSystem.extL1Op_unique`

## Source correspondence

* `\label{Ext}` (Theorem 9, Section 4 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.extL1Op`, `CondExpPreservingSystem.isLatticeHom_extL1Op`,
  `CondExpPreservingSystem.isOrderContinuous_extL1Op`,
  `CondExpPreservingSystem.extL1Op_l1Embed`, `CondExpPreservingSystem.extCondExp_extL1Op`,
  `CondExpPreservingSystem.extL1System`, `CondExpPreservingSystem.extL1Op_unique`.

## Formalization Notes

None.
-/

public section

namespace VectorLattice.ConditionalRieszTriple
export PaperLib.VectorLattice.ConditionalRieszTriple (isTUniversallyComplete_l1Space)
end VectorLattice.ConditionalRieszTriple

namespace Papers.arxiv_2312_12454

open VectorLattice

section OrderHelpers

private lemma posPart_le_abs_elem {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] (x : X) : x⁺ ≤ |x| :=
  sup_le (le_abs_self x) (abs_nonneg x)

private lemma negPart_le_abs_elem {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] (x : X) : x⁻ ≤ |x| :=
  sup_le (neg_le_abs x) (abs_nonneg x)

private lemma isLUB_latticeSup_of_bdd {X : Type*} [PartialOrder X] [Zero X]
    [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB S (latticeSup S) :=
  isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)

private lemma isLUB_image_of_directedOn_of_isOrderContinuous
    {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    {f : X → Y} (hf : IsOrderContinuous f) (hmono : Monotone f)
    {ι : Type*} [Nonempty ι] {z : ι → X} {y : X}
    (hdir : DirectedOn (· ≤ ·) (Set.range z)) (hlub : IsLUB (Set.range z) y) :
    IsLUB (Set.range fun i ↦ f (z i)) (f y) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨by rintro _ ⟨i, rfl⟩; exact hmono (hlub.1 ⟨i, rfl⟩), fun w hw ↦ ?_⟩
  let Δ := ↥(Set.range z)
  have hneΔ : Nonempty Δ := ⟨⟨z i₀, i₀, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun d₁ d₂ ↦ by
    obtain ⟨x₃, hx₃, h₁, h₂⟩ := hdir d₁.1 d₁.2 d₂.1 d₂.2
    exact ⟨⟨x₃, hx₃⟩, h₁, h₂⟩⟩
  let S : Set X := {s : X | ∃ d : Δ, s = y - d.1}
  have hS_ne : S.Nonempty := ⟨y - z i₀, ⟨z i₀, i₀, rfl⟩, rfl⟩
  have hS_dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
    obtain ⟨d₃, h₁, h₂⟩ := directed_of (· ≤ ·) d₁ d₂
    exact ⟨y - d₃.1, ⟨d₃, rfl⟩,
      sub_le_sub_left (show d₁.1 ≤ d₃.1 from h₁) y,
      sub_le_sub_left (show d₂.1 ≤ d₃.1 from h₂) y⟩
  have hS_glb : IsGLB S 0 := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rintro _ ⟨d, rfl⟩
      exact sub_nonneg.mpr (hlub.1 d.2)
    · have hy_le : y ≤ y - v := hlub.2 (by
        rintro _ ⟨i, rfl⟩
        exact le_sub_comm.mp (hv ⟨⟨z i, i, rfl⟩, rfl⟩))
      exact sub_nonpos.mp
        ((sub_le_iff_le_add'.mpr (by simpa [sub_eq_add_neg] using hy_le)).trans_eq (sub_self y))
  have hnet : OrderTendsto (fun d : Δ ↦ d.1) y := by
    refine ⟨S, hS_ne, hS_dir, hS_glb, ?_⟩
    rintro _ ⟨d, rfl⟩
    refine ⟨d, fun t ht ↦ ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hlub.1 t.2)), neg_sub]
    exact sub_le_sub_left (show d.1 ≤ t.1 from ht) y
  obtain ⟨U, ⟨u₀, hu₀⟩, _, hglbU, hboundU⟩ := hf.orderTendsto hnet
  have hfy_le : f y - w ∈ lowerBounds U := by
    intro u hu
    obtain ⟨d, hd⟩ := hboundU u hu
    obtain ⟨i, hi⟩ := d.2
    have hfd_le_w : f d.1 ≤ w := hi ▸ hw ⟨i, rfl⟩
    have hdiff : f y - f d.1 ≤ u := by
      have h1 := hd d le_rfl
      dsimp only [Function.comp_apply] at h1
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono (hlub.1 d.2))), neg_sub] at h1
      exact h1
    exact (sub_le_sub_left hfd_le_w (f y)).trans hdiff
  exact sub_nonpos.mp (hglbU.2 hfy_le)

private lemma univEmbed_lowerSet_nonempty {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} (hu : 0 ≤ u) :
    {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}.Nonempty :=
  ⟨0, le_rfl, by simpa only [map_zero] using hu⟩

private lemma isLUB_univEmbed_lowerSet_elem {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} (hu : 0 ≤ u) :
    IsLUB (univEmbed e '' {y : E | 0 ≤ y ∧ univEmbed e y ≤ u}) u := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact hy.2, fun w hw ↦ ?_⟩
  set uw := u ⊓ w
  have huw0 : 0 ≤ uw :=
    le_inf hu (hw ⟨0, ⟨le_rfl, by simpa only [map_zero] using hu⟩, map_zero _⟩)
  have huw_le_u : uw ≤ u := inf_le_left
  have huw_le_w : uw ≤ w := inf_le_right
  set d := u - uw
  have hd0 : 0 ≤ d := sub_nonneg.mpr huw_le_u
  have hd_eq : d = 0 := by
    by_contra hd_ne
    have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_ne)
    obtain ⟨v, ⟨y, rfl⟩, hy_pos, hy_le_d⟩ :=
      (isOrderDense_iff.mp (isOrderDense_range_univEmbed e)) (x := d) hd_pos
    have hy0 : 0 ≤ y := by
      have hneg0 : univEmbed e (y⁻) = 0 := by
        rw [(isLatticeHom_univEmbed e).map_negPart, negPart_eq_zero.mpr hy_pos.le]
      exact negPart_eq_zero.mp (univEmbed_injective e (hneg0.trans (map_zero _).symm))
    have hnsmul_le : ∀ n : ℕ, n • univEmbed e y ≤ u := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih =>
        have hny_mem : n • y ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ u} :=
          ⟨nsmul_nonneg hy0 n, by rwa [map_nsmul]⟩
        have hny_le_w : n • univEmbed e y ≤ w := by
          rw [← map_nsmul]; exact hw ⟨n • y, hny_mem, rfl⟩
        have hny_le_uw : n • univEmbed e y ≤ uw := le_inf ih hny_le_w
        calc (n + 1) • univEmbed e y
            = univEmbed e y + n • univEmbed e y := succ_nsmul' _ _
          _ ≤ d + uw := add_le_add hy_le_d hny_le_uw
          _ = u := sub_add_cancel u uw
    have hy_zero : univEmbed e y = 0 :=
      IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hy_pos.le hu hnsmul_le
    exact hy_pos.ne' hy_zero
  have hu_eq_uw : u = uw := sub_eq_zero.mp hd_eq
  exact hu_eq_uw ▸ huw_le_w

private lemma exists_univEmbed_eq_of_nonneg_le_elem {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg} {x : E}
    (hu0 : 0 ≤ u) (hu_le : u ≤ univEmbed e x) :
    ∃! y : E, 0 ≤ y ∧ univEmbed e y = u := by
  have habs_le : |u| ≤ |univEmbed e x| := by
    rw [abs_of_nonneg hu0, ← (isLatticeHom_univEmbed e).map_abs]
    exact hu_le.trans ((isLatticeHom_univEmbed e).monotone (le_abs_self x))
  obtain ⟨y, hy⟩ := (isOrderIdeal_iff.mp (isOrderIdeal_range_univEmbed e)) habs_le ⟨x, rfl⟩
  have hy0 : 0 ≤ y := by
    refine negPart_eq_zero.mp (univEmbed_injective e ?_)
    rw [(isLatticeHom_univEmbed e).map_negPart, negPart_eq_zero.mpr (hy ▸ hu0), map_zero]
  exact ⟨y, ⟨hy0, hy⟩, fun y' ⟨_, hy'⟩ ↦ univEmbed_injective e (hy'.trans hy.symm)⟩

private lemma posPart_sub_eq_left_of_disjoint {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : Disjoint a b) :
    (a - b)⁺ = a := by
  have hinf : a ⊓ b = 0 := (disjoint_iff_of_nonneg ha hb).mp hd
  have hsup : a ⊔ b = a + b := by
    have hdiff : a + b - (a ⊔ b) = a ⊓ b := by
      calc a + b - (a ⊔ b) = a + b + (-a ⊓ -b) := by rw [sub_eq_add_neg, neg_sup]
        _ = (a + b + -a) ⊓ (a + b + -b) := add_inf _ _ _
        _ = b ⊓ a := by simp
        _ = a ⊓ b := inf_comm _ _
    rw [hinf] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  rw [posPart_def]
  apply add_right_cancel (b := b)
  rw [sup_add, sub_add_cancel, zero_add, hsup]

private lemma negPart_sub_eq_right_of_disjoint {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : Disjoint a b) :
    (a - b)⁻ = b := by
  have h1 : (a - b)⁺ - (a - b)⁻ = a - b := posPart_sub_negPart (a - b)
  rw [posPart_sub_eq_left_of_disjoint ha hb hd] at h1
  exact sub_right_inj.mp h1

end OrderHelpers

/-! ### Positive-Cone Extension of `S` to `L^1(T)_+` -/

section ConeExtension

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- Positive-cone extension `S₊ : (E^u)₊ → E^u` of a conditional expectation preserving operator
`S : E →ₗ[ℝ] E`, defined by lower approximation `⋁ {univEmbed e (S x) | 0 ≤ x, univEmbed e x ≤ u}`.
-/
@[expose]
noncomputable def CondExpPreservingSystem.extL1ConeOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    (u : UniversalCompletion e sys.triple.nonneg_unit) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  latticeSup
    ((fun x : E ↦ univEmbed e (sys.op x)) '' {x : E | 0 ≤ x ∧ univEmbed e x ≤ u})

/-- Definitional unfolding of `CondExpPreservingSystem.extL1ConeOp`. -/
lemma CondExpPreservingSystem.extL1ConeOp_def {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    (u : UniversalCompletion e sys.triple.nonneg_unit) :
    sys.extL1ConeOp u =
      let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
      latticeSup
        ((fun x : E ↦ univEmbed e (sys.op x)) '' {x : E | 0 ≤ x ∧ univEmbed e x ≤ u}) :=
  rfl

private lemma directedOn_range_lowerSet_map {e : E} [IsWeakOrderUnit e] (he : 0 ≤ e)
    (u : UniversalCompletion e he) {Y : Type*} [Preorder Y] (g : E → Y) (hg : Monotone g) :
    DirectedOn (· ≤ ·)
      (Set.range fun i : {x : E | 0 ≤ x ∧ univEmbed e x ≤ u} ↦ g i.1) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have hij_mem : i.1 ⊔ j.1 ∈ {x : E | 0 ≤ x ∧ univEmbed e x ≤ u} := by
    refine ⟨le_sup_of_le_left i.2.1, ?_⟩
    rw [(isLatticeHom_univEmbed e).map_sup]
    exact sup_le i.2.2 j.2.2
  exact ⟨g (i.1 ⊔ j.1), ⟨⟨i.1 ⊔ j.1, hij_mem⟩, rfl⟩, hg le_sup_left, hg le_sup_right⟩

private lemma CondExpPreservingSystem.extL1ConeOp_bddAbove {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {u : UniversalCompletion e sys.triple.nonneg_unit} (hu : u ∈ sys.triple.l1Cone) :
    let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
    BddAbove
      ((fun x : E ↦ univEmbed e (sys.op x)) '' {x : E | 0 ≤ x ∧ univEmbed e x ≤ u}) := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  let I := {x : E | 0 ≤ x ∧ univEmbed e x ≤ u}
  have hneI : Nonempty I := ⟨⟨0, le_rfl, by simpa only [map_zero] using hu.1⟩⟩
  let f : I → ↥sys.triple.l1Space := fun i ↦ sys.triple.l1Embed (sys.op i.1)
  have hf0 : ∀ i : I, 0 ≤ f i := fun i ↦
    sys.triple.isLatticeHom_l1Embed.nonneg_of_nonneg (sys.isLatticeHom_op.nonneg_of_nonneg i.2.1)
  have hf_dir : DirectedOn (· ≤ ·) (Set.range f) :=
    directedOn_range_lowerSet_map sys.triple.nonneg_unit u _
      (sys.triple.isLatticeHom_l1Embed.monotone.comp sys.isLatticeHom_op.monotone)
  have hT_lub : IsLUB ((fun y : E ↦ univEmbed e (T y)) '' I) (sys.triple.extCondExpPos u) :=
    isLUB_latticeSup_of_bdd ((univEmbed_lowerSet_nonempty hu.1).image _) hu.2
  let bT : ↥sys.triple.l1Space :=
    ⟨sys.triple.extCondExpPos u, by
      rw [sys.triple.mem_l1Space_iff, abs_of_nonneg (sys.triple.extCondExpPos_nonneg hu)]
      exact sys.triple.extCondExpPos_mem_l1Cone hu⟩
  have hf_T_bdd : BddAbove (Set.range fun i : I ↦ sys.triple.extCondExp (f i)) := by
    refine ⟨bT, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only [f]
    change (sys.triple.extCondExp (sys.triple.l1Embed (sys.op i.1))).1 ≤ bT.1
    rw [sys.triple.extCondExp_l1Embed, sys.comp_op, sys.triple.coe_l1Embed]
    exact hT_lub.1 ⟨i.1, i.2, rfl⟩
  obtain ⟨B, hB⟩ := sys.triple.isTUniversallyComplete_l1Space.bddAbove f hf0 hf_dir hf_T_bdd
  refine ⟨B.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hB ⟨⟨x, hx⟩, rfl⟩

/-- `sys.extL1ConeOp` preserves `sys.triple.l1Cone` and satisfies
`sys.triple.extCondExpPos (sys.extL1ConeOp u) = sys.triple.extCondExpPos u`. -/
theorem CondExpPreservingSystem.extCondExpPos_extL1ConeOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {u : UniversalCompletion e sys.triple.nonneg_unit} (hu : u ∈ sys.triple.l1Cone) :
    sys.extL1ConeOp u ∈ sys.triple.l1Cone ∧
      sys.triple.extCondExpPos (sys.extL1ConeOp u) = sys.triple.extCondExpPos u := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  let I := {x : E | 0 ≤ x ∧ univEmbed e x ≤ u}
  have hneI : Nonempty I := ⟨⟨0, le_rfl, by simpa only [map_zero] using hu.1⟩⟩
  let f : I → ↥sys.triple.l1Space := fun i ↦ sys.triple.l1Embed (sys.op i.1)
  have hf0 : ∀ i : I, 0 ≤ f i := fun i ↦
    sys.triple.isLatticeHom_l1Embed.nonneg_of_nonneg (sys.isLatticeHom_op.nonneg_of_nonneg i.2.1)
  have hf_dir : DirectedOn (· ≤ ·) (Set.range f) :=
    directedOn_range_lowerSet_map sys.triple.nonneg_unit u _
      (sys.triple.isLatticeHom_l1Embed.monotone.comp sys.isLatticeHom_op.monotone)
  have hbdd_eu := sys.extL1ConeOp_bddAbove hu
  have hne_eu : ((fun x : E ↦ univEmbed e (sys.op x)) '' I).Nonempty :=
    (univEmbed_lowerSet_nonempty hu.1).image _
  have hlub_eu : IsLUB ((fun x : E ↦ univEmbed e (sys.op x)) '' I) (sys.extL1ConeOp u) :=
    isLUB_latticeSup_of_bdd hne_eu hbdd_eu
  have hsu0 : 0 ≤ sys.extL1ConeOp u :=
    hlub_eu.1 ⟨0, ⟨le_rfl, by simpa only [map_zero] using hu.1⟩, by simp⟩
  have hT_lub : IsLUB ((fun y : E ↦ univEmbed e (T y)) '' I) (sys.triple.extCondExpPos u) :=
    isLUB_latticeSup_of_bdd ((univEmbed_lowerSet_nonempty hu.1).image _) hu.2
  let bT : ↥sys.triple.l1Space :=
    ⟨sys.triple.extCondExpPos u, by
      rw [sys.triple.mem_l1Space_iff, abs_of_nonneg (sys.triple.extCondExpPos_nonneg hu)]
      exact sys.triple.extCondExpPos_mem_l1Cone hu⟩
  have hf_bdd : BddAbove (Set.range f) := by
    obtain ⟨b, hb⟩ := sys.triple.isTUniversallyComplete_l1Space.bddAbove f hf0 hf_dir
      ⟨bT, by
        rintro _ ⟨i, rfl⟩
        dsimp only [f]
        change (sys.triple.extCondExp (sys.triple.l1Embed (sys.op i.1))).1 ≤ bT.1
        rw [sys.triple.extCondExp_l1Embed, sys.comp_op, sys.triple.coe_l1Embed]
        exact hT_lub.1 ⟨i.1, i.2, rfl⟩⟩
    exact ⟨b, by rintro _ ⟨i, rfl⟩; exact hb ⟨i, rfl⟩⟩
  obtain ⟨g, hg_lub⟩ := IsDedekindComplete.exists_isLUB (Set.range_nonempty f) hf_bdd
  have hg_val_lub : IsLUB (Subtype.val '' Set.range f) g.1 :=
    sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty f) hg_lub
  have hset_eq : Subtype.val '' Set.range f = (fun x : E ↦ univEmbed e (sys.op x)) '' I := by
    ext z
    simp only [Set.mem_image, Set.mem_range, f]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨sys.triple.l1Embed (sys.op x), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hg_eq : g.1 = sys.extL1ConeOp u :=
    (hset_eq ▸ hg_val_lub).unique hlub_eu
  have hsu_mem : sys.extL1ConeOp u ∈ sys.triple.l1Cone := by
    have hg2 := g.2
    rw [sys.triple.mem_l1Space_iff, hg_eq, abs_of_nonneg hsu0] at hg2
    exact hg2
  refine ⟨hsu_mem, ?_⟩
  have hT_ext_lub : IsLUB (Set.range fun i : I ↦ sys.triple.extCondExp (f i))
      (sys.triple.extCondExp g) :=
    isLUB_image_of_directedOn_of_isOrderContinuous
      sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
      hf_dir hg_lub
  have hT_ext_val_lub :
      IsLUB (Subtype.val '' Set.range fun i : I ↦ sys.triple.extCondExp (f i))
        (sys.triple.extCondExp g).1 :=
    sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty _) hT_ext_lub
  have hT_set_eq : Subtype.val '' Set.range (fun i : I ↦ sys.triple.extCondExp (f i)) =
      (fun y : E ↦ univEmbed e (T y)) '' I := by
    ext z
    simp only [Set.mem_image, Set.mem_range, f]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.1, i.2, by rw [sys.triple.extCondExp_l1Embed, sys.comp_op, sys.triple.coe_l1Embed]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨sys.triple.extCondExp (sys.triple.l1Embed (sys.op y)), ⟨⟨y, hy⟩, rfl⟩,
        by rw [sys.triple.extCondExp_l1Embed, sys.comp_op, sys.triple.coe_l1Embed]⟩
  have hg_cond_eq : (sys.triple.extCondExp g).1 = sys.triple.extCondExpPos u :=
    (hT_set_eq ▸ hT_ext_val_lub).unique hT_lub
  have hg_nonneg : 0 ≤ g := Subtype.mk_le_mk.mpr (hg_eq ▸ hsu0)
  rw [sys.triple.extCondExp_of_nonneg hg_nonneg, hg_eq] at hg_cond_eq
  exact hg_cond_eq

/-- On `univEmbed e x` with `0 ≤ x`, `sys.extL1ConeOp (univEmbed e x) = univEmbed e (sys.op x)`. -/
theorem CondExpPreservingSystem.extL1ConeOp_univEmbed {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) [IsWeakOrderUnit e] {x : E} (hx : 0 ≤ x) :
    sys.extL1ConeOp (univEmbed e x) = univEmbed e (sys.op x) := by
  have hu := sys.triple.univEmbed_mem_l1Cone hx
  have hne : ((fun y : E ↦ univEmbed e (sys.op y)) ''
      {y : E | 0 ≤ y ∧ univEmbed e y ≤ univEmbed e x}).Nonempty :=
    (univEmbed_lowerSet_nonempty hu.1).image _
  have hlub := isLUB_latticeSup_of_bdd hne (sys.extL1ConeOp_bddAbove hu)
  refine le_antisymm ?_ (hlub.1 ⟨x, ⟨hx, le_rfl⟩, rfl⟩)
  refine hlub.2 ?_
  rintro _ ⟨y, ⟨_, hy_le⟩, rfl⟩
  have hyx : y ≤ x := inf_eq_left.mp (univEmbed_injective e
    (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hy_le]))
  exact (isLatticeHom_univEmbed e).monotone (sys.isLatticeHom_op.monotone hyx)

/-- `sys.extL1ConeOp 0 = 0`. -/
@[simp]
theorem CondExpPreservingSystem.extL1ConeOp_zero {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.extL1ConeOp 0 = 0 := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  simpa only [map_zero] using sys.extL1ConeOp_univEmbed (le_refl (0 : E))

/-- `sys.extL1ConeOp 1 = 1`. -/
@[simp]
theorem CondExpPreservingSystem.extL1ConeOp_one {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.extL1ConeOp 1 = 1 := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  rw [← univEmbed_unit e, sys.extL1ConeOp_univEmbed sys.triple.nonneg_unit, sys.op_unit]

/-- Monotonicity of `sys.extL1ConeOp` on `sys.triple.l1Cone`. -/
theorem CondExpPreservingSystem.extL1ConeOp_mono {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {u v : UniversalCompletion e sys.triple.nonneg_unit}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ∈ sys.triple.l1Cone) :
    sys.extL1ConeOp u ≤ sys.extL1ConeOp v := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have hu_mem := sys.triple.mem_l1Cone_of_nonneg_of_le hu huv hv
  refine (isLUB_latticeSup_of_bdd
    ((univEmbed_lowerSet_nonempty hu).image _) (sys.extL1ConeOp_bddAbove hu_mem)).2 ?_
  rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
  exact (isLUB_latticeSup_of_bdd
    ((univEmbed_lowerSet_nonempty hv.1).image _) (sys.extL1ConeOp_bddAbove hv)).1
    ⟨y, ⟨hy0, hy_le.trans huv⟩, rfl⟩

/-- Additivity of `sys.extL1ConeOp` on `sys.triple.l1Cone`. -/
theorem CondExpPreservingSystem.extL1ConeOp_add {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {u v : UniversalCompletion e sys.triple.nonneg_unit}
    (hu : u ∈ sys.triple.l1Cone) (hv : v ∈ sys.triple.l1Cone) :
    sys.extL1ConeOp (u + v) = sys.extL1ConeOp u + sys.extL1ConeOp v := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have huv_mem : u + v ∈ sys.triple.l1Cone := (sys.triple.extCondExpPos_add hu hv).1
  have hlu := isLUB_latticeSup_of_bdd
    ((univEmbed_lowerSet_nonempty hu.1).image _) (sys.extL1ConeOp_bddAbove hu)
  have hlv := isLUB_latticeSup_of_bdd
    ((univEmbed_lowerSet_nonempty hv.1).image _) (sys.extL1ConeOp_bddAbove hv)
  have hluv := isLUB_latticeSup_of_bdd
    ((univEmbed_lowerSet_nonempty huv_mem.1).image _) (sys.extL1ConeOp_bddAbove huv_mem)
  refine le_antisymm (hluv.2 ?_) ?_
  · rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
    set w₁ := univEmbed e y ⊓ u
    set w₂ := univEmbed e y - w₁
    have hw₁0 : 0 ≤ w₁ := le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy0) hu.1
    have hw₂0 : 0 ≤ w₂ := sub_nonneg.mpr inf_le_left
    have hw₂_le_v : w₂ ≤ v := by
      have hsub : w₂ = (univEmbed e y - u)⁺ := by
        dsimp only [w₂, w₁]
        rw [sub_inf, sub_self, sup_comm, ← posPart_def]
      rw [hsub]
      exact sup_le (sub_le_iff_le_add'.mpr hy_le) hv.1
    obtain ⟨y₁, ⟨hy₁0, hy₁_eq⟩, _⟩ := exists_univEmbed_eq_of_nonneg_le_elem hw₁0 inf_le_left
    obtain ⟨y₂, ⟨hy₂0, hy₂_eq⟩, _⟩ :=
      exists_univEmbed_eq_of_nonneg_le_elem hw₂0 (sub_le_self _ hw₁0)
    have hy_eq : y = y₁ + y₂ := univEmbed_injective e (by
      rw [map_add, hy₁_eq, hy₂_eq, add_sub_cancel])
    dsimp only
    rw [hy_eq, map_add, map_add]
    exact add_le_add
      (hlu.1 ⟨y₁, ⟨hy₁0, hy₁_eq.trans_le inf_le_right⟩, rfl⟩)
      (hlv.1 ⟨y₂, ⟨hy₂0, hy₂_eq.trans_le hw₂_le_v⟩, rfl⟩)
  · have h1 : ∀ a ∈ (fun y : E ↦ univEmbed e (sys.op y)) ''
        {y : E | 0 ≤ y ∧ univEmbed e y ≤ u},
        a ≤ sys.extL1ConeOp (u + v) - sys.extL1ConeOp v := by
      rintro _ ⟨y₁, ⟨hy₁0, hy₁_le⟩, rfl⟩
      rw [sys.extL1ConeOp_def v]
      dsimp only
      have hsum_le : latticeSup ((fun y : E ↦ univEmbed e (sys.op y)) ''
          {y : E | 0 ≤ y ∧ univEmbed e y ≤ v}) ≤
          sys.extL1ConeOp (u + v) - univEmbed e (sys.op y₁) := by
        refine hlv.2 ?_
        rintro _ ⟨y₂, ⟨hy₂0, hy₂_le⟩, rfl⟩
        dsimp only
        refine le_sub_iff_add_le.mpr ?_
        rw [add_comm, ← map_add, ← map_add]
        exact hluv.1 ⟨y₁ + y₂,
          ⟨add_nonneg hy₁0 hy₂0, by rw [map_add]; exact add_le_add hy₁_le hy₂_le⟩, rfl⟩
      exact le_sub_iff_add_le.mpr (le_sub_iff_add_le'.mp hsum_le)
    exact add_le_of_le_sub_right (hlu.2 h1)

/-- Positive homogeneity of `sys.extL1ConeOp` on `sys.triple.l1Cone`. -/
theorem CondExpPreservingSystem.extL1ConeOp_smul {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {r : ℝ} (hr : 0 ≤ r) {u : UniversalCompletion e sys.triple.nonneg_unit}
    (hu : u ∈ sys.triple.l1Cone) :
    sys.extL1ConeOp (r • u) = r • sys.extL1ConeOp u := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [sys.extL1ConeOp_zero]
  · have hru_mem : r • u ∈ sys.triple.l1Cone := (sys.triple.extCondExpPos_smul hr hu).1
    have hlu := isLUB_latticeSup_of_bdd
      ((univEmbed_lowerSet_nonempty hu.1).image _) (sys.extL1ConeOp_bddAbove hu)
    have hlru := isLUB_latticeSup_of_bdd
      ((univEmbed_lowerSet_nonempty hru_mem.1).image _) (sys.extL1ConeOp_bddAbove hru_mem)
    refine le_antisymm (hlru.2 ?_) ?_
    · rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
      have hmem : r⁻¹ • y ∈ {w : E | 0 ≤ w ∧ univEmbed e w ≤ u} := by
        refine ⟨smul_nonneg (inv_nonneg.mpr hr) hy0, ?_⟩
        rw [map_smul]
        exact (smul_le_smul_of_nonneg_left hy_le (inv_nonneg.mpr hr)).trans_eq
          (inv_smul_smul₀ hr_pos.ne' u)
      have hle := smul_le_smul_of_nonneg_left (hlu.1 ⟨r⁻¹ • y, hmem, rfl⟩) hr
      rwa [← map_smul, ← map_smul, smul_inv_smul₀ hr_pos.ne'] at hle
    · have h1 : ∀ a ∈ (fun y : E ↦ univEmbed e (sys.op y)) ''
          {y : E | 0 ≤ y ∧ univEmbed e y ≤ u},
          a ≤ r⁻¹ • sys.extL1ConeOp (r • u) := by
        rintro _ ⟨y, ⟨hy0, hy_le⟩, rfl⟩
        have hmem : r • y ∈ {w : E | 0 ≤ w ∧ univEmbed e w ≤ r • u} :=
          ⟨smul_nonneg hr hy0, by rw [map_smul]; exact smul_le_smul_of_nonneg_left hy_le hr⟩
        have hle := smul_le_smul_of_nonneg_left (hlru.1 ⟨r • y, hmem, rfl⟩) (inv_nonneg.mpr hr)
        rwa [← map_smul, ← map_smul, inv_smul_smul₀ hr_pos.ne'] at hle
      have hle_final := smul_le_smul_of_nonneg_left (hlu.2 h1) hr
      rwa [smul_inv_smul₀ hr_pos.ne'] at hle_final

/-- Order continuity from below of `sys.extL1ConeOp` on `sys.triple.l1Cone`. -/
theorem CondExpPreservingSystem.extL1ConeOp_orderContinuous_below {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {ι : Type*} [Nonempty ι]
    {u : ι → UniversalCompletion e sys.triple.nonneg_unit}
    {u₀ : UniversalCompletion e sys.triple.nonneg_unit}
    (hdir : DirectedOn (· ≤ ·) (Set.range u))
    (hu_mem : ∀ i, u i ∈ sys.triple.l1Cone)
    (hlub : IsLUB (Set.range u) u₀)
    (hu₀_mem : u₀ ∈ sys.triple.l1Cone) :
    IsLUB (Set.range fun i ↦ sys.extL1ConeOp (u i)) (sys.extL1ConeOp u₀) := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  refine ⟨fun _ ⟨i, hi⟩ ↦
    hi ▸ sys.extL1ConeOp_mono (hu_mem i).1 (hlub.1 ⟨i, rfl⟩) hu₀_mem, fun w hw ↦ ?_⟩
  have hne_u₀ : ((fun y : E ↦ univEmbed e (sys.op y)) ''
      {y : E | 0 ≤ y ∧ univEmbed e y ≤ u₀}).Nonempty :=
    (univEmbed_lowerSet_nonempty hu₀_mem.1).image _
  refine (isLUB_latticeSup_of_bdd hne_u₀ (sys.extL1ConeOp_bddAbove hu₀_mem)).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hsec : ∀ i : ι, ∃! z : E, 0 ≤ z ∧ univEmbed e z = univEmbed e y ⊓ u i := fun i ↦
    exists_univEmbed_eq_of_nonneg_le_elem
      (le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy.1) (hu_mem i).1) inf_le_left
  choose z hz using hsec
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ (hz i).1.1
  have hz_eq : ∀ i, univEmbed e (z i) = univEmbed e y ⊓ u i := fun i ↦ (hz i).1.2
  have hz_dir : DirectedOn (· ≤ ·) (Set.range z) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, hik, hjk⟩ := hdir (u i) ⟨i, rfl⟩ (u j) ⟨j, rfl⟩
    refine ⟨z k, ⟨k, rfl⟩, ?_, ?_⟩
    · exact inf_eq_left.mp (univEmbed_injective e (by
        rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, hz_eq k,
          inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hik))]))
    · exact inf_eq_left.mp (univEmbed_injective e (by
        rw [(isLatticeHom_univEmbed e).map_inf, hz_eq j, hz_eq k,
          inf_eq_left.mpr (le_inf inf_le_left (inf_le_right.trans hjk))]))
  have hzlub_u : IsLUB (Set.range fun i ↦ univEmbed e (z i)) (univEmbed e y) := by
    refine ⟨?_, fun w' hw' ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hz_eq i]
      exact inf_le_left
    · have h1 : ∀ i : ι, u i ≤ w' + (u₀ - univEmbed e y) := fun i ↦ by
        have hsub : u i - (univEmbed e y ⊓ u i) = (u i - univEmbed e y)⁺ := by
          simp only [posPart_def, sub_inf, sub_self, sup_comm]
        have hle2 : u i - (univEmbed e y ⊓ u i) ≤ u₀ - univEmbed e y := by
          rw [hsub]
          exact sup_le (sub_le_sub_right (hlub.1 ⟨i, rfl⟩) _) (sub_nonneg.mpr hy.2)
        calc u i ≤ univEmbed e (z i) + (u₀ - univEmbed e y) := by
              rw [hz_eq i]; exact le_add_of_sub_left_le hle2
          _ ≤ w' + (u₀ - univEmbed e y) := add_le_add (hw' ⟨i, rfl⟩) le_rfl
      have hu₀_le : u₀ ≤ w' + (u₀ - univEmbed e y) :=
        hlub.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
      have h2 := add_le_add_right hu₀_le (univEmbed e y - u₀)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h2
  have hzlub : IsLUB (Set.range z) y := by
    refine ⟨?_, fun w' hw' ↦ ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, hz_eq i, inf_eq_left.mpr inf_le_left]))
    · have hle_w := hzlub_u.2
        (by rintro _ ⟨i, rfl⟩; exact (isLatticeHom_univEmbed e).monotone (hw' ⟨i, rfl⟩))
      exact inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hle_w]))
  have hoc_comp : IsOrderContinuous (fun x : E ↦ univEmbed e (sys.op x)) :=
    (isOrderContinuous_univEmbed e).comp sys.isOrderContinuous_op
  have hmono_comp : Monotone (fun x : E ↦ univEmbed e (sys.op x)) :=
    (isLatticeHom_univEmbed e).monotone.comp sys.isLatticeHom_op.monotone
  refine (isLUB_image_of_directedOn_of_isOrderContinuous hoc_comp hmono_comp hz_dir hzlub).2 ?_
  rintro _ ⟨i, rfl⟩
  have hnei := (univEmbed_lowerSet_nonempty (hu_mem i).1).image (fun x : E ↦ univEmbed e (sys.op x))
  have hlui := isLUB_latticeSup_of_bdd hnei (sys.extL1ConeOp_bddAbove (hu_mem i))
  exact (hlui.1 ⟨z i, ⟨hz0 i, (hz_eq i).trans_le inf_le_right⟩, rfl⟩).trans (hw ⟨i, rfl⟩)

end ConeExtension

/-! ### Linear Extension to `L^1(T)` and Theorem 9 -/

section L1OperatorExtension

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- Extension `Ŝ : L^1(T) →ₗ[ℝ] L^1(T)` of `S : E →ₗ[ℝ] E` to `sys.triple.l1Space`
(Theorem `\label{Ext}` of `arXiv:2312.12454`). -/
noncomputable def CondExpPreservingSystem.extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    ↥sys.triple.l1Space →ₗ[ℝ] ↥sys.triple.l1Space where
  toFun f :=
    ⟨sys.extL1ConeOp f.1⁺ - sys.extL1ConeOp f.1⁻,
      sys.triple.mem_l1Space_iff_sub_l1Cone.mpr
        ⟨sys.extL1ConeOp f.1⁺,
          (sys.extCondExpPos_extL1ConeOp
            (sys.triple.mem_l1Cone_of_nonneg_of_le
              (posPart_nonneg f.1) (posPart_le_abs_elem f.1) f.2)).1,
          sys.extL1ConeOp f.1⁻,
          (sys.extCondExpPos_extL1ConeOp
            (sys.triple.mem_l1Cone_of_nonneg_of_le
              (negPart_nonneg f.1) (negPart_le_abs_elem f.1) f.2)).1,
          rfl⟩⟩
  map_add' f g := by
    apply Subtype.ext
    have hf := f.2; have hg := g.2; have hfg := (f + g).2
    have hfp := sys.triple.mem_l1Cone_of_nonneg_of_le
      (posPart_nonneg f.1) (posPart_le_abs_elem f.1) hf
    have hfn := sys.triple.mem_l1Cone_of_nonneg_of_le
      (negPart_nonneg f.1) (negPart_le_abs_elem f.1) hf
    have hgp := sys.triple.mem_l1Cone_of_nonneg_of_le
      (posPart_nonneg g.1) (posPart_le_abs_elem g.1) hg
    have hgn := sys.triple.mem_l1Cone_of_nonneg_of_le
      (negPart_nonneg g.1) (negPart_le_abs_elem g.1) hg
    have hfgp := sys.triple.mem_l1Cone_of_nonneg_of_le
      (posPart_nonneg (f + g).1) (posPart_le_abs_elem (f + g).1) hfg
    have hfgn := sys.triple.mem_l1Cone_of_nonneg_of_le
      (negPart_nonneg (f + g).1) (negPart_le_abs_elem (f + g).1) hfg
    have hdecomp : (f + g).1⁺ + (f.1⁻ + g.1⁻) = (f.1⁺ + g.1⁺) + (f + g).1⁻ := by
      have h1 : (f + g).1⁺ - (f + g).1⁻ = (f.1⁺ - f.1⁻) + (g.1⁺ - g.1⁻) := by
        rw [posPart_sub_negPart, posPart_sub_negPart, posPart_sub_negPart]; rfl
      exact sub_eq_sub_iff_add_eq_add.mp (by
        calc (f + g).1⁺ - (f + g).1⁻ = (f.1⁺ - f.1⁻) + (g.1⁺ - g.1⁻) := h1
          _ = (f.1⁺ + g.1⁺) - (f.1⁻ + g.1⁻) := by abel)
    have hsum1 := sys.extL1ConeOp_add hfgp (sys.triple.extCondExpPos_add hfn hgn).1
    have hsum2 := sys.extL1ConeOp_add (sys.triple.extCondExpPos_add hfp hgp).1 hfgn
    rw [hdecomp, hsum2, sys.extL1ConeOp_add hfp hgp, sys.extL1ConeOp_add hfn hgn] at hsum1
    change sys.extL1ConeOp (f + g).1⁺ - sys.extL1ConeOp (f + g).1⁻ =
      (sys.extL1ConeOp f.1⁺ - sys.extL1ConeOp f.1⁻) +
        (sys.extL1ConeOp g.1⁺ - sys.extL1ConeOp g.1⁻)
    rw [sub_eq_iff_eq_add]
    calc sys.extL1ConeOp (f + g).1⁺
        = (sys.extL1ConeOp (f + g).1⁺ + (sys.extL1ConeOp f.1⁻ + sys.extL1ConeOp g.1⁻)) -
            (sys.extL1ConeOp f.1⁻ + sys.extL1ConeOp g.1⁻) := (add_sub_cancel_right _ _).symm
      _ = (sys.extL1ConeOp f.1⁺ + sys.extL1ConeOp g.1⁺ + sys.extL1ConeOp (f + g).1⁻) -
            (sys.extL1ConeOp f.1⁻ + sys.extL1ConeOp g.1⁻) := by rw [hsum1]
      _ = (sys.extL1ConeOp f.1⁺ - sys.extL1ConeOp f.1⁻) +
            (sys.extL1ConeOp g.1⁺ - sys.extL1ConeOp g.1⁻) +
              sys.extL1ConeOp (f + g).1⁻ := by abel
  map_smul' r f := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    have hf := f.2
    have hfp := sys.triple.mem_l1Cone_of_nonneg_of_le
      (posPart_nonneg f.1) (posPart_le_abs_elem f.1) hf
    have hfn := sys.triple.mem_l1Cone_of_nonneg_of_le
      (negPart_nonneg f.1) (negPart_le_abs_elem f.1) hf
    change sys.extL1ConeOp (r • f).1⁺ - sys.extL1ConeOp (r • f).1⁻ =
      r • (sys.extL1ConeOp f.1⁺ - sys.extL1ConeOp f.1⁻)
    rcases le_total 0 r with hr | hr
    · have hpos : (r • f).1⁺ = r • f.1⁺ := posPart_smul_of_nonneg hr f.1
      have hneg : (r • f).1⁻ = r • f.1⁻ := negPart_smul_of_nonneg hr f.1
      rw [hpos, hneg, sys.extL1ConeOp_smul hr hfp, sys.extL1ConeOp_smul hr hfn, ← smul_sub]
    · have hr' : 0 ≤ -r := neg_nonneg.mpr hr
      have hpos : (r • f).1⁺ = (-r) • f.1⁻ := by
        rw [show (r • f).1 = -((-r) • f.1) by simp [neg_smul], posPart_neg]
        exact negPart_smul_of_nonneg hr' f.1
      have hneg : (r • f).1⁻ = (-r) • f.1⁺ := by
        rw [show (r • f).1 = -((-r) • f.1) by simp [neg_smul], negPart_neg]
        exact posPart_smul_of_nonneg hr' f.1
      rw [hpos, hneg, sys.extL1ConeOp_smul hr' hfn, sys.extL1ConeOp_smul hr' hfp]
      simp [neg_smul, sub_eq_add_neg]
      abel

/-- Underlying element of `sys.extL1Op f` for nonnegative `f : ↥sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.coe_extL1Op_of_nonneg {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    (sys.extL1Op f).1 = sys.extL1ConeOp f.1 := by
  have hf0 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ f.1 := hf
  dsimp only [CondExpPreservingSystem.extL1Op, LinearMap.coe_mk, AddHom.coe_mk]
  rw [posPart_eq_self.mpr hf0, negPart_eq_zero.mpr hf0, sys.extL1ConeOp_zero, sub_zero]

/-- `sys.extL1Op` extends `sys.op` along `sys.triple.l1Embed`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.extL1Op_l1Embed {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (x : E) :
    sys.extL1Op (sys.triple.l1Embed x) = sys.triple.l1Embed (sys.op x) := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  apply Subtype.ext
  conv_lhs => rw [← posPart_sub_negPart x]
  conv_rhs => rw [← posPart_sub_negPart x]
  rw [map_sub, map_sub, map_sub, map_sub, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub,
    sys.coe_extL1Op_of_nonneg (sys.triple.isLatticeHom_l1Embed.nonneg_of_nonneg (posPart_nonneg x)),
    sys.coe_extL1Op_of_nonneg (sys.triple.isLatticeHom_l1Embed.nonneg_of_nonneg (negPart_nonneg x)),
    sys.triple.coe_l1Embed, sys.triple.coe_l1Embed,
    sys.triple.coe_l1Embed, sys.triple.coe_l1Embed,
    sys.extL1ConeOp_univEmbed (posPart_nonneg x),
    sys.extL1ConeOp_univEmbed (negPart_nonneg x)]

/-- `sys.extL1Op` fixes the weak order unit `sys.triple.l1Unit`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.extL1Op_l1Unit {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.extL1Op sys.triple.l1Unit = sys.triple.l1Unit := by
  rw [← sys.triple.l1Embed_unit, sys.extL1Op_l1Embed, sys.op_unit]

/-- `sys.extL1Op` preserves the extended conditional expectation:
`sys.triple.extCondExp (sys.extL1Op f) = sys.triple.extCondExp f`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.extCondExp_extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    sys.triple.extCondExp (sys.extL1Op f) = sys.triple.extCondExp f := by
  have hnonneg : ∀ g : ↥sys.triple.l1Space, 0 ≤ g →
      sys.triple.extCondExp (sys.extL1Op g) = sys.triple.extCondExp g := by
    intro g hg
    apply Subtype.ext
    have hg0 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ g.1 := hg
    have hg1 : g.1 ∈ sys.triple.l1Cone := by
      have h2 := g.2
      rw [sys.triple.mem_l1Space_iff, abs_of_nonneg hg0] at h2
      exact h2
    have hSg0 : 0 ≤ sys.extL1Op g := by
      change (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ (sys.extL1Op g).1
      rw [sys.coe_extL1Op_of_nonneg hg]
      exact (sys.extCondExpPos_extL1ConeOp hg1).1.1
    rw [sys.triple.extCondExp_of_nonneg hSg0, sys.coe_extL1Op_of_nonneg hg,
      (sys.extCondExpPos_extL1ConeOp hg1).2, sys.triple.extCondExp_of_nonneg hg]
  rw [← posPart_sub_negPart f, map_sub, map_sub, map_sub,
    hnonneg f⁺ (posPart_nonneg f), hnonneg f⁻ (negPart_nonneg f)]

/-- `sys.extL1Op` is a Riesz (vector lattice) homomorphism on `↥sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.isLatticeHom_extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    IsLatticeHom sys.extL1Op := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have hposPart : ∀ h : ↥sys.triple.l1Space, sys.extL1Op (h⁺) = (sys.extL1Op h)⁺ := by
    intro h
    apply Subtype.ext
    have hu : h.1⁺ ∈ sys.triple.l1Cone :=
      sys.triple.mem_l1Cone_of_nonneg_of_le (posPart_nonneg h.1) (posPart_le_abs_elem h.1) h.2
    have hv : h.1⁻ ∈ sys.triple.l1Cone :=
      sys.triple.mem_l1Cone_of_nonneg_of_le (negPart_nonneg h.1) (negPart_le_abs_elem h.1) h.2
    have hsu0 : 0 ≤ sys.extL1ConeOp h.1⁺ := (sys.extCondExpPos_extL1ConeOp hu).1.1
    have hsv0 : 0 ≤ sys.extL1ConeOp h.1⁻ := (sys.extCondExpPos_extL1ConeOp hv).1.1
    have hdisj_uv : Disjoint h.1⁺ h.1⁻ := disjoint_posPart_negPart h.1
    have hinf_uv : h.1⁺ ⊓ h.1⁻ = 0 := (disjoint_iff_of_nonneg (posPart_nonneg h.1)
      (negPart_nonneg h.1)).mp hdisj_uv
    have hlu := isLUB_latticeSup_of_bdd
      ((univEmbed_lowerSet_nonempty hu.1).image _) (sys.extL1ConeOp_bddAbove hu)
    have hlv := isLUB_latticeSup_of_bdd
      ((univEmbed_lowerSet_nonempty hv.1).image _) (sys.extL1ConeOp_bddAbove hv)
    have hinf_xy : ∀ x ∈ {x : E | 0 ≤ x ∧ univEmbed e x ≤ h.1⁺},
        ∀ y ∈ {y : E | 0 ≤ y ∧ univEmbed e y ≤ h.1⁻},
        univEmbed e (sys.op x) ⊓ univEmbed e (sys.op y) = 0 := by
      intro x hx y hy
      have hxy_inf_u : univEmbed e x ⊓ univEmbed e y = 0 := by
        refine le_antisymm ?_ (le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg hx.1)
          ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy.1))
        exact (inf_le_inf hx.2 hy.2).trans_eq hinf_uv
      have hxy_inf : x ⊓ y = 0 := univEmbed_injective e (by
        rw [(isLatticeHom_univEmbed e).map_inf, hxy_inf_u, map_zero])
      rw [← (isLatticeHom_univEmbed e).map_inf, ← sys.isLatticeHom_op.map_inf, hxy_inf,
        map_zero, map_zero]
    have hinf_x_sv : ∀ x ∈ {x : E | 0 ≤ x ∧ univEmbed e x ≤ h.1⁺},
        univEmbed e (sys.op x) ⊓ sys.extL1ConeOp h.1⁻ = 0 := by
      intro x hx
      have hlub_inf := isLUB_image_inf_left hlv (univEmbed e (sys.op x))
      refine le_antisymm (hlub_inf.2 ?_) (le_inf ((isLatticeHom_univEmbed e).nonneg_of_nonneg
        (sys.isLatticeHom_op.nonneg_of_nonneg hx.1)) hsv0)
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (hinf_xy x hx y hy).le
    have hinf_su_sv : sys.extL1ConeOp h.1⁺ ⊓ sys.extL1ConeOp h.1⁻ = 0 := by
      have hlub_inf := isLUB_image_inf_right hlu (sys.extL1ConeOp h.1⁻)
      refine le_antisymm (hlub_inf.2 ?_) (le_inf hsu0 hsv0)
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hinf_x_sv x hx).le
    have hdisj_s : Disjoint (sys.extL1ConeOp h.1⁺) (sys.extL1ConeOp h.1⁻) :=
      (disjoint_iff_of_nonneg hsu0 hsv0).mpr hinf_su_sv
    change (sys.extL1Op (h⁺)).1 = (sys.extL1ConeOp h.1⁺ - sys.extL1ConeOp h.1⁻)⁺
    rw [sys.coe_extL1Op_of_nonneg (posPart_nonneg h),
      posPart_sub_eq_left_of_disjoint hsu0 hsv0 hdisj_s]
    rfl
  intro f g
  have hsup_eq : f ⊔ g = f + (g - f)⁺ := by
    rw [posPart_def, add_sup, add_sub_cancel, add_zero, sup_comm]
  have hsup_eq' : sys.extL1Op f ⊔ sys.extL1Op g =
      sys.extL1Op f + (sys.extL1Op g - sys.extL1Op f)⁺ := by
    rw [posPart_def, add_sup, add_sub_cancel, add_zero, sup_comm]
  rw [hsup_eq, map_add, hposPart (g - f), map_sub, ← hsup_eq']

/-- `sys.extL1Op` is order continuous on `↥sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.isOrderContinuous_extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    IsOrderContinuous sys.extL1Op := by
  intro Γ _ _ _ x a hx
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := hx
  refine ⟨sys.extL1Op '' S, ⟨sys.extL1Op s₀, s₀, hs₀, rfl⟩,
    hdir.mono_comp fun _ _ (h : _ ≥ _) ↦ sys.isLatticeHom_extL1Op.monotone h,
    ⟨by rintro _ ⟨s, hs, rfl⟩; exact sys.isLatticeHom_extL1Op.nonneg_of_nonneg (hglb.1 hs),
      fun w hw ↦ ?_⟩,
    by rintro _ ⟨s, hs, rfl⟩
       obtain ⟨α₀, hα₀⟩ := hbound s hs
       refine ⟨α₀, fun α hα ↦ ?_⟩
       dsimp only [Function.comp_apply]
       rw [← map_sub, ← sys.isLatticeHom_extL1Op.map_abs]
       exact sys.isLatticeHom_extL1Op.monotone (hα₀ α hα)⟩
  have hglb_val : IsGLB (Subtype.val '' S) (0 : UniversalCompletion e sys.triple.nonneg_unit) :=
    sys.triple.isRegularSublattice_l1Space.isGLB ⟨s₀, hs₀⟩ hglb
  let J := {s : S | s.1 ≤ s₀}
  have hneJ : Nonempty ↥J := ⟨⟨⟨s₀, hs₀⟩, show s₀ ≤ s₀ from le_rfl⟩⟩
  have hdir_sub : DirectedOn (· ≤ ·) (Set.range fun j : J ↦ (s₀ - j.1.1).1) := by
    rintro _ ⟨⟨i, hi⟩, rfl⟩ _ ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨k, hk, hki, hkj⟩ := hdir i.1 i.2 j.1 j.2
    refine ⟨(s₀ - k).1, ⟨⟨⟨k, hk⟩, hki.trans hi⟩, rfl⟩,
      sub_le_sub_left hki _, sub_le_sub_left hkj _⟩
  have hlub_sub : IsLUB (Set.range fun j : J ↦ (s₀ - j.1.1).1) s₀.1 := by
    refine ⟨by rintro _ ⟨⟨j, hj⟩, rfl⟩; exact sub_le_self _ (hglb.1 j.2), fun v hv ↦ ?_⟩
    have hlb : s₀.1 - v ∈ lowerBounds (Subtype.val '' S) := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨k, hk, hks, hks₀⟩ := hdir s hs s₀ hs₀
      have hvk : (s₀ - k).1 ≤ v := hv ⟨⟨⟨k, hk⟩, hks₀⟩, rfl⟩
      exact (sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp hvk)).trans hks
    exact sub_nonpos.mp (hglb_val.2 hlb)
  have hmem_sub : ∀ j : J, (s₀ - j.1.1).1 ∈ sys.triple.l1Cone := fun j ↦ by
    rw [← abs_of_nonneg (sub_nonneg.mpr j.2)]; exact (s₀ - j.1).2
  have hs₀_mem : s₀.1 ∈ sys.triple.l1Cone := by
    rw [← abs_of_nonneg (hglb.1 hs₀)]; exact s₀.2
  have hconv := sys.extL1ConeOp_orderContinuous_below hdir_sub hmem_sub hlub_sub hs₀_mem
  have hconv_sub : IsLUB (Set.range fun j : J ↦ sys.extL1Op (s₀ - j.1.1)) (sys.extL1Op s₀) := by
    refine ⟨?_, fun w' hw' ↦ ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact sys.isLatticeHom_extL1Op.monotone (sub_le_self _ (hglb.1 j.1.2))
    · change (sys.extL1Op s₀).1 ≤ w'.1
      rw [sys.coe_extL1Op_of_nonneg (hglb.1 hs₀)]
      refine hconv.2 ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [← sys.coe_extL1Op_of_nonneg (sub_nonneg.mpr j.2)]
      exact hw' ⟨j, rfl⟩
  have hle_s₀ : sys.extL1Op s₀ ≤ sys.extL1Op s₀ - w := by
    refine hconv_sub.2 ?_
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [map_sub]
    exact sub_le_sub_left (hw ⟨j.1.1, j.1.2, rfl⟩) _
  have hw_le := add_le_add_left hle_s₀ (-sys.extL1Op s₀)
  simpa [sub_eq_add_neg] using hw_le

/-- Packaged extended conditional expectation preserving system
`(↥sys.triple.l1Space, sys.triple.extCondExp, sys.extL1Op, sys.triple.l1Unit)`
(Theorem `\label{Ext}` of `arXiv:2312.12454`). -/
@[expose] noncomputable def CondExpPreservingSystem.extL1System {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    CondExpPreservingSystem ↥sys.triple.l1Space sys.triple.l1Unit sys.triple.extCondExp where
  triple := sys.triple.conditionalRieszTriple_extCondExp
  op := sys.extL1Op
  isLatticeHom_op := sys.isLatticeHom_extL1Op
  isOrderContinuous_op := sys.isOrderContinuous_extL1Op
  op_unit := sys.extL1Op_l1Unit
  comp_op := sys.extCondExp_extL1Op

/-- The underlying operator of `sys.extL1System` is `sys.extL1Op`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.extL1System_op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.extL1System.op = sys.extL1Op := rfl

/-- Uniqueness of the `L^1(T)` extension (Theorem `\label{Ext}` of `arXiv:2312.12454`):
any order-continuous Riesz homomorphism `S' : ↥sys.triple.l1Space →ₗ[ℝ] ↥sys.triple.l1Space`
satisfying `S' (sys.triple.l1Embed x) = sys.triple.l1Embed (sys.op x)` for all `x : E` equals
`sys.extL1Op`. -/
theorem CondExpPreservingSystem.extL1Op_unique {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    (S' : ↥sys.triple.l1Space →ₗ[ℝ] ↥sys.triple.l1Space)
    (hS'_riesz : IsLatticeHom S')
    (hS'_oc : IsOrderContinuous S')
    (hS'_ext : ∀ x : E, S' (sys.triple.l1Embed x) = sys.triple.l1Embed (sys.op x)) :
    S' = sys.extL1Op := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have hnonneg : ∀ f : ↥sys.triple.l1Space, 0 ≤ f → S' f = sys.extL1Op f := by
    intro f hf
    have hf0 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ f.1 := hf
    let I := {x : E | 0 ≤ x ∧ univEmbed e x ≤ f.1}
    have hneI : Nonempty I := ⟨⟨0, le_rfl, by simpa only [map_zero] using hf0⟩⟩
    let z : I → ↥sys.triple.l1Space := fun i ↦ sys.triple.l1Embed i.1
    have hz_dir : DirectedOn (· ≤ ·) (Set.range z) :=
      directedOn_range_lowerSet_map sys.triple.nonneg_unit f.1 _
        sys.triple.isLatticeHom_l1Embed.monotone
    have hz_lub : IsLUB (Set.range z) f := by
      refine ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ i.2.2, fun w hw ↦ ?_⟩
      change f.1 ≤ w.1
      refine (isLUB_univEmbed_lowerSet_elem hf0).2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hw ⟨⟨x, hx⟩, rfl⟩
    have hlub1 : IsLUB (Set.range fun i : I ↦ S' (z i)) (S' f) :=
      isLUB_image_of_directedOn_of_isOrderContinuous hS'_oc hS'_riesz.monotone hz_dir hz_lub
    have hlub2 : IsLUB (Set.range fun i : I ↦ sys.extL1Op (z i)) (sys.extL1Op f) :=
      isLUB_image_of_directedOn_of_isOrderContinuous
        sys.isOrderContinuous_extL1Op sys.isLatticeHom_extL1Op.monotone hz_dir hz_lub
    have hfun_eq : (fun i : I ↦ S' (z i)) = (fun i : I ↦ sys.extL1Op (z i)) := by
      funext i
      dsimp only [z]
      rw [hS'_ext i.1, sys.extL1Op_l1Embed i.1]
    exact (hfun_eq ▸ hlub1).unique hlub2
  ext f
  rw [← posPart_sub_negPart f, map_sub, map_sub,
    hnonneg f⁺ (posPart_nonneg f), hnonneg f⁻ (negPart_nonneg f)]

end L1OperatorExtension

end Papers.arxiv_2312_12454
