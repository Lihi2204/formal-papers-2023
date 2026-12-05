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

public import Papers.arxiv_2312_12454.ExtensionL1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Order Helpers and the Maximal Ergodic Lemma

This module provides shared Dedekind-completeness, order-continuity, and band-projection
lemmas together with the **Maximal Ergodic Lemma** for conditional expectation preserving systems
`(E, T, S, e)` (`arXiv:2312.12454`, Section 4) under standard Lean axioms:

1. **Order and band-projection helpers**: supremum/infimum preservation under order-continuous
   lattice homomorphisms and principal band projections onto fragments of the weak order unit.
2. **Partial sums and maximal partial sums (`partialSum`, `maxPartialSum`)**:
   `M_N = ⋁_{1 ≤ k ≤ N} ∑_{j < k} S^j h`.
3. **Maximal Ergodic Lemma (`CondExpPreservingSystem.maximal_ergodic_lemma`)**:
   `0 ≤ T (principalBandProj (maxPartialSum sys.op h N hN)⁺ h)`, and its `compOf` consequence
   `CondExpPreservingSystem.maximal_ergodic_compOf_le`.

## Main declarations

* `isLUB_latticeSup_of_bdd`, `isGLB_latticeInf_of_bdd`
* `isLUB_image_of_directedOn_of_isOrderContinuous`
* `isLUB_image_of_isLatticeHom_of_isOrderContinuous`,
  `isGLB_image_of_isLatticeHom_of_isOrderContinuous`
* `partialSum`, `maxPartialSum`
* `CondExpPreservingSystem.maximal_ergodic_lemma`,
  `CondExpPreservingSystem.maximal_ergodic_compOf_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_12454

open VectorLattice

/-! ### Order and Band-Projection Helpers -/

section LatticeHelpers

/-- A nonempty bounded-above subset `S` in a Dedekind complete poset has least upper bound
`latticeSup S`. -/
lemma isLUB_latticeSup_of_bdd {X : Type*} [PartialOrder X] [Zero X]
    [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB S (latticeSup S) :=
  isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)

/-- A nonempty bounded-below subset `S` in a Dedekind complete lattice group has greatest lower
bound `latticeInf S`. -/
lemma isGLB_latticeInf_of_bdd {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [IsDedekindComplete X]
    {S : Set X} (hne : S.Nonempty) (hbdd : BddBelow S) :
    IsGLB S (latticeInf S) :=
  isGLB_latticeInf (IsDedekindComplete.exists_isGLB hne hbdd)

/-- The range of a monotone function from a directed preorder is upward directed. -/
lemma directedOn_range_of_monotone {ι X : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Preorder X] {f : ι → X} (hf : Monotone f) :
    DirectedOn (· ≤ ·) (Set.range f) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  exact ⟨f k, ⟨k, rfl⟩, hf hik, hf hjk⟩

/-- An order-continuous monotone map preserves least upper bounds of upward-directed indexed
families. -/
lemma isLUB_image_of_directedOn_of_isOrderContinuous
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
    refine ⟨by rintro _ ⟨d, rfl⟩; exact sub_nonneg.mpr (hlub.1 d.2), fun v hv ↦ ?_⟩
    have hy_le : y ≤ y - v := hlub.2 (by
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

private lemma principalBandProj_eq_zero_of_disjoint
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {p y : X} (h : Disjoint p y) :
    principalBandProj p y = 0 := by
  let _ : IsArchimedeanLatticeGroup X := ‹IsDedekindComplete X›.isArchimedeanLatticeGroup
  rw [principalBandProj_def, bandProj_eq_zero_iff]
  intro z hz
  rw [principalBand_eq_doubleDisjointComplement] at hz
  have hy : y ∈ disjointComplement ({p} : Set X) := by
    rintro _ rfl
    exact h.symm
  exact (hz y hy).symm

private lemma principalBandProj_eq_self_of_mem_principalBand
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {p y : X} (hy : y ∈ principalBand p) :
    principalBandProj p y = y := by
  rw [principalBandProj_def, bandProj_eq_self_iff]
  exact hy

/-- Principal band projection onto `x⁺` maps `x` to `x⁺`. -/
lemma principalBandProj_posPart_self
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X] (x : X) :
    principalBandProj (x⁺) x = x⁺ := by
  conv_lhs => arg 2; rw [← posPart_sub_negPart x]
  rw [map_sub, principalBandProj_eq_self_of_mem_principalBand (mem_principalBand_self _),
    principalBandProj_eq_zero_of_disjoint (disjoint_posPart_negPart x), sub_zero]

/-- If a fragment `q` of `e` is disjoint from `compOf e y` (`0 ≤ y`), then
`principalBandProj q y = 0`. -/
lemma principalBandProj_eq_zero_of_disjoint_compOf
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e q y : X} (he : 0 ≤ e) (hq : IsFragment q e) (hy : 0 ≤ y)
    (hdisj : Disjoint q (compOf e y)) :
    principalBandProj q y = 0 := by
  have hq0 : 0 ≤ q := (hq.nonneg_of_nonneg he).1
  have hqe : q ≤ e := (hq.nonneg_of_nonneg he).2
  have hlub := isLUB_inf_nsmul_compOf he hy
  have h1y_le : e ⊓ y ≤ compOf e y := by
    simpa only [one_nsmul] using hlub.1 ⟨1, rfl⟩
  have hqy_le : q ⊓ y ≤ q ⊓ compOf e y :=
    le_inf inf_le_left ((inf_le_inf_right y hqe).trans h1y_le)
  have hqy0 : q ⊓ y = 0 :=
    le_antisymm (hqy_le.trans_eq ((disjoint_iff_of_nonneg hq0 (compOf_nonneg he y)).mp hdisj))
      (le_inf hq0 hy)
  exact principalBandProj_eq_zero_of_disjoint ((disjoint_iff_of_nonneg hq0 hy).mpr hqy0)

/-- Right infimum `(· ⊓ c)` preserves greatest lower bounds of nonempty sets in a
`SemilatticeInf`. -/
lemma isGLB_image_inf_right {X : Type*} [SemilatticeInf X] {S : Set X} {a : X}
    (hne : S.Nonempty) (hglb : IsGLB S a) (c : X) :
    IsGLB ((· ⊓ c) '' S) (a ⊓ c) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact inf_le_inf_right c (hglb.1 hs)
  · obtain ⟨s₀, hs₀⟩ := hne
    have hwc : w ≤ c := (hw ⟨s₀, hs₀, rfl⟩).trans inf_le_right
    have hwa : w ≤ a := hglb.2 fun s hs ↦ (hw ⟨s, hs, rfl⟩).trans inf_le_left
    exact le_inf hwa hwc

/-- A vector lattice homomorphism preserves nonempty finite suprema. -/
lemma latticeHom_finset_sup' {X Y : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [Module ℝ Y]
    {φ : X →ₗ[ℝ] Y} (hφ : IsLatticeHom φ) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (z : ι → X) :
    φ (s.sup' hs z) = s.sup' hs (fun i ↦ φ (z i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, hφ.map_sup, ih, Finset.sup'_cons hs]

/-- An order-continuous vector lattice homomorphism preserves countable suprema. -/
lemma isLUB_image_of_isLatticeHom_of_isOrderContinuous
    {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {φ : X →ₗ[ℝ] Y} (hφ : IsLatticeHom φ) (hoc : IsOrderContinuous φ)
    {z : ℕ → X} {y : X} (hlub : IsLUB (Set.range z) y) :
    IsLUB (Set.range fun k ↦ φ (z k)) (φ y) := by
  let w : ℕ → X := fun K ↦ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one z
  have hw_mono : Monotone w := fun M N hMN ↦
    Finset.sup'_mono z (Finset.range_mono (Nat.add_le_add_right hMN 1)) _
  have hw_lub : IsLUB (Set.range w) y := by
    refine ⟨?_, fun b hb ↦ hlub.2 ?_⟩
    · rintro _ ⟨K, rfl⟩
      exact Finset.sup'_le _ _ fun k _ ↦ hlub.1 ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      have hkw : z k ≤ w k :=
        Finset.le_sup' z (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hkw.trans (hb ⟨k, rfl⟩)
  have hφw_lub : IsLUB (Set.range fun K ↦ φ (w K)) (φ y) :=
    isLUB_image_of_directedOn_of_isOrderContinuous hoc hφ.monotone
      (directedOn_range_of_monotone hw_mono) hw_lub
  refine ⟨?_, fun b hb ↦ hφw_lub.2 ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hφ.monotone (hlub.1 ⟨k, rfl⟩)
  · rintro _ ⟨K, rfl⟩
    dsimp only [w]
    rw [latticeHom_finset_sup' hφ]
    exact Finset.sup'_le _ _ fun k _ ↦ hb ⟨k, rfl⟩

/-- An order-continuous vector lattice homomorphism preserves countable infima. -/
lemma isGLB_image_of_isLatticeHom_of_isOrderContinuous
    {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {φ : X →ₗ[ℝ] Y} (hφ : IsLatticeHom φ) (hoc : IsOrderContinuous φ)
    {z : ℕ → X} {y : X} (hglb : IsGLB (Set.range z) y) :
    IsGLB (Set.range fun k ↦ φ (z k)) (φ y) := by
  have hlub_neg : IsLUB (Set.range fun k ↦ -z k) (-y) := by
    have h1 : Set.range (fun k ↦ -z k) = Neg.neg '' Set.range z := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨z k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    rw [h1]
    exact isLUB_neg_iff_isGLB.mpr hglb
  have hlub_f := isLUB_image_of_isLatticeHom_of_isOrderContinuous hφ hoc hlub_neg
  have h2 : Neg.neg '' Set.range (fun k ↦ φ (z k)) = Set.range (fun k ↦ φ (-z k)) := by
    ext w
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, map_neg φ (z k)⟩
    · rintro ⟨k, rfl⟩; exact ⟨φ (z k), ⟨k, rfl⟩, (map_neg φ (z k)).symm⟩
  have hφy : φ (-y) = -φ y := map_neg φ y
  rw [hφy] at hlub_f
  exact isLUB_neg_iff_isGLB.mp (h2.symm ▸ hlub_f)

/-- When `e` is a weak order unit, `principalBandProj (compOf e y) a = principalBandProj y a`. -/
lemma principalBandProj_compOf_eq_of_isWeakOrderUnit
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e : X} (he : IsWeakOrderUnit e) (y a : X) :
    principalBandProj (compOf e y) a = principalBandProj y a := by
  let _ : IsArchimedeanLatticeGroup X := ‹IsDedekindComplete X›.isArchimedeanLatticeGroup
  have hband_le : principalBand (compOf e y) ≤ principalBand y := by
    refine (principalBand_le_iff (isBand_principalBand y)).mpr ?_
    rw [compOf_def, principalBandProj_def]
    exact bandProj_mem (principalBand y) _ e
  have hideal : ∀ z : X, 0 ≤ z → z ∈ principalOrderIdeal e →
      principalBandProj (compOf e y) z = principalBandProj y z := by
    intro z hz0 hzI
    obtain ⟨r, hr, hzr⟩ := (mem_principalOrderIdeal_iff_of_nonneg he.nonneg).mp hzI
    rw [abs_of_nonneg hz0] at hzr
    have hPyz_mem : principalBandProj y z ∈ principalBand (compOf e y) := by
      refine (isBand_principalBand (compOf e y)).isOrderIdeal.mem_of_nonneg_of_le
        (bandProj_nonneg _ _ hz0) ?_
        ((principalBand (compOf e y)).smul_mem r (mem_principalBand_self _))
      calc principalBandProj y z
          ≤ principalBandProj y (r • e) := bandProj_mono _ _ hzr
        _ = r • principalBandProj y e := map_smul (principalBandProj y) r e
        _ = r • compOf e y := by rw [← compOf_def]
    have hsub_disj : z - principalBandProj y z ∈
        disjointComplement (principalBand (compOf e y) : Set X) := by
      intro v hv
      exact sub_bandProj_mem_disjointComplement (principalBand y) _ z v (hband_le hv)
    have hproj_sub : principalBandProj (compOf e y) (z - principalBandProj y z) = 0 := by
      rw [principalBandProj_def, bandProj_eq_zero_iff]
      intro v hv
      exact hsub_disj v hv
    rw [map_sub, sub_eq_zero] at hproj_sub
    rw [hproj_sub, principalBandProj_def,
      (bandProj_eq_self_iff
        (‹IsDedekindComplete X›.hasProjectionProperty _
          (isBand_principalBand (compOf e y)))).mpr
        hPyz_mem]
  have hnonneg : ∀ u : X, 0 ≤ u →
      principalBandProj (compOf e y) u = principalBandProj y u := by
    intro u hu0
    have hu_lub : IsLUB (Set.range fun n : ℕ ↦ u ⊓ (n • e)) u := he.isLUB_inf_nsmul hu0
    have hu_mono : Monotone (fun n : ℕ ↦ u ⊓ (n • e)) := fun m n hmn ↦
      inf_le_inf_left u (nsmul_le_nsmul_left he.nonneg hmn)
    have h1 := isLUB_image_of_directedOn_of_isOrderContinuous
      (isOrderContinuous_principalBandProj (compOf e y))
      (fun _ _ h ↦ bandProj_mono _ _ h) (directedOn_range_of_monotone hu_mono) hu_lub
    have h2 := isLUB_image_of_directedOn_of_isOrderContinuous
      (isOrderContinuous_principalBandProj y)
      (fun _ _ h ↦ bandProj_mono _ _ h) (directedOn_range_of_monotone hu_mono) hu_lub
    have hfun : (fun n : ℕ ↦ principalBandProj (compOf e y) (u ⊓ (n • e))) =
        (fun n : ℕ ↦ principalBandProj y (u ⊓ (n • e))) := by
      funext n
      refine hideal (u ⊓ (n • e)) (le_inf hu0 (nsmul_nonneg he.nonneg n)) ?_
      refine (mem_principalOrderIdeal_iff_of_nonneg he.nonneg).mpr
        ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
      rw [abs_of_nonneg (le_inf hu0 (nsmul_nonneg he.nonneg n)), Nat.cast_smul_eq_nsmul]
      exact inf_le_right
    exact (hfun ▸ h1).unique h2
  rw [← posPart_sub_negPart a, map_sub, map_sub,
    hnonneg a⁺ (posPart_nonneg a), hnonneg a⁻ (negPart_nonneg a)]

/-- Principal band projections onto a monotone family of fragments form an upward-directed set. -/
lemma directedOn_principalBandProj_of_monotone
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e : X} (he0 : 0 ≤ e) {qN : {N : ℕ // 1 ≤ N} → X}
    (hqN_frag : ∀ N, IsFragment (qN N) e) (hq_mono : Monotone qN)
    {w : X} (hw0 : 0 ≤ w) :
    DirectedOn (· ≤ ·) (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) w) := by
  rintro _ ⟨N₁, rfl⟩ _ ⟨N₂, rfl⟩
  let N₃ : {N : ℕ // 1 ≤ N} := ⟨max N₁.1 N₂.1, le_max_of_le_left N₁.2⟩
  refine ⟨principalBandProj (qN N₃) w, ⟨N₃, rfl⟩, ?_, ?_⟩
  · have hle1 : qN N₁ ≤ qN N₃ := hq_mono (show N₁ ≤ N₃ from le_max_left _ _)
    have hinf : qN N₁ ⊓ qN N₃ = qN N₁ := inf_eq_left.mpr hle1
    have hcomp := principalBandProj_inf_right he0 (hqN_frag N₁) (hqN_frag N₃) w
    rw [hinf] at hcomp
    change principalBandProj (qN N₁) w ≤ principalBandProj (qN N₃) w
    rw [← hcomp]
    exact bandProj_le _ _ (bandProj_nonneg _ _ hw0)
  · have hle2 : qN N₂ ≤ qN N₃ := hq_mono (show N₂ ≤ N₃ from le_max_right _ _)
    have hinf : qN N₂ ⊓ qN N₃ = qN N₂ := inf_eq_left.mpr hle2
    have hcomp := principalBandProj_inf_right he0 (hqN_frag N₂) (hqN_frag N₃) w
    rw [hinf] at hcomp
    change principalBandProj (qN N₂) w ≤ principalBandProj (qN N₃) w
    rw [← hcomp]
    exact bandProj_le _ _ (bandProj_nonneg _ _ hw0)

/-- If a family of fragments `qN` has supremum equal to a weak order unit `e`, then
`principalBandProj (qN N) w` has supremum `w` for every `0 ≤ w`. -/
lemma isLUB_principalBandProj_of_isLUB_unit
    {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e : X} (he0 : 0 ≤ e) (he_unit : IsWeakOrderUnit e)
    {qN : {N : ℕ // 1 ≤ N} → X} (hqN_frag : ∀ N, IsFragment (qN N) e)
    (hq_lub : IsLUB (Set.range qN) e) {w : X} (hw0 : 0 ≤ w) :
    IsLUB (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) w) w := by
  let _ : IsArchimedeanLatticeGroup X := ‹IsDedekindComplete X›.isArchimedeanLatticeGroup
  let _ : SMulPosMono ℝ X := SMulPosMono.of_pos fun x hx a b hab ↦
    smul_le_smul_of_nonneg_right hab hx.le
  have hle_w : ∀ N, principalBandProj (qN N) w ≤ w := fun N ↦ bandProj_le _ _ hw0
  have hub : IsLUB (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) w)
      (latticeSup (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) w)) :=
    isLUB_latticeSup_of_bdd (Set.range_nonempty _) ⟨w, by rintro _ ⟨N, rfl⟩; exact hle_w N⟩
  suffices h_eq :
      latticeSup (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) w) = w by
    rwa [h_eq] at hub
  refine le_antisymm (hub.2 (by rintro _ ⟨N, rfl⟩; exact hle_w N)) ?_
  have hw_lub : IsLUB (Set.range fun M : ℕ ↦ w ⊓ ((M : ℝ) • e)) w := by
    simpa only [Nat.cast_smul_eq_nsmul] using he_unit.isLUB_inf_nsmul hw0
  refine hw_lub.2 ?_
  rintro _ ⟨M, rfl⟩
  set wM := w ⊓ ((M : ℝ) • e)
  have hwM0 : 0 ≤ wM := le_inf hw0 (smul_nonneg (Nat.cast_nonneg M) he0)
  have hwM_le : wM ≤ (M : ℝ) • e := inf_le_right
  have hdiff_lub : IsLUB (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ principalBandProj (qN N) wM) wM := by
    refine ⟨by rintro _ ⟨N, rfl⟩; exact bandProj_le _ _ hwM0, fun b hb ↦ ?_⟩
    have hcomp_le : ∀ N : {N : ℕ // 1 ≤ N}, wM - b ≤ (M : ℝ) • (e - qN N) := fun N ↦ by
      set d := wM - principalBandProj (qN N) wM
      have hd0 : 0 ≤ d := sub_nonneg.mpr (bandProj_le _ _ hwM0)
      have hq0 : 0 ≤ qN N := ((hqN_frag N).nonneg_of_nonneg he0).1
      have hdisj_qd : Disjoint (qN N) d :=
        (sub_bandProj_mem_disjointComplement (principalBand (qN N)) _ wM (qN N)
          (mem_principalBand_self _)).symm
      have hinf_zero : d ⊓ ((M : ℝ) • qN N) = 0 :=
        (disjoint_iff_of_nonneg hd0 (smul_nonneg (Nat.cast_nonneg M) hq0)).mp
          (disjoint_smul_right _ hdisj_qd.symm)
      have hd_le_sum : d ≤ (M : ℝ) • qN N + (M : ℝ) • (e - qN N) := by
        calc d ≤ wM := sub_le_self _ (bandProj_nonneg _ _ hwM0)
          _ ≤ (M : ℝ) • e := hwM_le
          _ = (M : ℝ) • (qN N + (e - qN N)) := by rw [add_sub_cancel]
          _ = (M : ℝ) • qN N + (M : ℝ) • (e - qN N) := smul_add _ _ _
      have hd_le_rem : d ≤ (M : ℝ) • (e - qN N) := by
        have hrem0 : 0 ≤ (M : ℝ) • (e - qN N) :=
          smul_nonneg (Nat.cast_nonneg M)
            ((isFragment_symm_sub.mp (hqN_frag N)).nonneg_of_nonneg he0).1
        have h1 : d ⊓ ((M : ℝ) • qN N + (M : ℝ) • (e - qN N)) ≤
            (d ⊓ ((M : ℝ) • qN N)) + (M : ℝ) • (e - qN N) := by
          refine sub_le_iff_le_add.mp (le_inf ?_ ?_)
          · exact sub_le_iff_le_add.mpr (inf_le_left.trans (le_add_of_nonneg_right hrem0))
          · exact sub_le_iff_le_add.mpr inf_le_right
        rw [inf_eq_left.mpr hd_le_sum, hinf_zero, zero_add] at h1
        exact h1
      calc wM - b ≤ d := sub_le_sub_left (hb ⟨N, rfl⟩) wM
        _ ≤ (M : ℝ) • (e - qN N) := hd_le_rem
    have hglb_comp : IsGLB (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ (M : ℝ) • (e - qN N)) 0 := by
      have hglb_sub : IsGLB (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ e - qN N) 0 := by
        refine ⟨by rintro _ ⟨N, rfl⟩; exact sub_nonneg.mpr ((hqN_frag N).nonneg_of_nonneg he0).2,
          fun v hv ↦ ?_⟩
        have hq_le : e ≤ e - v := hq_lub.2 (by
          rintro _ ⟨N, rfl⟩
          exact le_sub_comm.mp (hv ⟨N, rfl⟩))
        exact sub_nonpos.mp
          ((sub_le_iff_le_add'.mpr (by simpa [sub_eq_add_neg] using hq_le)).trans_eq (sub_self e))
      have hr : Set.range (fun N : {N : ℕ // 1 ≤ N} ↦ (M : ℝ) • (e - qN N)) =
          ((M : ℝ) • ·) '' Set.range (fun N : {N : ℕ // 1 ≤ N} ↦ e - qN N) := by
        ext; simp
      rw [hr, ← smul_zero (M : ℝ)]
      exact isGLB_image_smul_of_nonneg (Nat.cast_nonneg M) (Set.range_nonempty _) hglb_sub
    exact sub_nonpos.mp (hglb_comp.2 (by rintro _ ⟨N, rfl⟩; exact hcomp_le N))
  exact hdiff_lub.2 (by
    rintro _ ⟨N, rfl⟩
    exact (bandProj_mono _ _ inf_le_left).trans (hub.1 ⟨N, rfl⟩))

end LatticeHelpers

/-! ### Maximal Ergodic Lemma -/

section MaximalErgodicLemma

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- The `k`-th partial ergodic sum `∑ j ∈ Finset.range k, (S^[j]) h`. -/
@[expose] def partialSum (S : E →ₗ[ℝ] E) (k : ℕ) (h : E) : E :=
  ∑ j ∈ Finset.range k, (S^[j]) h

omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Definitional unfolding of `partialSum`. -/
lemma partialSum_def (S : E →ₗ[ℝ] E) (k : ℕ) (h : E) :
    partialSum S k h = ∑ j ∈ Finset.range k, (S^[j]) h := rfl

omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Zero-step partial ergodic sum vanishes. -/
lemma partialSum_zero (S : E →ₗ[ℝ] E) (h : E) : partialSum S 0 h = 0 := by
  simp [partialSum_def]

omit [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Recurrence for `partialSum`: `partialSum S (k + 1) h = h + S (partialSum S k h)`. -/
lemma partialSum_succ (S : E →ₗ[ℝ] E) (k : ℕ) (h : E) :
    partialSum S (k + 1) h = h + S (partialSum S k h) := by
  simp only [partialSum_def, Finset.sum_range_succ', Function.iterate_zero, id_eq,
    Function.iterate_succ_apply', map_sum]
  rw [add_comm]

/-- The maximal partial ergodic sum `M_N = ⋁_{1 ≤ k ≤ N} partialSum S k h`. -/
@[expose] noncomputable def maxPartialSum (S : E →ₗ[ℝ] E) (h : E) (N : ℕ) (hN : 1 ≤ N) : E :=
  (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun k ↦ partialSum S k h)

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Definitional unfolding of `maxPartialSum`. -/
lemma maxPartialSum_def (S : E →ₗ[ℝ] E) (h : E) (N : ℕ) (hN : 1 ≤ N) :
    maxPartialSum S h N hN =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) (fun k ↦ partialSum S k h) := rfl

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Every partial sum with `1 ≤ k ≤ N` is bounded above by `maxPartialSum S h N hN`. -/
lemma partialSum_le_maxPartialSum (S : E →ₗ[ℝ] E) (h : E) {k N : ℕ}
    (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    partialSum S k h ≤ maxPartialSum S h N hN :=
  Finset.le_sup' (fun j ↦ partialSum S j h) (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
/-- Monotonicity of `maxPartialSum` in the horizon `N`. -/
lemma maxPartialSum_mono (S : E →ₗ[ℝ] E) (h : E) {N N' : ℕ} (hN : 1 ≤ N) (hNN' : N ≤ N') :
    maxPartialSum S h N hN ≤ maxPartialSum S h N' (hN.trans hNN') := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk' : k ∈ Finset.Icc 1 N' :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hNN'⟩
  exact Finset.le_sup' (fun j ↦ partialSum S j h) hk'

/-- **Maximal Ergodic Lemma** for a conditional expectation preserving system `(E, e, T, S)`. -/
theorem CondExpPreservingSystem.maximal_ergodic_lemma {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (h : E) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ T (principalBandProj (maxPartialSum sys.op h N hN)⁺ h) := by
  set M := maxPartialSum sys.op h N hN
  have hM_le : M ≤ h + sys.op (M⁺) := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [partialSum_succ]
    refine add_le_add_right ?_ h
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · rw [partialSum_zero, map_zero]
      exact sys.isLatticeHom_op.nonneg_of_nonneg (posPart_nonneg M)
    · have hj_mem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩
      have hj_le : partialSum sys.op j h ≤ M⁺ :=
        (Finset.le_sup' (fun i ↦ partialSum sys.op i h) hj_mem).trans (le_posPart (a := M))
      exact sys.isLatticeHom_op.monotone hj_le
  set P := principalBandProj (M⁺)
  have hPM : P M = M⁺ := principalBandProj_posPart_self M
  have hP_le : M⁺ ≤ P h + sys.op (M⁺) := by
    calc M⁺ = P M := hPM.symm
      _ ≤ P (h + sys.op (M⁺)) := bandProj_mono _ _ hM_le
      _ = P h + P (sys.op (M⁺)) := map_add P _ _
      _ ≤ P h + sys.op (M⁺) :=
        add_le_add_right (bandProj_le _ _ (sys.isLatticeHom_op.nonneg_of_nonneg (posPart_nonneg M)))
          _
  have hT_le : T (M⁺) ≤ T (P h) + T (M⁺) := by
    calc T (M⁺) ≤ T (P h + sys.op (M⁺)) := sys.triple.isStrictlyPositive.monotone hP_le
      _ = T (P h) + T (sys.op (M⁺)) := map_add T _ _
      _ = T (P h) + T (M⁺) := by rw [sys.comp_op]
  have hsub := sub_le_sub_right hT_le (T (M⁺))
  rwa [sub_self, add_sub_cancel_right] at hsub

/-- Maximal ergodic inequality for fragments: `c • T (compOf e (M_N⁺)) ≤ T f` when `0 ≤ f` and
`M_N = maxPartialSum sys.op (f - c • e) N hN`. -/
theorem CondExpPreservingSystem.maximal_ergodic_compOf_le {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : E} (hf : 0 ≤ f) (c : ℝ)
    (N : ℕ) (hN : 1 ≤ N) :
    c • T (compOf e (maxPartialSum sys.op (f - c • e) N hN)⁺) ≤ T f := by
  set M := maxPartialSum sys.op (f - c • e) N hN
  have hmel := sys.maximal_ergodic_lemma (f - c • e) N hN
  rw [map_sub, map_smul, map_sub, map_smul, ← compOf_def e (M⁺)] at hmel
  have hPf_le : T (principalBandProj (M⁺) f) ≤ T f :=
    sys.triple.isStrictlyPositive.monotone (bandProj_le _ _ hf)
  have h1 : c • T (compOf e (M⁺)) ≤ T (principalBandProj (M⁺) f) := sub_nonneg.mp hmel
  exact h1.trans hPf_le

end MaximalErgodicLemma

end Papers.arxiv_2312_12454
