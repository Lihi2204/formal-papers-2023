module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v1), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08328.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Real

/-!
# Retracts are Closed ($\mathrm{RC}$)

This module formalizes the mathematical content on retract-closed ($\mathrm{RC}$) topological
spaces from Steven Clontz, *Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v1`), proved under
standard Lean axioms:

1. Characterization of subset retracts (`TopologicalSpace.IsSubsetRetract`) and retract-closed
   spaces (`TopologicalSpace.IsRCSpace`), together with direct proofs of
   $T_2 \Rightarrow \mathrm{RC} \Rightarrow T_1$ via disjoint neighborhood preimages and singleton
   retractions.
2. Marshall Williams's space `SpaceS192` ($[0, \infty) \cup \{\infty_1, \infty_2\}$): basic open
   neighborhoods of $\infty_1$ and $\infty_2$, connectedness, failure of $\mathrm{US}$ via
   $a_n = n + 1/2$, closure stability on $[0, \infty)$, unboundedness of $A \setminus 2\mathbb{Z}$
   at a limit point $\infty_1$, ray containment $[x_0, \infty) \subseteq A$ for unbounded connected
   retracts, and `IsRCSpace SpaceS192`.
3. Failure of $\mathrm{RC}$ for uncountable cocountable spaces (`CocountableSpace α` and
   `SpaceS17`) via Clontz's pair-partition retraction.
4. Every compact $\mathrm{KC}$-space is $\mathrm{RC}$, the square of a non-$T_2$ space is not
   $\mathrm{RC}$ (yielding an alternative proof that the square of a compact non-$T_2$ space is
   not $\mathrm{KC}$), `SpaceS31` (`OnePoint ℚ × OnePoint ℚ`) is weakly Hausdorff but not
   $\mathrm{RC}$, and Clontz's open question
   `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture`.

## Main declarations

- `Papers.arxiv_2312_08328.isSubsetRetract_iff_exists_retraction`,
  `Papers.arxiv_2312_08328.isRCSpace_iff_forall_retract_isClosed`.
- `Papers.arxiv_2312_08328.isRCSpace_of_t2Space`,
  `Papers.arxiv_2312_08328.t1Space_of_isRCSpace`,
  `Papers.arxiv_2312_08328.t2Space_imp_isRCSpace_and_isRCSpace_imp_t1Space`.
- `Papers.arxiv_2312_08328.SpaceS192.basicNhds1`,
  `Papers.arxiv_2312_08328.SpaceS192.basicNhds2`,
  `Papers.arxiv_2312_08328.SpaceS192.instConnectedSpace`,
  `Papers.arxiv_2312_08328.SpaceS192.not_usSpace`,
  `Papers.arxiv_2312_08328.SpaceS192.instIsRCSpace`,
  `Papers.arxiv_2312_08328.SpaceS192.isRCSpace_and_not_usSpace`.
- `Papers.arxiv_2312_08328.CocountableSpace.not_isRCSpace`,
  `Papers.arxiv_2312_08328.SpaceS17.not_isRCSpace`,
  `Papers.arxiv_2312_08328.SpaceS17.k1Hausdorff_and_not_isRCSpace`.
- `Papers.arxiv_2312_08328.isRCSpace_of_compact_kcSpace`,
  `Papers.arxiv_2312_08328.not_isRCSpace_prod_self_of_not_t2Space`,
  `Papers.arxiv_2312_08328.not_kcSpace_prod_self_of_compact_not_t2Space`,
  `Papers.arxiv_2312_08328.SpaceS31.weakHausdorff_and_not_isRCSpace`,
  `Papers.arxiv_2312_08328.exists_compact_rc_not_kc_question_iff`,
  `Papers.arxiv_2312_08328.not_exists_compact_rc_not_kc_question_iff`.

## Source correspondence

- `content.tex:478-487`: `isSubsetRetract_iff_exists_retraction`,
  `isRCSpace_iff_forall_retract_isClosed`.
- `content.tex:492-510`: `isRCSpace_of_t2Space`, `t1Space_of_isRCSpace`,
  `t2Space_imp_isRCSpace_and_isRCSpace_imp_t1Space`.
- `content.tex:531-562` (S192): `SpaceS192.basicNhds1`, `SpaceS192.basicNhds2`,
  `SpaceS192.isOpen_basicNhds1`, `SpaceS192.isOpen_basicNhds2`, `SpaceS192.instConnectedSpace`,
  `SpaceS192.halfSeq`, `SpaceS192.tendsto_halfSeq_infty1`, `SpaceS192.tendsto_halfSeq_infty2`,
  `SpaceS192.not_usSpace`, `SpaceS192.closure_inter_range_real_of_isSubsetRetract`,
  `SpaceS192.unbounded_diff_even_of_accPt_infty1`,
  `SpaceS192.exists_ray_subset_of_isSubsetRetract_of_unbounded`, `SpaceS192.instIsRCSpace`,
  `SpaceS192.isRCSpace_and_not_usSpace`.
- `content.tex:567-578` (S17): `CocountableSpace.not_isRCSpace`, `SpaceS17.not_isRCSpace`,
  `SpaceS17.k1Hausdorff_and_not_isRCSpace`.
- `content.tex:583-589`: `isRCSpace_of_compact_kcSpace`.
- `content.tex:593-603`: `isSubsetRetract_diagonal`, `not_isRCSpace_prod_self_of_not_t2Space`,
  `not_kcSpace_prod_self_of_compact_not_t2Space`.
- `content.tex:605-609` (S31): `SpaceS31.weakHausdorffSpace`, `SpaceS31.not_isRCSpace`,
  `SpaceS31.weakHausdorff_and_not_isRCSpace`.
- `content.tex:613-616`: `exists_compact_rc_not_kc_question_iff`,
  `not_exists_compact_rc_not_kc_question_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Cardinal Filter Set TopologicalSpace Topology

/-! ### 1. Retracts, $\mathrm{RC}$-Spaces, and $T_2 \Rightarrow \mathrm{RC} \Rightarrow T_1$ -/

/-- A subset $R$ of a topological space $X$ is a retract of $X$ if and only if there exists a
continuous map $f : X \to R$ fixing every point of $R$. -/
theorem isSubsetRetract_iff_exists_retraction {X : Type*} [TopologicalSpace X] (R : Set X) :
    IsSubsetRetract R ↔ ∃ f : C(X, R), ∀ r : R, f r = r :=
  isSubsetRetract_iff

/-- A topological space $X$ is retract-closed ($\mathrm{RC}$) if and only if every retract
subspace $R \subseteq X$ is closed. -/
theorem isRCSpace_iff_forall_retract_isClosed (X : Type*) [TopologicalSpace X] :
    IsRCSpace X ↔ ∀ R : Set X, IsSubsetRetract R → IsClosed R :=
  isRCSpace_iff X

/-- Every Hausdorff ($T_2$) space is retract-closed ($\mathrm{RC}$): for $x \in X \setminus R$,
separating $x$ and $f(x) \neq x$ by disjoint open sets $U, V$ yields an open neighborhood
$W = U \cap f^{-1}(V)$ of $x$ disjoint from $R$. -/
theorem isRCSpace_of_t2Space {X : Type*} [TopologicalSpace X] [T2Space X] : IsRCSpace X where
  isClosed_of_isSubsetRetract R hR := by
    obtain ⟨f, hf⟩ := isSubsetRetract_iff.mp hR
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hxR
    have hfx_ne : x ≠ (f x).1 := fun heq ↦ hxR (heq ▸ (f x).2)
    obtain ⟨U, V, hUo, hVo, hxU, hfxV, hdisj⟩ := t2_separation hfx_ne
    let W : Set X := U ∩ (fun y ↦ (f y).1) ⁻¹' V
    refine ⟨W, ?_, hUo.inter (hVo.preimage (continuous_subtype_val.comp f.continuous)), hxU, hfxV⟩
    intro r hrW hrR
    have hfr : (f r).1 = r := congrArg Subtype.val (hf ⟨r, hrR⟩)
    exact Set.disjoint_left.mp hdisj hrW.1 (hfr ▸ hrW.2)

/-- Every retract-closed ($\mathrm{RC}$) space is $T_1$, since every singleton $\{x\}$ is a
retract via the constant map $X \to \{x\}$. -/
theorem t1Space_of_isRCSpace {X : Type*} [TopologicalSpace X] [IsRCSpace X] : T1Space X where
  t1 x := IsRCSpace.isClosed_of_isSubsetRetract <|
    isSubsetRetract_iff.mpr ⟨⟨fun _ ↦ ⟨x, rfl⟩, continuous_const⟩, fun r ↦ Subtype.ext r.2.symm⟩

/-- Separation hierarchy $T_2 \Rightarrow \mathrm{RC} \Rightarrow T_1$. -/
theorem t2Space_imp_isRCSpace_and_isRCSpace_imp_t1Space (X : Type*) [TopologicalSpace X] :
    (T2Space X → IsRCSpace X) ∧ (IsRCSpace X → T1Space X) :=
  ⟨fun _ ↦ isRCSpace_of_t2Space, fun _ ↦ t1Space_of_isRCSpace⟩

/-! ### 2. Marshall Williams's Space `SpaceS192` ($[0, \infty) \cup \{\infty_1, \infty_2\}$) -/

/-- Basic open neighborhood $\{\infty_1\} \cup ((a, \infty) \setminus 2\mathbb{Z})$ of `infty1`
in `SpaceS192`. -/
def SpaceS192.basicNhds1 (a : ℝ) : Set SpaceS192 :=
  {SpaceS192.infty1} ∪ {p | ∃ x : Set.Ici (0 : ℝ),
    p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ)}

/-- Unapplied definitional equality for `SpaceS192.basicNhds1`. -/
theorem SpaceS192.basicNhds1_def :
    SpaceS192.basicNhds1 = fun a : ℝ ↦
      {SpaceS192.infty1} ∪ {p | ∃ x : Set.Ici (0 : ℝ),
        p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ)} := by
  funext a
  rfl

/-- Membership characterization for `SpaceS192.basicNhds1`. -/
@[simp, grind =]
theorem SpaceS192.mem_basicNhds1_iff {a : ℝ} {p : SpaceS192} :
    p ∈ SpaceS192.basicNhds1 a ↔
      p = SpaceS192.infty1 ∨
        ∃ x : Set.Ici (0 : ℝ), p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) := by
  rfl

/-- Basic open neighborhood $\{\infty_2\} \cup ((a, \infty) \setminus (2\mathbb{Z} + 1))$ of
`infty2` in `SpaceS192`. -/
def SpaceS192.basicNhds2 (a : ℝ) : Set SpaceS192 :=
  {SpaceS192.infty2} ∪ {p | ∃ x : Set.Ici (0 : ℝ),
    p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) + 1}

/-- Unapplied definitional equality for `SpaceS192.basicNhds2`. -/
theorem SpaceS192.basicNhds2_def :
    SpaceS192.basicNhds2 = fun a : ℝ ↦
      {SpaceS192.infty2} ∪ {p | ∃ x : Set.Ici (0 : ℝ),
        p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) + 1} := by
  funext a
  rfl

/-- Membership characterization for `SpaceS192.basicNhds2`. -/
@[simp, grind =]
theorem SpaceS192.mem_basicNhds2_iff {a : ℝ} {p : SpaceS192} :
    p ∈ SpaceS192.basicNhds2 a ↔
      p = SpaceS192.infty2 ∨
        ∃ x : Set.Ici (0 : ℝ),
          p = SpaceS192.real x ∧ a < x.1 ∧ ∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) + 1 := by
  rfl

private lemma isOpen_compl_two_mul_int_add (c : ℝ) :
    IsOpen {y : ℝ | ∀ k : ℤ, y ≠ 2 * (k : ℝ) + c} := by
  have heq : {y : ℝ | ∀ k : ℤ, y ≠ 2 * (k : ℝ) + c} =
      ⋃ k : ℤ, Set.Ioo (2 * (k : ℝ) + c) (2 * (k : ℝ) + c + 2) := by
    ext y
    simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · intro hy
      let k : ℤ := ⌊(y - c) / 2⌋
      have hle : (k : ℝ) ≤ (y - c) / 2 := Int.floor_le ((y - c) / 2)
      have hlt : (y - c) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one ((y - c) / 2)
      exact ⟨k, lt_of_le_of_ne (by linarith) (hy k).symm, by linarith⟩
    · rintro ⟨k, hk₁, hk₂⟩ m rfl
      have h1 : (2 * k : ℤ) < 2 * m := by exact_mod_cast (by linarith : 2 * (k : ℝ) < 2 * (m : ℝ))
      have h2 : (2 * m : ℤ) < 2 * k + 2 := by
        exact_mod_cast (by linarith : 2 * (m : ℝ) < 2 * (k : ℝ) + 2)
      omega
  exact heq ▸ isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- Every basic set `SpaceS192.basicNhds1 a` is an open neighborhood of `SpaceS192.infty1`. -/
theorem SpaceS192.isOpen_basicNhds1 (a : ℝ) : IsOpen (SpaceS192.basicNhds1 a) := by
  rw [SpaceS192.isOpen_iff]
  refine ⟨?_, fun _ ↦ ⟨max a 0, le_max_right a 0, fun x hx hpar ↦ ?_⟩, fun h2 ↦ ?_⟩
  · have hpre : SpaceS192.real ⁻¹' SpaceS192.basicNhds1 a =
        Subtype.val ⁻¹' (Set.Ioi a ∩ {y : ℝ | ∀ k : ℤ, y ≠ 2 * (k : ℝ) + 0}) := by
      ext x
      simp [SpaceS192.real_injective.eq_iff]
    exact hpre ▸
      (isOpen_Ioi.inter (isOpen_compl_two_mul_int_add 0)).preimage continuous_subtype_val
  · exact SpaceS192.mem_basicNhds1_iff.mpr
      (Or.inr ⟨x, rfl, lt_of_le_of_lt (le_max_left a 0) hx, hpar⟩)
  · simp at h2

/-- Every basic set `SpaceS192.basicNhds2 a` is an open neighborhood of `SpaceS192.infty2`. -/
theorem SpaceS192.isOpen_basicNhds2 (a : ℝ) : IsOpen (SpaceS192.basicNhds2 a) := by
  rw [SpaceS192.isOpen_iff]
  refine ⟨?_, fun h1 ↦ ?_, fun _ ↦ ⟨max a 0, le_max_right a 0, fun x hx hpar ↦ ?_⟩⟩
  · have hpre : SpaceS192.real ⁻¹' SpaceS192.basicNhds2 a =
        Subtype.val ⁻¹' (Set.Ioi a ∩ {y : ℝ | ∀ k : ℤ, y ≠ 2 * (k : ℝ) + 1}) := by
      ext x
      simp [SpaceS192.real_injective.eq_iff]
    exact hpre ▸
      (isOpen_Ioi.inter (isOpen_compl_two_mul_int_add 1)).preimage continuous_subtype_val
  · simp at h1
  · exact SpaceS192.mem_basicNhds2_iff.mpr
      (Or.inr ⟨x, rfl, lt_of_le_of_lt (le_max_left a 0) hx, hpar⟩)

/-- The inclusion `SpaceS192.real : [0, ∞) → SpaceS192` is continuous. -/
theorem SpaceS192.continuous_real : Continuous SpaceS192.real :=
  continuous_def.mpr fun _ hU ↦ (SpaceS192.isOpen_iff.mp hU).1

/-- The inclusion `SpaceS192.real : [0, ∞) → SpaceS192` is an open map. -/
theorem SpaceS192.isOpenMap_real : IsOpenMap SpaceS192.real := by
  intro V hV
  rw [SpaceS192.isOpen_iff, Set.preimage_image_eq V SpaceS192.real_injective]
  refine ⟨hV, ?_, ?_⟩
  · rintro ⟨_, _, h⟩; cases h
  · rintro ⟨_, _, h⟩; cases h

/-- The inclusion `SpaceS192.real : [0, ∞) → SpaceS192` is an open embedding. -/
theorem SpaceS192.isOpenEmbedding_real : IsOpenEmbedding SpaceS192.real :=
  .of_continuous_injective_isOpenMap SpaceS192.continuous_real SpaceS192.real_injective
    SpaceS192.isOpenMap_real

private lemma odd_nat_ne_even_int (n : ℕ) (k : ℤ) : 2 * (n : ℝ) + 1 ≠ 2 * (k : ℝ) := by
  intro h
  have hint : ((2 * (n : ℤ) + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective hint
  omega

private lemma even_nat_ne_odd_int (n : ℕ) (k : ℤ) : 2 * (n : ℝ) ≠ 2 * (k : ℝ) + 1 := by
  intro h
  have hint : ((2 * (n : ℤ) : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective hint
  omega

/-- Marshall Williams's space `SpaceS192` is connected, since the Euclidean ray $[0, \infty)$ is
connected and dense in `SpaceS192`. -/
instance SpaceS192.instConnectedSpace : ConnectedSpace SpaceS192 := by
  have : PreconnectedSpace (Set.Ici (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  have hdense : DenseRange SpaceS192.real := by
    intro p
    rw [mem_closure_iff]
    intro U hUo hpU
    rcases p with x | _ | _
    · exact ⟨SpaceS192.real x, hpU, ⟨x, rfl⟩⟩
    · obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.1 hpU
      let n : ℕ := ⌈a⌉₊
      let x : Set.Ici (0 : ℝ) := ⟨2 * (n : ℝ) + 1, Set.mem_Ici.mpr (by positivity)⟩
      have hax : a < x.1 := by
        have := Nat.le_ceil a
        have := Nat.cast_nonneg (α := ℝ) n
        change a < 2 * (n : ℝ) + 1
        linarith
      exact ⟨SpaceS192.real x, hsub x hax (odd_nat_ne_even_int n), ⟨x, rfl⟩⟩
    · obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.2 hpU
      let n : ℕ := ⌈a⌉₊ + 1
      let x : Set.Ici (0 : ℝ) := ⟨2 * (n : ℝ), Set.mem_Ici.mpr (by positivity)⟩
      have hax : a < x.1 := by
        have := Nat.le_ceil a
        have := Nat.cast_nonneg (α := ℝ) ⌈a⌉₊
        change a < 2 * (((⌈a⌉₊ + 1 : ℕ) : ℝ))
        push_cast
        linarith
      exact ⟨SpaceS192.real x, hsub x hax (even_nat_ne_odd_int n), ⟨x, rfl⟩⟩
  have hpre : PreconnectedSpace SpaceS192 := hdense.preconnectedSpace SpaceS192.continuous_real
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨SpaceS192.infty1⟩ }

/-- The sequence $a_n = n + 1/2$ in `SpaceS192`, which converges to both `infty1` and `infty2`. -/
noncomputable def SpaceS192.halfSeq (n : ℕ) : SpaceS192 :=
  SpaceS192.real ⟨(n : ℝ) + 1 / 2, Set.mem_Ici.mpr (by positivity)⟩

/-- Unapplied definitional equality for `SpaceS192.halfSeq`. -/
theorem SpaceS192.halfSeq_def :
    SpaceS192.halfSeq =
      fun n : ℕ ↦ SpaceS192.real ⟨(n : ℝ) + 1 / 2, Set.mem_Ici.mpr (by positivity)⟩ := by
  funext n
  rfl

/-- Pointwise evaluation of `SpaceS192.halfSeq`. -/
@[simp, grind =]
theorem SpaceS192.halfSeq_apply (n : ℕ) :
    SpaceS192.halfSeq n = SpaceS192.real ⟨(n : ℝ) + 1 / 2, Set.mem_Ici.mpr (by positivity)⟩ := by
  rfl

private lemma half_add_nat_ne_int (n : ℕ) (m : ℤ) : (n : ℝ) + 1 / 2 ≠ (m : ℝ) := by
  intro h
  have hint : ((2 * (n : ℤ) + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective hint
  omega

/-- The sequence $a_n = n + 1/2$ converges to `SpaceS192.infty1`. -/
theorem SpaceS192.tendsto_halfSeq_infty1 :
    Tendsto SpaceS192.halfSeq atTop (𝓝 SpaceS192.infty1) := by
  rw [tendsto_nhds]
  intro U hUo h1U
  obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.1 h1U
  refine Filter.eventually_atTop.mpr ⟨⌈a⌉₊, fun n hn ↦ ?_⟩
  have hle : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hn)
  rw [SpaceS192.halfSeq_apply]
  refine hsub _ (by change a < (n : ℝ) + 1 / 2; linarith) fun k hk ↦ ?_
  exact half_add_nat_ne_int n (2 * k) (by push_cast; exact hk)

/-- The sequence $a_n = n + 1/2$ converges to `SpaceS192.infty2`. -/
theorem SpaceS192.tendsto_halfSeq_infty2 :
    Tendsto SpaceS192.halfSeq atTop (𝓝 SpaceS192.infty2) := by
  rw [tendsto_nhds]
  intro U hUo h2U
  obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.2 h2U
  refine Filter.eventually_atTop.mpr ⟨⌈a⌉₊, fun n hn ↦ ?_⟩
  have hle : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hn)
  rw [SpaceS192.halfSeq_apply]
  refine hsub _ (by change a < (n : ℝ) + 1 / 2; linarith) fun k hk ↦ ?_
  exact half_add_nat_ne_int n (2 * k + 1) (by push_cast; exact hk)

/-- `SpaceS192` is not a $\mathrm{US}$-space, since $a_n = n + 1/2$ converges to both `infty1`
and `infty2`. -/
theorem SpaceS192.not_usSpace : ¬ USSpace SpaceS192 := fun _ ↦ by
  have heq := USSpace.eq_of_tendsto SpaceS192.tendsto_halfSeq_infty1
    SpaceS192.tendsto_halfSeq_infty2
  cases heq

/-- `SpaceS192` is not a $\mathrm{KC}$-space, since $\mathrm{KC} \Rightarrow \mathrm{US}$. -/
theorem SpaceS192.not_kcSpace : ¬ KCSpace SpaceS192 :=
  fun _ ↦ SpaceS192.not_usSpace inferInstance

/-- `SpaceS192` is not Hausdorff ($T_2$), since $T_2 \Rightarrow \mathrm{KC}$. -/
theorem SpaceS192.not_t2Space : ¬ T2Space SpaceS192 :=
  fun _ ↦ SpaceS192.not_kcSpace inferInstance

private lemma real_hausdorff_separated (x : Set.Ici (0 : ℝ)) {y : SpaceS192}
    (hne : SpaceS192.real x ≠ y) :
    ∃ U V : Set SpaceS192, IsOpen U ∧ IsOpen V ∧ SpaceS192.real x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  let Ult : Set SpaceS192 := SpaceS192.real '' {w : Set.Ici (0 : ℝ) | w.1 < x.1 + 1}
  have hUlt : IsOpen Ult :=
    SpaceS192.isOpenMap_real _ (isOpen_Iio.preimage continuous_subtype_val)
  rcases y with z | _ | _
  · obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hzV₀, hdisj⟩ :=
      t2_separation (fun h : x = z ↦ hne (congrArg SpaceS192.real h))
    refine ⟨SpaceS192.real '' U₀, SpaceS192.real '' V₀,
      SpaceS192.isOpenMap_real U₀ hU₀, SpaceS192.isOpenMap_real V₀ hV₀,
      ⟨x, hxU₀, rfl⟩, ⟨z, hzV₀, rfl⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    exact Set.disjoint_left.mp hdisj hw₁ (SpaceS192.real_injective heq ▸ hw₂)
  · refine ⟨Ult, SpaceS192.basicNhds1 (x.1 + 1), hUlt, SpaceS192.isOpen_basicNhds1 _,
      ⟨x, by change x.1 < x.1 + 1; linarith, rfl⟩,
      SpaceS192.mem_basicNhds1_iff.mpr (Or.inl rfl), Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hV
    rcases SpaceS192.mem_basicNhds1_iff.mp hV with h | ⟨w', heq, hw', _⟩
    · cases h
    · have hw_lt : w.1 < x.1 + 1 := hw
      rw [SpaceS192.real_injective heq] at hw_lt
      linarith
  · refine ⟨Ult, SpaceS192.basicNhds2 (x.1 + 1), hUlt, SpaceS192.isOpen_basicNhds2 _,
      ⟨x, by change x.1 < x.1 + 1; linarith, rfl⟩,
      SpaceS192.mem_basicNhds2_iff.mpr (Or.inl rfl), Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hV
    rcases SpaceS192.mem_basicNhds2_iff.mp hV with h | ⟨w', heq, hw', _⟩
    · cases h
    · have hw_lt : w.1 < x.1 + 1 := hw
      rw [SpaceS192.real_injective heq] at hw_lt
      linarith

/-- For every retract $A$ of `SpaceS192`,
$\mathrm{cl}(A) \cap [0, \infty) = A \cap [0, \infty)$. -/
theorem SpaceS192.closure_inter_range_real_of_isSubsetRetract {A : Set SpaceS192}
    (hA : IsSubsetRetract A) :
    closure A ∩ Set.range SpaceS192.real = A ∩ Set.range SpaceS192.real := by
  obtain ⟨r, hr⟩ := isSubsetRetract_iff.mp hA
  refine Set.Subset.antisymm ?_ (Set.inter_subset_inter_left _ subset_closure)
  rintro _ ⟨hcl, x, rfl⟩
  refine ⟨?_, x, rfl⟩
  by_contra hxA
  have hne : SpaceS192.real x ≠ (r (SpaceS192.real x)).1 :=
    fun heq ↦ hxA (heq ▸ (r (SpaceS192.real x)).2)
  obtain ⟨U, V, hUo, hVo, hxU, hrV, hdisj⟩ := real_hausdorff_separated x hne
  let W : Set SpaceS192 := U ∩ (fun z ↦ (r z).1) ⁻¹' V
  have hWo : IsOpen W := hUo.inter (hVo.preimage (continuous_subtype_val.comp r.continuous))
  obtain ⟨z, hzW, hzA⟩ := mem_closure_iff.mp hcl W hWo ⟨hxU, hrV⟩
  have hrz : (r z).1 = z := congrArg Subtype.val (hr ⟨z, hzA⟩)
  exact Set.disjoint_left.mp hdisj hzW.1 (hrz ▸ hzW.2)

/-- If `SpaceS192.infty1` is a limit point (`AccPt`) of $A \subseteq \mathrm{SpaceS192}$, then
$A \setminus 2\mathbb{Z}$ is unbounded above in $[0, \infty)$. -/
theorem SpaceS192.unbounded_diff_even_of_accPt_infty1 {A : Set SpaceS192}
    (hacc : AccPt SpaceS192.infty1 (𝓟 A)) (M : ℝ) :
    ∃ x : Set.Ici (0 : ℝ), M < x.1 ∧ (∀ k : ℤ, x.1 ≠ 2 * (k : ℝ)) ∧ SpaceS192.real x ∈ A := by
  have hnhds : SpaceS192.basicNhds1 M ∈ 𝓝 SpaceS192.infty1 :=
    (SpaceS192.isOpen_basicNhds1 M).mem_nhds (SpaceS192.mem_basicNhds1_iff.mpr (Or.inl rfl))
  obtain ⟨z, ⟨hzV, hzA⟩, hzne⟩ := accPt_iff_nhds.mp hacc _ hnhds
  rcases SpaceS192.mem_basicNhds1_iff.mp hzV with rfl | ⟨x, rfl, hMx, hpar⟩
  · exact False.elim (hzne rfl)
  · exact ⟨x, hMx, hpar, hzA⟩

/-- Every retract $A$ of `SpaceS192` whose intersection with $[0, \infty)$ is unbounded above
contains an entire ray $[x_0, \infty)$ in $[0, \infty)$. -/
theorem SpaceS192.exists_ray_subset_of_isSubsetRetract_of_unbounded {A : Set SpaceS192}
    (hA : IsSubsetRetract A)
    (hunb : ∀ M : ℝ, ∃ x : Set.Ici (0 : ℝ), M < x.1 ∧ SpaceS192.real x ∈ A) :
    ∃ x₀ : Set.Ici (0 : ℝ), ∀ x : Set.Ici (0 : ℝ), x₀ ≤ x → SpaceS192.real x ∈ A := by
  obtain ⟨r, hr⟩ := isSubsetRetract_iff.mp hA
  have hA_range : A = Set.range (fun z : SpaceS192 ↦ (r z).1) := by
    ext z
    exact ⟨fun hz ↦ ⟨z, congrArg Subtype.val (hr ⟨z, hz⟩)⟩, fun ⟨w, hw⟩ ↦ hw ▸ (r w).2⟩
  have hA_preconn : IsPreconnected A :=
    hA_range ▸ isPreconnected_range (continuous_subtype_val.comp r.continuous)
  obtain ⟨x₀, _, hx₀A⟩ := hunb 0
  refine ⟨x₀, fun b hxb ↦ ?_⟩
  by_contra hbA
  have hlt : x₀.1 < b.1 := lt_of_le_of_ne hxb fun h ↦ hbA (Subtype.ext h ▸ hx₀A)
  let U₁ : Set SpaceS192 := SpaceS192.real '' {w : Set.Ici (0 : ℝ) | w.1 < b.1}
  let U₂ : Set SpaceS192 :=
    {SpaceS192.infty1, SpaceS192.infty2} ∪ SpaceS192.real '' {w : Set.Ici (0 : ℝ) | b.1 < w.1}
  have hU₁ : IsOpen U₁ :=
    SpaceS192.isOpenMap_real _ (isOpen_Iio.preimage continuous_subtype_val)
  have hU₂ : IsOpen U₂ := by
    rw [SpaceS192.isOpen_iff]
    refine ⟨?_, fun _ ↦ ⟨b.1, b.2, fun w hw _ ↦ Or.inr ⟨w, hw, rfl⟩⟩,
      fun _ ↦ ⟨b.1, b.2, fun w hw _ ↦ Or.inr ⟨w, hw, rfl⟩⟩⟩
    have hpre : SpaceS192.real ⁻¹' U₂ = {w : Set.Ici (0 : ℝ) | b.1 < w.1} := by
      ext w
      simp [U₂, SpaceS192.real_injective.eq_iff]
    exact hpre ▸ isOpen_Ioi.preimage continuous_subtype_val
  have hcov : A ⊆ U₁ ∪ U₂ := by
    rintro (w | _ | _) hzA
    · rcases lt_or_gt_of_ne (fun h : w.1 = b.1 ↦ hbA (Subtype.ext h ▸ hzA)) with hlt' | hgt'
      · exact Or.inl ⟨w, hlt', rfl⟩
      · exact Or.inr (Or.inr ⟨w, hgt', rfl⟩)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inr (Or.inl (Or.inr rfl))
  obtain ⟨c, hbc, hcA⟩ := hunb b.1
  obtain ⟨_, _, ⟨w, hw₁, rfl⟩, hz₂⟩ := hA_preconn U₁ U₂ hU₁ hU₂ hcov
    ⟨SpaceS192.real x₀, hx₀A, ⟨x₀, hlt, rfl⟩⟩ ⟨SpaceS192.real c, hcA, Or.inr ⟨c, hbc, rfl⟩⟩
  rcases hz₂ with hinf | ⟨w', hw₂, heq⟩
  · simp at hinf
  · have hw_lt : w.1 < b.1 := hw₁
    have hw'_gt : b.1 < w'.1 := hw₂
    rw [← SpaceS192.real_injective heq] at hw_lt
    linarith

private lemma not_tendsto_real_of_unbounded {v : ℕ → Set.Ici (0 : ℝ)}
    (hv : ∀ M : ℝ, ∀ᶠ n in atTop, M ≤ (v n).1) (y : Set.Ici (0 : ℝ)) :
    ¬ Tendsto (fun n ↦ SpaceS192.real (v n)) atTop (𝓝 (SpaceS192.real y)) := by
  intro htend
  let U : Set SpaceS192 := SpaceS192.real '' {w : Set.Ici (0 : ℝ) | w.1 < y.1 + 1}
  have hUo : IsOpen U := SpaceS192.isOpenMap_real _ (isOpen_Iio.preimage continuous_subtype_val)
  have hevU : ∀ᶠ n in atTop, SpaceS192.real (v n) ∈ U :=
    (tendsto_nhds.mp htend) U hUo ⟨y, by change y.1 < y.1 + 1; linarith, rfl⟩
  obtain ⟨n, ⟨w, hw, heq⟩, hge⟩ := (hevU.and (hv (y.1 + 1))).exists
  have hw_lt : w.1 < y.1 + 1 := hw
  rw [SpaceS192.real_injective heq] at hw_lt
  linarith

private noncomputable def oddSeqIci (n : ℕ) : Set.Ici (0 : ℝ) :=
  ⟨2 * (n : ℝ) + 1, Set.mem_Ici.mpr (by positivity)⟩

private noncomputable def evenSeqIci (n : ℕ) : Set.Ici (0 : ℝ) :=
  ⟨2 * (n : ℝ), Set.mem_Ici.mpr (by positivity)⟩

private lemma eq_infty1_of_tendsto_oddSeq {q : SpaceS192}
    (hq : Tendsto (fun n ↦ SpaceS192.real (oddSeqIci n)) atTop (𝓝 q)) :
    q = SpaceS192.infty1 := by
  rcases q with y | _ | _
  · refine False.elim (not_tendsto_real_of_unbounded (fun M ↦ ?_) y hq)
    refine Filter.eventually_atTop.mpr ⟨⌈M⌉₊, fun n hn ↦ ?_⟩
    have := (Nat.le_ceil M).trans (Nat.cast_le.mpr hn)
    have := Nat.cast_nonneg (α := ℝ) n
    change M ≤ 2 * (n : ℝ) + 1
    linarith
  · rfl
  · exfalso
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      (tendsto_nhds.mp hq) (SpaceS192.basicNhds2 0) (SpaceS192.isOpen_basicNhds2 0)
        (SpaceS192.mem_basicNhds2_iff.mpr (Or.inl rfl))
    rcases SpaceS192.mem_basicNhds2_iff.mp (hN N le_rfl) with h | ⟨w, heq, _, hpar⟩
    · cases h
    · have hw : w.1 = 2 * (N : ℝ) + 1 := congrArg Subtype.val (SpaceS192.real_injective heq).symm
      exact hpar (N : ℤ) (by push_cast; exact hw)

private lemma eq_infty2_of_tendsto_evenSeq {q : SpaceS192}
    (hq : Tendsto (fun n ↦ SpaceS192.real (evenSeqIci n)) atTop (𝓝 q)) :
    q = SpaceS192.infty2 := by
  rcases q with y | _ | _
  · refine False.elim (not_tendsto_real_of_unbounded (fun M ↦ ?_) y hq)
    refine Filter.eventually_atTop.mpr ⟨⌈M⌉₊, fun n hn ↦ ?_⟩
    have := (Nat.le_ceil M).trans (Nat.cast_le.mpr hn)
    have := Nat.cast_nonneg (α := ℝ) n
    change M ≤ 2 * (n : ℝ)
    linarith
  · exfalso
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      (tendsto_nhds.mp hq) (SpaceS192.basicNhds1 0) (SpaceS192.isOpen_basicNhds1 0)
        (SpaceS192.mem_basicNhds1_iff.mpr (Or.inl rfl))
    rcases SpaceS192.mem_basicNhds1_iff.mp (hN N le_rfl) with h | ⟨w, heq, _, hpar⟩
    · cases h
    · have hw : w.1 = 2 * (N : ℝ) := congrArg Subtype.val (SpaceS192.real_injective heq).symm
      exact hpar (N : ℤ) (by push_cast; exact hw)
  · rfl

/-- Marshall Williams's space `SpaceS192` is retract-closed (`IsRCSpace`). -/
instance SpaceS192.instIsRCSpace : IsRCSpace SpaceS192 where
  isClosed_of_isSubsetRetract A hA := by
    obtain ⟨r, hr⟩ := isSubsetRetract_iff.mp hA
    let g : SpaceS192 → SpaceS192 := fun z ↦ (r z).1
    have hg_cont : Continuous g := continuous_subtype_val.comp r.continuous
    refine isClosed_of_closure_subset fun p hp ↦ ?_
    rcases p with x | _ | _
    · have hx : SpaceS192.real x ∈ closure A ∩ Set.range SpaceS192.real := ⟨hp, x, rfl⟩
      rw [SpaceS192.closure_inter_range_real_of_isSubsetRetract hA] at hx
      exact hx.1
    · by_cases h1A : SpaceS192.infty1 ∈ A
      · exact h1A
      · have hacc : AccPt SpaceS192.infty1 (𝓟 A) := by
          rw [accPt_iff_nhds]
          intro U hU
          obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
          obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hp V hVo h1V
          exact ⟨z, ⟨hVU hzV, hzA⟩, fun heq ↦ h1A (heq ▸ hzA)⟩
        have hunb : ∀ M : ℝ, ∃ x : Set.Ici (0 : ℝ), M < x.1 ∧ SpaceS192.real x ∈ A := fun M ↦ by
          obtain ⟨x, hMx, _, hxA⟩ := SpaceS192.unbounded_diff_even_of_accPt_infty1 hacc M
          exact ⟨x, hMx, hxA⟩
        obtain ⟨x₀, hray⟩ := SpaceS192.exists_ray_subset_of_isSubsetRetract_of_unbounded hA hunb
        have htend : Tendsto (fun n ↦ SpaceS192.real (oddSeqIci n))
            atTop (𝓝 SpaceS192.infty1) := by
          rw [tendsto_nhds]
          intro U hUo h1U
          obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.1 h1U
          refine Filter.eventually_atTop.mpr ⟨⌈a⌉₊, fun n hn ↦ ?_⟩
          have := (Nat.le_ceil a).trans (Nat.cast_le.mpr hn)
          have := Nat.cast_nonneg (α := ℝ) n
          exact hsub _ (by change a < 2 * (n : ℝ) + 1; linarith) (odd_nat_ne_even_int n)
        have hev : (fun n ↦ g (SpaceS192.real (oddSeqIci n))) =ᶠ[atTop]
            fun n ↦ SpaceS192.real (oddSeqIci n) := by
          refine Filter.eventually_atTop.mpr ⟨⌈x₀.1⌉₊, fun n hn ↦ ?_⟩
          have := (Nat.le_ceil x₀.1).trans (Nat.cast_le.mpr hn)
          have := Nat.cast_nonneg (α := ℝ) n
          exact congrArg Subtype.val
            (hr ⟨_, hray _ (by change x₀.1 ≤ 2 * (n : ℝ) + 1; linarith)⟩)
        have hg_eq : g SpaceS192.infty1 = SpaceS192.infty1 :=
          eq_infty1_of_tendsto_oddSeq (((hg_cont.tendsto _).comp htend).congr' hev)
        exact hg_eq ▸ (r SpaceS192.infty1).2
    · by_cases h2A : SpaceS192.infty2 ∈ A
      · exact h2A
      · have hunb : ∀ M : ℝ, ∃ x : Set.Ici (0 : ℝ), M < x.1 ∧ SpaceS192.real x ∈ A := fun M ↦ by
          obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hp (SpaceS192.basicNhds2 M)
            (SpaceS192.isOpen_basicNhds2 M) (SpaceS192.mem_basicNhds2_iff.mpr (Or.inl rfl))
          rcases SpaceS192.mem_basicNhds2_iff.mp hzV with rfl | ⟨x, rfl, hMx, _⟩
          · exact False.elim (h2A hzA)
          · exact ⟨x, hMx, hzA⟩
        obtain ⟨x₀, hray⟩ := SpaceS192.exists_ray_subset_of_isSubsetRetract_of_unbounded hA hunb
        have htend : Tendsto (fun n ↦ SpaceS192.real (evenSeqIci n))
            atTop (𝓝 SpaceS192.infty2) := by
          rw [tendsto_nhds]
          intro U hUo h2U
          obtain ⟨a, _, hsub⟩ := (SpaceS192.isOpen_iff.mp hUo).2.2 h2U
          refine Filter.eventually_atTop.mpr ⟨⌈a⌉₊ + 1, fun n hn ↦ ?_⟩
          have h1 := Nat.le_ceil a
          have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have := Nat.cast_nonneg (α := ℝ) n
          push_cast at h2
          exact hsub _ (by change a < 2 * (n : ℝ); linarith) (even_nat_ne_odd_int n)
        have hev : (fun n ↦ g (SpaceS192.real (evenSeqIci n))) =ᶠ[atTop]
            fun n ↦ SpaceS192.real (evenSeqIci n) := by
          refine Filter.eventually_atTop.mpr ⟨⌈x₀.1⌉₊, fun n hn ↦ ?_⟩
          have := (Nat.le_ceil x₀.1).trans (Nat.cast_le.mpr hn)
          have := Nat.cast_nonneg (α := ℝ) n
          exact congrArg Subtype.val
            (hr ⟨_, hray _ (by change x₀.1 ≤ 2 * (n : ℝ); linarith)⟩)
        have hg_eq : g SpaceS192.infty2 = SpaceS192.infty2 :=
          eq_infty2_of_tendsto_evenSeq (((hg_cont.tendsto _).comp htend).congr' hev)
        exact hg_eq ▸ (r SpaceS192.infty2).2

/-- Summary of Marshall Williams's space `SpaceS192`: it is connected and $\mathrm{RC}$, yet fails
to be $\mathrm{US}$ (and hence fails to be $\mathrm{KC}$). -/
theorem SpaceS192.isRCSpace_and_not_usSpace :
    ConnectedSpace SpaceS192 ∧ IsRCSpace SpaceS192 ∧ ¬ USSpace SpaceS192 ∧ ¬ KCSpace SpaceS192 :=
  ⟨inferInstance, inferInstance, SpaceS192.not_usSpace, SpaceS192.not_kcSpace⟩

/-! ### 3. Cocountable Spaces and Counterexample S17 -/

/-- The cocountable topology on an uncountable type $\alpha$ is not retract-closed
($\mathrm{RC}$): partitioning the space into disjoint pairs (`CocountableSpace α ≃ α × Bool`) and
collapsing each pair to its `false` member yields a continuous retraction onto an uncountable
proper subset. -/
theorem CocountableSpace.not_isRCSpace (α : Type*) [Uncountable α] :
    ¬ IsRCSpace (CocountableSpace α) := by
  classical
  have hcard : #(α × Bool) = #α := by
    rw [Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_uzero, Cardinal.lift_ofNat]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk α)
      ((by norm_num : (2 : Cardinal) ≤ ℵ₀).trans (Cardinal.aleph0_le_mk α)) (by norm_num)
  obtain ⟨e₀⟩ := Cardinal.eq.mp hcard
  let e : CocountableSpace α ≃ α × Bool :=
    (WithTopology.equiv α (cocountableTopology α)).trans e₀.symm
  let R : Set (CocountableSpace α) := Set.range fun a : α ↦ e.symm (a, false)
  let fFun : CocountableSpace α → ↥R := fun x ↦ ⟨e.symm ((e x).1, false), ⟨(e x).1, rfl⟩⟩
  have hf_cont : Continuous fFun := by
    rw [continuous_def]
    intro W hW
    rw [CocountableSpace.isOpen_iff]
    by_cases hemp : fFun ⁻¹' W = ∅
    · exact Or.inl hemp
    · right
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hW
      have hU_ne : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(fFun x₀).1, hx₀⟩
      have hUc_cnt : Uᶜ.Countable := (CocountableSpace.isOpen_iff.mp hUo).resolve_left hU_ne
      have : Countable ↥Uᶜ := hUc_cnt.to_subtype
      let g : ↥Uᶜ × Bool → CocountableSpace α := fun ⟨u, b⟩ ↦ e.symm ((e u.1).1, b)
      refine (Set.countable_range g).mono fun x hx ↦ ?_
      have hyU : e.symm ((e x).1, false) ∈ Uᶜ := hx
      refine ⟨(⟨e.symm ((e x).1, false), hyU⟩, (e x).2), ?_⟩
      dsimp only [g]
      rw [e.apply_symm_apply]
      exact e.symm_apply_apply x
  have hR_ret : IsSubsetRetract R := by
    refine isSubsetRetract_iff.mpr ⟨⟨fFun, hf_cont⟩, ?_⟩
    rintro ⟨_, a, rfl⟩
    refine Subtype.ext ?_
    change e.symm ((e (e.symm (a, false))).1, false) = e.symm (a, false)
    rw [e.apply_symm_apply]
  intro _
  rcases CocountableSpace.isClosed_iff.mp (IsRCSpace.isClosed_of_isSubsetRetract hR_ret) with
    huniv | hcnt
  · obtain ⟨a₀⟩ : Nonempty α := inferInstance
    obtain ⟨a, ha⟩ : e.symm (a₀, true) ∈ R := huniv.symm ▸ Set.mem_univ _
    cases congrArg Prod.snd (e.symm.injective ha)
  · have hinj : Function.Injective (fun a : α ↦ e.symm (a, false)) :=
      fun _ _ h ↦ congrArg Prod.fst (e.symm.injective h)
    have hpre : (fun a : α ↦ e.symm (a, false)) ⁻¹' R = Set.univ :=
      Set.eq_univ_of_forall fun a ↦ ⟨a, rfl⟩
    exact Set.not_countable_univ (hpre ▸ hcnt.preimage hinj)

/-- Counterexample S17 (`CocountableSpace ℝ`) is not retract-closed (`¬ IsRCSpace SpaceS17`). -/
theorem SpaceS17.not_isRCSpace : ¬ IsRCSpace SpaceS17 :=
  CocountableSpace.not_isRCSpace ℝ

/-- Counterexample S17 (`CocountableSpace ℝ`) is $k_1$-Hausdorff (`K1HausdorffSpace`), not $T_2$,
and not $\mathrm{RC}$. -/
theorem SpaceS17.k1Hausdorff_and_not_isRCSpace :
    K1HausdorffSpace SpaceS17 ∧ ¬ T2Space SpaceS17 ∧ ¬ IsRCSpace SpaceS17 :=
  ⟨inferInstance, not_t2Space_withTopology_cocountableTopology ℝ, SpaceS17.not_isRCSpace⟩

/-! ### 4. Compact $\mathrm{KC}$-Spaces, Non-$T_2$ Squares, S31, and the Open Question -/

/-- Every compact $\mathrm{KC}$-space is retract-closed ($\mathrm{RC}$), since every retract of a
compact space is compact and hence closed. -/
theorem isRCSpace_of_compact_kcSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [KCSpace X] : IsRCSpace X where
  isClosed_of_isSubsetRetract R hR := by
    obtain ⟨f, hf⟩ := isSubsetRetract_iff.mp hR
    have hR_eq : R = Set.range (fun x : X ↦ (f x).1) := by
      ext x
      exact ⟨fun hx ↦ ⟨x, congrArg Subtype.val (hf ⟨x, hx⟩)⟩, fun ⟨y, hy⟩ ↦ hy ▸ (f y).2⟩
    exact KCSpace.isClosed_of_isCompact
      (hR_eq ▸ isCompact_range (continuous_subtype_val.comp f.continuous))

/-- For any topological space $X$, the diagonal $\Delta_X \subseteq X \times X$ is a subset
retract via the continuous map $(x, y) \mapsto (x, x)$. -/
theorem isSubsetRetract_diagonal (X : Type*) [TopologicalSpace X] :
    IsSubsetRetract (Set.diagonal X) :=
  isSubsetRetract_iff.mpr
    ⟨⟨fun p ↦ ⟨(p.1, p.1), rfl⟩, (continuous_fst.prodMk continuous_fst).subtype_mk _⟩,
      fun d ↦ Subtype.ext (Prod.ext rfl d.2)⟩

/-- The square $X \times X$ of any non-$T_2$ space $X$ is not retract-closed ($\mathrm{RC}$),
since the diagonal is a retract of $X \times X$ that is not closed. -/
theorem not_isRCSpace_prod_self_of_not_t2Space {X : Type*} [TopologicalSpace X]
    (h : ¬ T2Space X) : ¬ IsRCSpace (X × X) := fun _ ↦
  h (t2_iff_isClosed_diagonal.mpr
    (IsRCSpace.isClosed_of_isSubsetRetract (isSubsetRetract_diagonal X)))

/-- Alternative proof that the square of any compact non-$T_2$ space is not $\mathrm{KC}$, deduced
by combining `isRCSpace_of_compact_kcSpace` with `not_isRCSpace_prod_self_of_not_t2Space`. -/
theorem not_kcSpace_prod_self_of_compact_not_t2Space {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (h : ¬ T2Space X) : ¬ KCSpace (X × X) := fun _ ↦
  not_isRCSpace_prod_self_of_not_t2Space h isRCSpace_of_compact_kcSpace

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) is weakly Hausdorff (`WeakHausdorffSpace`). -/
theorem SpaceS31.weakHausdorffSpace : WeakHausdorffSpace SpaceS31 :=
  inferInstance

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) is not retract-closed (`¬ IsRCSpace`), since
`OnePoint ℚ` is not Hausdorff. -/
theorem SpaceS31.not_isRCSpace : ¬ IsRCSpace SpaceS31 :=
  not_isRCSpace_prod_self_of_not_t2Space OnePoint.not_t2Space_rat

/-- Counterexample S31 (`OnePoint ℚ × OnePoint ℚ`) is compact and weakly Hausdorff, yet fails to
be $\mathrm{RC}$. -/
theorem SpaceS31.weakHausdorff_and_not_isRCSpace :
    WeakHausdorffSpace SpaceS31 ∧ ¬ IsRCSpace SpaceS31 :=
  ⟨SpaceS31.weakHausdorffSpace, SpaceS31.not_isRCSpace⟩

/-- Clontz's open question on whether there exists a compact $\mathrm{RC}$-space that is not
$\mathrm{KC}$, expressed via `TopologicalSpace.ExistsCompactRCSpaceNotKCSpaceConjecture`. -/
theorem exists_compact_rc_not_kc_question_iff.{u} :
    ExistsCompactRCSpaceNotKCSpaceConjecture.{u} ↔
      ∃ (X : Type u) (t : TopologicalSpace X),
        @CompactSpace X t ∧ @IsRCSpace X t ∧ ¬ @KCSpace X t :=
  existsCompactRCSpaceNotKCSpaceConjecture_iff

/-- Equivalence of the negative answer to Clontz's open question with the coincidence of
$\mathrm{RC}$ and $\mathrm{KC}$ on all compact spaces in `Type u`. -/
theorem not_exists_compact_rc_not_kc_question_iff.{u} :
    ¬ ExistsCompactRCSpaceNotKCSpaceConjecture.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X], IsRCSpace X ↔ KCSpace X :=
  not_existsCompactRCSpaceNotKCSpaceConjecture_iff

end Papers.arxiv_2312_08328
