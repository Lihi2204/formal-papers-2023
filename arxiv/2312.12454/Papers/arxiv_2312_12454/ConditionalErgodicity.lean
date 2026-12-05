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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_12454.Preliminaries

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Riesz-Space Characterization of Ergodicity via Conditional Expectation

This module formalizes Section 3 of Azouzi and Masmoudi (`arXiv:2312.12454`), establishing a
three-way Riesz-space characterization of ergodicity for conditional expectation preserving
systems `(E, T, S, e)` on Dedekind complete Riesz spaces under standard Lean axioms:

1. **Riesz-space ergodicity equivalence (`CondExpPreservingSystem.theorem7_ergodic_tfae`)**:
   equivalence of:
   - ergodicity of `(E, T, S, e)` (`sys.IsErgodic`),
   - the single-sided vanishing criterion `T ((e - p) · S p) = 0 → p ∈ Set.range T` for every
     fragment `p` of `e`, and
   - range membership `⋁_{n ≥ 1} S^n p ∈ Set.range T` of the orbit supremum of every fragment `p`
     of `e`,
   together with the individual equivalence corollaries
   `isErgodic_iff_forall_isFragment_map_mul_eq_zero` and
   `isErgodic_iff_forall_isFragment_latticeSup_iterate_mem_range`.
2. **Comparison with the symmetric-difference condition
   (`map_idealPosMul_sub_eq_zero_of_symmDiff`)**:
   positivity of both `T (p · (e - S p))` and `T ((e - p) · S p)` for any fragment `p` of `e`,
   showing that vanishing of their sum implies the single-sided hypothesis `T ((e - p) · S p) = 0`.
3. **Non-vacuity witnesses (`fin2SwapSystem`)**: instantiation of both fragment characterizations
   on the ergodic coordinate-swap system on `Fin 2 → ℝ`, including an explicit verification on a
   non-invariant nontrivial fragment.

## Main declarations

* `CondExpPreservingSystem.theorem7_ergodic_tfae`
* `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_map_mul_eq_zero`
* `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_latticeSup_iterate_mem_range`
* `CondExpPreservingSystem.map_idealPosMul_sub_nonneg_left`
* `CondExpPreservingSystem.map_idealPosMul_sub_nonneg_right`
* `CondExpPreservingSystem.map_idealPosMul_sub_eq_zero_of_symmDiff`
* `fin2SwapSystem_forall_isFragment_map_mul_eq_zero`
* `fin2SwapSystem_forall_isFragment_latticeSup_iterate_mem_range`
* `fin2SwapSystem_isFragment_indicator_zero`, `fin2SwapSystem_orbit_sup_indicator_zero`

## Source correspondence

* `\label{T4}` (Theorem 7, Section 3 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.theorem7_ergodic_tfae`,
  `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_map_mul_eq_zero`,
  `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_latticeSup_iterate_mem_range`.
* Remark 8(1) (Section 3 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.map_idealPosMul_sub_nonneg_left`,
  `CondExpPreservingSystem.map_idealPosMul_sub_nonneg_right`,
  `CondExpPreservingSystem.map_idealPosMul_sub_eq_zero_of_symmDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_12454

section Helpers

private theorem isFragment_of_latticeHom {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {S : E →ₗ[ℝ] E} (hS : VectorLattice.IsLatticeHom S)
    {e p : E} (hSe : S e = e) (hp : VectorLattice.IsFragment p e) :
    VectorLattice.IsFragment (S p) e := by
  rw [VectorLattice.isFragment_iff] at hp ⊢
  have hsub : e - S p = S (e - p) := by rw [map_sub, hSe]
  rw [hsub]
  exact hS.map_disjoint hp

private theorem isFragment_iterate_of_latticeHom {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {S : E →ₗ[ℝ] E} (hS : VectorLattice.IsLatticeHom S)
    {e p : E} (hSe : S e = e) (hp : VectorLattice.IsFragment p e) :
    ∀ n : ℕ, VectorLattice.IsFragment ((S^[n]) p) e
  | 0 => hp
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact isFragment_of_latticeHom hS hSe (isFragment_iterate_of_latticeHom hS hSe hp n)

private theorem idealPosMul_fragment_eq_inf {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [VectorLattice.IsDedekindComplete E]
    {e p q : E} (he : 0 ≤ e) (hp : VectorLattice.IsFragment p e)
    (hq : VectorLattice.IsFragment q e) :
    VectorLattice.idealPosMul e p q = p ⊓ q := by
  have hq0 : 0 ≤ q := (hq.nonneg_of_nonneg he).1
  rw [VectorLattice.idealPosMul_fragment_eq_principalBandProj he hp hq0,
    VectorLattice.principalBandProj_eq_inf_of_isFragment he hp hq]

private theorem iterate_succ_eq_self_of_op_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {p : E} (hp : S p = p) : ∀ n : ℕ, (S^[n + 1]) p = p
  | 0 => by simpa using hp
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_succ_eq_self_of_op_eq_self hp n, hp]

private theorem le_of_orderTendsto_le {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {y : Γ → E} {a c : E}
    (hy : VectorLattice.OrderTendsto y a) (hyc : ∀ γ : Γ, y γ ≤ c) : a ≤ c := by
  obtain ⟨S, _, _, hglb, hbound⟩ := VectorLattice.orderTendsto_iff.mp hy
  refine sub_nonpos.mp (hglb.2 fun s hs ↦ ?_)
  obtain ⟨γ₀, hγ₀⟩ := hbound s hs
  calc a - c ≤ a - y γ₀ := sub_le_sub_left (hyc γ₀) a
    _ ≤ |a - y γ₀| := le_abs_self _
    _ = |y γ₀ - a| := abs_sub_comm _ _
    _ ≤ s := hγ₀ γ₀ le_rfl

private theorem latticeHom_finset_sup' {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] {S : E →ₗ[ℝ] E} (hS : VectorLattice.IsLatticeHom S)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    S (s.sup' hs f) = s.sup' hs (fun i ↦ S (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
      rw [Finset.sup'_cons hs, hS.map_sup, ih, Finset.sup'_cons hs]

private theorem op_latticeSup_orbit_le_self {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [VectorLattice.IsDedekindComplete E]
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) {p : E}
    (hp : VectorLattice.IsFragment p e) :
    let u : ℕ → E := fun n ↦ (sys.op^[n + 1]) p
    VectorLattice.IsFragment (VectorLattice.latticeSup (Set.range u)) e ∧
      sys.op (VectorLattice.latticeSup (Set.range u)) ≤ VectorLattice.latticeSup (Set.range u) := by
  intro u
  have he : 0 ≤ e := sys.triple.nonneg_unit
  have hu_frag : ∀ n : ℕ, VectorLattice.IsFragment (u n) e :=
    fun n ↦ isFragment_iterate_of_latticeHom sys.isLatticeHom_op sys.op_unit hp (n + 1)
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨e, by rintro _ ⟨n, rfl⟩; exact ((hu_frag n).nonneg_of_nonneg he).2⟩
  have hex_lub : ∃ a : E, IsLUB (Set.range u) a :=
    VectorLattice.IsDedekindComplete.exists_isLUB (Set.range_nonempty u) hu_bdd
  set c : E := VectorLattice.latticeSup (Set.range u)
  have hc_lub : IsLUB (Set.range u) c := VectorLattice.isLUB_latticeSup hex_lub
  have hc_frag : VectorLattice.IsFragment c e :=
    VectorLattice.IsFragment.of_isLUB he (Set.range_nonempty u)
      (by rintro _ ⟨n, rfl⟩; exact hu_frag n) hc_lub
  refine ⟨hc_frag, ?_⟩
  let v : ℕ → E := fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u
  have hv_mono : Monotone v := fun M N hMN ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hMN 1)) _
  have hv_lub : IsLUB (Set.range v) c := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨N, rfl⟩
      exact Finset.sup'_le _ _ fun k _ ↦ hc_lub.1 ⟨k, rfl⟩
    · intro b hb
      refine hc_lub.2 ?_
      rintro _ ⟨k, rfl⟩
      have hkv : u k ≤ v k :=
        Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hkv.trans (hb ⟨k, rfl⟩)
  have hv_conv : VectorLattice.OrderTendsto v c :=
    VectorLattice.OrderTendsto.of_monotone_isLUB hv_mono hv_lub
  have hop_conv : VectorLattice.OrderTendsto (sys.op ∘ v) (sys.op c) :=
    sys.isOrderContinuous_op.orderTendsto hv_conv
  refine le_of_orderTendsto_le hop_conv fun N ↦ ?_
  dsimp only [Function.comp_apply, v]
  rw [latticeHom_finset_sup' sys.isLatticeHom_op]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hop_uk : sys.op (u k) = u (k + 1) := by
    dsimp only [u]
    rw [← Function.iterate_succ_apply' sys.op (k + 1) p]
  rw [hop_uk]
  exact hc_lub.1 ⟨k + 1, rfl⟩

end Helpers

/-! ### Riesz-Space Characterization of Ergodicity via Conditional Expectation -/

section ConditionalErgodicity

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [VectorLattice.IsDedekindComplete E]

/-- For a conditional expectation preserving system `(E, T, S, e)`, the following are equivalent:
1. `(E, T, S, e)` is ergodic;
2. for every fragment `p` of `e`, `T ((e - p) · S p) = 0` implies `p ∈ Set.range T`;
3. for every fragment `p` of `e`, the orbit supremum `⋁_{n ≥ 1} S^n p` belongs to
   `Set.range T`. -/
theorem CondExpPreservingSystem.theorem7_ergodic_tfae {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    List.TFAE
      [ sys.IsErgodic,
        ∀ p : E, VectorLattice.IsFragment p e →
          T (VectorLattice.idealPosMul e (e - p) (sys.op p)) = 0 → p ∈ Set.range T,
        ∀ p : E, VectorLattice.IsFragment p e →
          VectorLattice.latticeSup (Set.range fun n : ℕ ↦ (sys.op^[n + 1]) p) ∈ Set.range T ] := by
  tfae_have 1 → 2 := by
    intro herg p hp hT_zero
    let _ : DistribLattice E := AddGroup.toDistribLattice E
    have he : 0 ≤ e := sys.triple.nonneg_unit
    have hSp_frag : VectorLattice.IsFragment (sys.op p) e :=
      isFragment_of_latticeHom sys.isLatticeHom_op sys.op_unit hp
    have hsub_frag : VectorLattice.IsFragment (e - p) e :=
      VectorLattice.isFragment_symm_sub.mp hp
    have hmul_inf : VectorLattice.idealPosMul e (e - p) (sys.op p) = (e - p) ⊓ sys.op p :=
      idealPosMul_fragment_eq_inf he hsub_frag hSp_frag
    have hinf_nonneg : 0 ≤ (e - p) ⊓ sys.op p :=
      le_inf (hsub_frag.nonneg_of_nonneg he).1 (hSp_frag.nonneg_of_nonneg he).1
    have hinf_sub : (e - p) ⊓ sys.op p = 0 :=
      sys.triple.isStrictlyPositive.eq_zero_of_map_eq_zero hinf_nonneg (hmul_inf ▸ hT_zero)
    have hdecomp : e = p ⊔ (e - p) := by
      rw [← (VectorLattice.IsFragment.add_eq_sup_of_disjoint_of_nonneg he hp hsub_frag hp).1,
        add_sub_cancel]
    have hSp_le_p : sys.op p ≤ p := by
      calc sys.op p = e ⊓ sys.op p := (inf_eq_right.mpr (hSp_frag.nonneg_of_nonneg he).2).symm
        _ = (p ⊔ (e - p)) ⊓ sys.op p := congrArg (· ⊓ sys.op p) hdecomp
        _ = (p ⊓ sys.op p) ⊔ ((e - p) ⊓ sys.op p) := inf_sup_right _ _ _
        _ = (p ⊓ sys.op p) ⊔ 0 := by rw [hinf_sub]
        _ = p ⊓ sys.op p :=
          sup_eq_left.mpr (le_inf (hp.nonneg_of_nonneg he).1 (hSp_frag.nonneg_of_nonneg he).1)
        _ ≤ p := inf_le_left
    have hSp_eq_p : sys.op p = p :=
      sys.triple.isStrictlyPositive.eq_of_le_of_map_eq hSp_le_p (sys.comp_op p)
    exact ⟨p, herg p hSp_eq_p⟩
  tfae_have 2 → 3 := by
    intro hii p hp
    have he : 0 ≤ e := sys.triple.nonneg_unit
    obtain ⟨hc_frag, hSc_le⟩ := op_latticeSup_orbit_le_self sys hp
    set c : E := VectorLattice.latticeSup (Set.range fun n : ℕ ↦ (sys.op^[n + 1]) p)
    have hSc_eq : sys.op c = c :=
      sys.triple.isStrictlyPositive.eq_of_le_of_map_eq hSc_le (sys.comp_op c)
    have hsub_frag : VectorLattice.IsFragment (e - c) e :=
      VectorLattice.isFragment_symm_sub.mp hc_frag
    have hmul_zero : VectorLattice.idealPosMul e (e - c) (sys.op c) = 0 := by
      rw [hSc_eq, idealPosMul_fragment_eq_inf he hsub_frag hc_frag, inf_comm]
      exact ((VectorLattice.isFragment_iff_inf_sub_eq_zero_of_nonneg he).mp hc_frag).2.2
    have hT_zero : T (VectorLattice.idealPosMul e (e - c) (sys.op c)) = 0 := by
      rw [hmul_zero, map_zero]
    exact hii c hc_frag hT_zero
  tfae_have 3 → 1 := by
    intro hiii
    refine sys.isErgodic_iff_forall_isFragment.mpr fun p hp hSp ↦ ?_
    have hconst : (fun n : ℕ ↦ (sys.op^[n + 1]) p) = fun _ : ℕ ↦ p :=
      funext (iterate_succ_eq_self_of_op_eq_self hSp)
    have hsup_eq :
        VectorLattice.latticeSup (Set.range fun n : ℕ ↦ (sys.op^[n + 1]) p) = p := by
      rw [hconst, Set.range_const]
      exact VectorLattice.latticeSup_eq_of_isLUB isLUB_singleton
    have hpR : p ∈ LinearMap.range T := hsup_eq ▸ hiii p hp
    exact sys.triple.mem_range_self.mp hpR
  tfae_finish

/-- Ergodicity of a conditional expectation preserving system `(E, T, S, e)` is equivalent to
`T ((e - p) · S p) = 0 → p ∈ Set.range T` for every fragment `p` of `e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_isFragment_map_mul_eq_zero
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ p : E, VectorLattice.IsFragment p e →
        T (VectorLattice.idealPosMul e (e - p) (sys.op p)) = 0 → p ∈ Set.range T :=
  (sys.theorem7_ergodic_tfae).out 1 2

/-- Ergodicity of a conditional expectation preserving system `(E, T, S, e)` is equivalent to
the orbit supremum `⋁_{n ≥ 1} S^n p` belonging to `Set.range T` for every fragment `p` of `e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_isFragment_latticeSup_iterate_mem_range
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ p : E, VectorLattice.IsFragment p e →
        VectorLattice.latticeSup (Set.range fun n : ℕ ↦ (sys.op^[n + 1]) p) ∈ Set.range T :=
  (sys.theorem7_ergodic_tfae).out 1 3

/-! ### Comparison with the Symmetric-Difference Condition -/

/-- For any fragment `p` of `e`, `0 ≤ T (p · (e - S p))`. -/
theorem CondExpPreservingSystem.map_idealPosMul_sub_nonneg_left
    {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {p : E} (hp : VectorLattice.IsFragment p e) :
    0 ≤ T (VectorLattice.idealPosMul e p (e - sys.op p)) := by
  have he : 0 ≤ e := sys.triple.nonneg_unit
  have hSp_frag : VectorLattice.IsFragment (sys.op p) e :=
    isFragment_of_latticeHom sys.isLatticeHom_op sys.op_unit hp
  have hsub_Sp : VectorLattice.IsFragment (e - sys.op p) e :=
    VectorLattice.isFragment_symm_sub.mp hSp_frag
  have hprod_nonneg : 0 ≤ VectorLattice.idealPosMul e p (e - sys.op p) :=
    VectorLattice.idealPosMul_nonneg he (hp.mem_principalOrderIdeal he)
      (hsub_Sp.nonneg_of_nonneg he).1
  exact sys.triple.isStrictlyPositive.map_nonneg hprod_nonneg

/-- For any fragment `p` of `e`, `0 ≤ T ((e - p) · S p)`. -/
theorem CondExpPreservingSystem.map_idealPosMul_sub_nonneg_right
    {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {p : E} (hp : VectorLattice.IsFragment p e) :
    0 ≤ T (VectorLattice.idealPosMul e (e - p) (sys.op p)) := by
  have he : 0 ≤ e := sys.triple.nonneg_unit
  have hSp_frag : VectorLattice.IsFragment (sys.op p) e :=
    isFragment_of_latticeHom sys.isLatticeHom_op sys.op_unit hp
  have hsub_p : VectorLattice.IsFragment (e - p) e :=
    VectorLattice.isFragment_symm_sub.mp hp
  have hprod_nonneg : 0 ≤ VectorLattice.idealPosMul e (e - p) (sys.op p) :=
    VectorLattice.idealPosMul_nonneg he (hsub_p.mem_principalOrderIdeal he)
      (hSp_frag.nonneg_of_nonneg he).1
  exact sys.triple.isStrictlyPositive.map_nonneg hprod_nonneg

/-- The symmetric-difference condition `T (p · (e - S p)) + T ((e - p) · S p) = 0` for a
fragment `p` of `e` implies the single-sided condition `T ((e - p) · S p) = 0`. -/
theorem CondExpPreservingSystem.map_idealPosMul_sub_eq_zero_of_symmDiff
    {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {p : E} (hp : VectorLattice.IsFragment p e)
    (hsum : T (VectorLattice.idealPosMul e p (e - sys.op p)) +
      T (VectorLattice.idealPosMul e (e - p) (sys.op p)) = 0) :
    T (VectorLattice.idealPosMul e (e - p) (sys.op p)) = 0 := by
  have hleft : 0 ≤ T (VectorLattice.idealPosMul e p (e - sys.op p)) :=
    sys.map_idealPosMul_sub_nonneg_left hp
  have hright : 0 ≤ T (VectorLattice.idealPosMul e (e - p) (sys.op p)) :=
    sys.map_idealPosMul_sub_nonneg_right hp
  exact le_antisymm ((le_add_of_nonneg_left hleft).trans_eq hsum) hright

end ConditionalErgodicity

/-! ### Non-Vacuity Witnesses on `fin2SwapSystem` -/

section Fin2Witness

/-- Non-vacuity witness: `fin2SwapSystem` satisfies the single-sided vanishing fragment
characterization of ergodicity. -/
theorem fin2SwapSystem_forall_isFragment_map_mul_eq_zero :
    ∀ p : Fin 2 → ℝ, VectorLattice.IsFragment p (fun _ ↦ 1) →
      VectorLattice.avgFin2
        (VectorLattice.idealPosMul (fun _ ↦ 1) ((fun _ ↦ 1) - p) (fin2SwapSystem.op p)) = 0 →
      p ∈ Set.range VectorLattice.avgFin2 :=
  fin2SwapSystem.isErgodic_iff_forall_isFragment_map_mul_eq_zero.mp fin2SwapSystem_isErgodic

/-- Non-vacuity witness: `fin2SwapSystem` satisfies the orbit-supremum fragment characterization
of ergodicity. -/
theorem fin2SwapSystem_forall_isFragment_latticeSup_iterate_mem_range :
    ∀ p : Fin 2 → ℝ, VectorLattice.IsFragment p (fun _ ↦ 1) →
      VectorLattice.latticeSup (Set.range fun n : ℕ ↦ (fin2SwapSystem.op^[n + 1]) p) ∈
        Set.range VectorLattice.avgFin2 :=
  fin2SwapSystem.isErgodic_iff_forall_isFragment_latticeSup_iterate_mem_range.mp
    fin2SwapSystem_isErgodic

/-- The first-coordinate indicator `(1, 0)` is a fragment of `(1, 1)` in `Fin 2 → ℝ`. -/
theorem fin2SwapSystem_isFragment_indicator_zero :
    VectorLattice.IsFragment (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) (fun _ ↦ 1) := by
  rw [VectorLattice.isFragment_iff, VectorLattice.disjoint_iff]
  funext i
  fin_cases i <;> simp

/-- Concrete non-vacuity witness: the orbit supremum of the non-invariant fragment `(1, 0)` under
`fin2SwapSystem` belongs to `Set.range VectorLattice.avgFin2`. -/
theorem fin2SwapSystem_orbit_sup_indicator_zero :
    VectorLattice.latticeSup
        (Set.range fun n : ℕ ↦
          (fin2SwapSystem.op^[n + 1]) (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) ∈
      Set.range VectorLattice.avgFin2 :=
  fin2SwapSystem_forall_isFragment_latticeSup_iterate_mem_range
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    fin2SwapSystem_isFragment_indicator_zero

end Fin2Witness

end Papers.arxiv_2312_12454
