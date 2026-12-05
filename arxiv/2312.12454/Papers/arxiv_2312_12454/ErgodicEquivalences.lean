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

public import Papers.arxiv_2312_12454.ErgodicityL1
public import Papers.arxiv_2312_12454.LpIsometry
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Six-Way Ergodicity Equivalence in Dedekind Complete Riesz Spaces

This module formalizes the six-way characterization of ergodicity in Section 5 (Theorem 12) of
Azouzi and Masmoudi (`arXiv:2312.12454`) for a conditional expectation preserving system
`(E, T, S, e)` under standard Lean axioms:

1. **Six-way equivalence (`CondExpPreservingSystem.theorem12_ergodic_tfae`)**:
   equivalence of:
   - `(i)` ergodicity of `(E, T, S, e)` (`sys.IsErgodic`);
   - `(ii)` order convergence `T̂(f · Ŝ_n g) → T̂(f) · T̂(g)` in `L^1(T)` for all
     `f ∈ L^\infty(T)` and `g ∈ L^1(T)`;
   - `(iii)` order convergence `T(f · S_n g) → T(f) · T(g)` in `E` for all `f, g ∈ E_e`;
   - `(iv)` order convergence `T(p · S_n q) → T(p) · T(q)` in `E` for all fragments `p, q` of `e`;
   - `(v)` diagonal order convergence `T(f · S_n f) → (T f)^2` in `E` for all `f ∈ E_e`;
   - `(vi)` diagonal order convergence `T(p · S_n p) → (T p)^2` in `E` for all fragments `p` of `e`.
2. **Pairwise equivalences**:
   `CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_extCondExp_mul`,
   `CondExpPreservingSystem.isErgodic_iff_forall_orderIdeal_orderTendsto_map_idealMul`,
   `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul`,
   `CondExpPreservingSystem.isErgodic_iff_forall_orderIdeal_orderTendsto_map_idealMul_self`, and
   `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul_self`.
3. **Non-vacuity witness (`fin2SwapSystem_orderTendsto_map_idealMul`)**: instantiation of the
   `E_e` product Cesàro convergence characterization on `fin2SwapSystem`.

## Main declarations

* `CondExpPreservingSystem.theorem12_ergodic_tfae`
* `CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_extCondExp_mul`
* `CondExpPreservingSystem.isErgodic_iff_forall_principalOrderIdeal_orderTendsto_map_idealMul`
* `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul`
* `CondExpPreservingSystem.isErgodic_iff_forall_principalOrderIdeal_orderTendsto_map_idealMul_self`
* `CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul_self`
* `fin2SwapSystem_orderTendsto_map_idealMul`

## Source correspondence

* Theorem 12 (Section 5 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.theorem12_ergodic_tfae` and its pairwise equivalence corollaries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_12454

open VectorLattice

section OrderAndIdealHelpers

private lemma orderTendsto_of_regularSublattice {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] {L : Submodule ℝ X}
    [IsVectorSublattice L] (hL : IsRegularVectorSublattice L)
    {Γ : Type*} [Preorder Γ] {x : Γ → L} {a : L} (hx : OrderTendsto x a) :
    OrderTendsto (fun γ ↦ (x γ : X)) (a : X) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨Subtype.val '' S, hne.image Subtype.val,
    hdir.mono_comp fun _ _ h ↦ h, hL.isGLB hne hglb, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hbound s hs
  exact ⟨γ₀, fun γ hγ ↦ hγ₀ γ hγ⟩

private lemma orderTendsto_shift_succ {X : Type*} [AddCommGroup X] [Lattice X]
    {u : ℕ → X} {a : X} (hu : OrderTendsto u a) :
    OrderTendsto (fun n : ℕ ↦ u (n + 1)) a := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hu
  refine ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hbound s hs
  exact ⟨n₀, fun n hn ↦ hn₀ (n + 1) (Nat.le_succ_of_le hn)⟩

private lemma orderTendsto_finset_sum {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {ι : Type*} (s : Finset ι) {f : ι → ℕ → X} {a : ι → X}
    (hf : ∀ i ∈ s, OrderTendsto (f i) (a i)) :
    OrderTendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using orderTendsto_const (0 : X)
  | @insert i s hi ih =>
    have h1 : OrderTendsto (fun n : ℕ ↦ f i n + ∑ j ∈ s, f j n) (a i + ∑ j ∈ s, a j) :=
      (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

private lemma orderTendsto_mul_left_of_nonneg_univ
    {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {c : UniversalCompletion e he} (hc0 : 0 ≤ c)
    {u : ℕ → UniversalCompletion e he} {a : UniversalCompletion e he}
    (hu : OrderTendsto u a) :
    OrderTendsto (fun n : ℕ ↦ c * u n) (c * a) := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hu
  have hS_glb : IsGLB ((c * ·) '' S) 0 := by
    have h1 := IsFAlgebra.isGLB_mul_left hglb hc0
    rwa [mul_zero] at h1
  refine ⟨(c * ·) '' S, hne.image _, hdir.mono_comp fun _ _ h ↦ mul_mono_left hc0 h, hS_glb, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨n₀, hn₀⟩ := hbound s hs
  refine ⟨n₀, fun n hn ↦ ?_⟩
  calc |c * u n - c * a|
      = c * |u n - a| := by rw [← mul_sub, VectorLattice.abs_mul, abs_of_nonneg hc0]
    _ ≤ c * s := mul_mono_left hc0 (hn₀ n hn)

private lemma orderTendsto_of_nonneg_upperBounds {M : Type*} [AddCommGroup M] [Lattice M]
    {x : ℕ → M} {a : M}
    (hne : ∃ w : M, 0 ≤ w ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, |x n - a| ≤ w)
    (hle0 : ∀ w : M,
      (∀ u : M, (0 ≤ u ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, |x n - a| ≤ u) → w ≤ u) → w ≤ 0) :
    OrderTendsto x a := by
  let S : Set M := {u : M | 0 ≤ u ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, |x n - a| ≤ u}
  refine ⟨S, hne, ?_, ⟨fun _ hu ↦ hu.1, fun w hw ↦ hle0 w fun u hu ↦ hw hu⟩, fun _ hu ↦ hu.2⟩
  rintro u₁ ⟨hu₁0, n₁, hn₁⟩ u₂ ⟨hu₂0, n₂, hn₂⟩
  refine ⟨u₁ ⊓ u₂, ⟨le_inf hu₁0 hu₂0, max n₁ n₂, fun n hn ↦ ?_⟩, inf_le_left, inf_le_right⟩
  exact le_inf (hn₁ n ((le_max_left n₁ n₂).trans hn)) (hn₂ n ((le_max_right n₁ n₂).trans hn))

private lemma orderTendsto_zero_of_regularSublattice_bdd {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] {L : Submodule ℝ X} [IsVectorSublattice L]
    [IsDedekindComplete L] (hL : IsRegularVectorSublattice L)
    {x : ℕ → L} {B : L} (hx0 : ∀ n : ℕ, 0 ≤ x n) (hxB : ∀ n : ℕ, x n ≤ B)
    (hx : OrderTendsto (fun n : ℕ ↦ (x n : X)) 0) :
    OrderTendsto x 0 := by
  obtain ⟨S, _, _, hglb, hbound⟩ := hx
  refine orderTendsto_of_nonneg_upperBounds
    ⟨B, (hx0 0).trans (hxB 0), 0, fun n _ ↦ by
      rw [sub_zero, abs_of_nonneg (hx0 n)]; exact hxB n⟩
    fun w hw ↦ hglb.2 fun s hs ↦ ?_
  obtain ⟨n₀, hn₀⟩ := hbound s hs
  let t₀ : L := latticeSup (Set.range fun k : ℕ ↦ x (n₀ + k))
  have ht₀_lub : IsLUB (Set.range fun k : ℕ ↦ x (n₀ + k)) t₀ :=
    isLUB_latticeSup_of_bdd (Set.range_nonempty _) ⟨B, by rintro _ ⟨k, rfl⟩; exact hxB _⟩
  have ht₀_mem : 0 ≤ t₀ ∧ ∃ m₀ : ℕ, ∀ n ≥ m₀, |x n - 0| ≤ t₀ := by
    refine ⟨(hx0 n₀).trans (ht₀_lub.1 ⟨0, rfl⟩), n₀, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [sub_zero, abs_of_nonneg (hx0 _)]
    exact ht₀_lub.1 ⟨k, rfl⟩
  have ht₀_le_s : (t₀ : X) ≤ s := by
    refine (hL.isLUB (Set.range_nonempty _) ht₀_lub).2 ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have h1 := hn₀ (n₀ + k) (Nat.le_add_right n₀ k)
    rwa [sub_zero, abs_of_nonneg (show (0 : X) ≤ (x (n₀ + k) : X) from hx0 _)] at h1
  exact (show (w : X) ≤ (t₀ : X) from hw t₀ ht₀_mem).trans ht₀_le_s

private lemma orderTendsto_of_univEmbed
    {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    (e : E) [IsWeakOrderUnit e]
    {x : ℕ → E} {a bnd : E} (hbnd : ∀ n : ℕ, |x n - a| ≤ bnd)
    (hx : OrderTendsto (fun n : ℕ ↦ univEmbed e (x n)) (univEmbed e a)) :
    OrderTendsto x a := by
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := hx
  let u : S → E := fun s ↦ latticeSup (Set.range fun k : ℕ ↦ |x ((hbound s.1 s.2).choose + k) - a|)
  have hu_lub : ∀ s : S,
      IsLUB (Set.range fun k : ℕ ↦ |x ((hbound s.1 s.2).choose + k) - a|) (u s) := fun s ↦
    isLUB_latticeSup_of_bdd (Set.range_nonempty _) ⟨bnd, by rintro _ ⟨k, rfl⟩; exact hbnd _⟩
  have hu_nonneg : ∀ s : S, 0 ≤ u s := fun s ↦ (abs_nonneg _).trans ((hu_lub s).1 ⟨0, rfl⟩)
  have hu_eventual : ∀ s : S, ∃ n₁ : ℕ, ∀ n ≥ n₁, |x n - a| ≤ u s := fun s ↦
    ⟨(hbound s.1 s.2).choose, fun n hn ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hu_lub s).1 ⟨k, rfl⟩⟩
  have hu_le_s : ∀ s : S, univEmbed e (u s) ≤ s.1 := by
    intro s
    set n₀ := (hbound s.1 s.2).choose
    have hn₀ := (hbound s.1 s.2).choose_spec
    let v : ℕ → E := fun N ↦
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ |x (n₀ + k) - a|)
    have hv_mono : Monotone v := fun M N hMN ↦
      Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1)) _
    have hv_lub : IsLUB (Set.range v) (u s) := by
      refine ⟨by rintro _ ⟨N, rfl⟩; exact Finset.sup'_le _ _ fun k _ ↦ (hu_lub s).1 ⟨k, rfl⟩,
        fun w hw ↦ (hu_lub s).2 ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (Finset.le_sup' (fun j ↦ |x (n₀ + j) - a|)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hw ⟨k, rfl⟩)
    refine (isLUB_image_of_directedOn_of_isOrderContinuous
      (isOrderContinuous_univEmbed e) (isLatticeHom_univEmbed e).monotone
      (directedOn_range_of_monotone hv_mono) hv_lub).2 ?_
    rintro _ ⟨N, rfl⟩
    dsimp only [v]
    rw [latticeHom_finset_sup' (isLatticeHom_univEmbed e)]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [(isLatticeHom_univEmbed e).map_abs, map_sub]
    exact hn₀ (n₀ + k) (Nat.le_add_right n₀ k)
  refine orderTendsto_of_nonneg_upperBounds ⟨u ⟨s₀, hs₀⟩, hu_nonneg _, hu_eventual _⟩ fun z hz ↦ ?_
  have hz_le0 : univEmbed e z ≤ 0 := hglb.2 fun s hs ↦
    ((isLatticeHom_univEmbed e).monotone
      (hz (u ⟨s, hs⟩) ⟨hu_nonneg ⟨s, hs⟩, hu_eventual ⟨s, hs⟩⟩)).trans (hu_le_s ⟨s, hs⟩)
  exact inf_eq_left.mp (univEmbed_injective e
    (by rw [(isLatticeHom_univEmbed e).map_inf, map_zero, inf_eq_left.mpr hz_le0]))

private lemma abs_map_le_map_abs {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E]
    {e : E} {T : E →ₗ[ℝ] E} (hT : ConditionalRieszTriple E e T) (x : E) :
    |T x| ≤ T |x| := by
  refine abs_le'.mpr ⟨hT.isStrictlyPositive.monotone (le_abs_self x), ?_⟩
  have h1 := hT.isStrictlyPositive.monotone (neg_le_abs x)
  rwa [map_neg] at h1

private lemma abs_map_le_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E]
    {e : E} {T : E →ₗ[ℝ] E} (hT : ConditionalRieszTriple E e T)
    {x : E} {c : ℝ} (hx : |x| ≤ c • e) :
    |T x| ≤ c • e :=
  (abs_map_le_map_abs hT x).trans
    ((hT.isStrictlyPositive.monotone hx).trans_eq (by rw [map_smul, hT.map_unit]))

private lemma map_mem_principalOrderIdeal {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {e : E} {T : E →ₗ[ℝ] E} (hT : ConditionalRieszTriple E e T)
    {x : E} (hx : x ∈ principalOrderIdeal e) :
    T x ∈ principalOrderIdeal e := by
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hx
  exact (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mpr ⟨r, hr0, abs_map_le_smul hT hr⟩

private lemma op_mem_principalOrderIdeal {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    {x : E} (hx : x ∈ principalOrderIdeal e) :
    sys.op x ∈ principalOrderIdeal e := by
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg sys.triple.nonneg_unit).mp hx
  exact (mem_principalOrderIdeal_iff_of_nonneg sys.triple.nonneg_unit).mpr ⟨r, hr0,
    (sys.isLatticeHom_op.map_abs x).symm.trans_le
      ((sys.isLatticeHom_op.monotone hr).trans_eq (by rw [map_smul, sys.op_unit]))⟩

private lemma iterate_op_mem_principalOrderIdeal {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    {x : E} (hx : x ∈ principalOrderIdeal e) :
    ∀ k : ℕ, (sys.op^[k]) x ∈ principalOrderIdeal e
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact op_mem_principalOrderIdeal sys (iterate_op_mem_principalOrderIdeal sys hx k)

private lemma cesaroMean_op_mem_principalOrderIdeal {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    (n : ℕ) {x : E} (hx : x ∈ principalOrderIdeal e) :
    cesaroMean sys.op n x ∈ principalOrderIdeal e := by
  rw [cesaroMean_def]
  exact (principalOrderIdeal e).smul_mem _
    (sum_mem fun k _ ↦ iterate_op_mem_principalOrderIdeal sys hx k)

private lemma abs_iterate_op_le_smul {M : Type*} [AddCommGroup M] [Lattice M]
    [IsOrderedAddMonoid M] [Module ℝ M] [PosSMulMono ℝ M]
    {u : M} (S : M →ₗ[ℝ] M) (hS_riesz : IsLatticeHom S) (hS_unit : S u = u)
    {x : M} {c : ℝ} (hx : |x| ≤ c • u) :
    ∀ k : ℕ, |(S^[k]) x| ≤ c • u
  | 0 => hx
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hS_riesz.map_abs _).symm.trans_le
      ((hS_riesz.monotone (abs_iterate_op_le_smul S hS_riesz hS_unit hx k)).trans_eq
        (by rw [map_smul, hS_unit]))

private lemma riesz_abs_finset_sum_le {M : Type*} [AddCommGroup M] [Lattice M]
    [IsOrderedAddMonoid M] {ι : Type*} (s : Finset ι) (f : ι → M) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma abs_cesaroMean_op_le_smul {M : Type*} [AddCommGroup M] [Lattice M]
    [IsOrderedAddMonoid M] [Module ℝ M] [PosSMulMono ℝ M]
    {u : M} (hu : 0 ≤ u) (S : M →ₗ[ℝ] M) (hS_riesz : IsLatticeHom S) (hS_unit : S u = u)
    (n : ℕ) {x : M} {c : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ c • u) :
    |cesaroMean S n x| ≤ c • u := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [cesaroMean_zero, abs_zero]
    exact smul_nonneg hc hu
  · rw [cesaroMean_def, VectorLattice.abs_smul,
      _root_.abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum_abs : |∑ k ∈ Finset.range n, (S^[k]) x| ≤ (n : ℝ) • (c • u) := by
      calc |∑ k ∈ Finset.range n, (S^[k]) x|
          ≤ ∑ k ∈ Finset.range n, |(S^[k]) x| := riesz_abs_finset_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range n, (c • u) :=
            Finset.sum_le_sum fun k _ ↦ abs_iterate_op_le_smul S hS_riesz hS_unit hx k
        _ = (n : ℝ) • (c • u) := by
            rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    calc (n : ℝ)⁻¹ • |∑ k ∈ Finset.range n, (S^[k]) x|
        ≤ (n : ℝ)⁻¹ • ((n : ℝ) • (c • u)) :=
          smul_le_smul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = c • u := by
          rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

private lemma abs_idealMul_le_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e x y : E} (he : 0 ≤ e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a • e) (hy : |y| ≤ b • e) :
    |idealMul e x y| ≤ (a * b) • e := by
  have hxI : x ∈ principalOrderIdeal e :=
    (mem_principalOrderIdeal_iff_of_nonneg he).mpr ⟨a, ha, hx⟩
  have hyI : y ∈ principalOrderIdeal e :=
    (mem_principalOrderIdeal_iff_of_nonneg he).mpr ⟨b, hb, hy⟩
  let _ := principalOrderIdealCommRing he
  let _ := principalOrderIdealAlgebra he
  have _ := isFAlgebra_principalOrderIdeal he
  let _ : IsArchimedeanLatticeGroup E := ‹IsDedekindComplete E›.isArchimedeanLatticeGroup
  let u : principalOrderIdeal e := ⟨x, hxI⟩
  let v : principalOrderIdeal e := ⟨y, hyI⟩
  have hu_abs : |u| ≤ a • (1 : principalOrderIdeal e) := Subtype.coe_le_coe.mp hx
  have hv_abs : |v| ≤ b • (1 : principalOrderIdeal e) := Subtype.coe_le_coe.mp hy
  have h1_nonneg : (0 : principalOrderIdeal e) ≤ 1 := Subtype.coe_le_coe.mp he
  have huv_abs : |u * v| ≤ (a * b) • (1 : principalOrderIdeal e) := by
    calc |u * v| = |u| * |v| := abs_mul u v
      _ ≤ (a • (1 : principalOrderIdeal e)) * (b • (1 : principalOrderIdeal e)) :=
          VectorLattice.mul_le_mul hu_abs hv_abs (abs_nonneg v) (smul_nonneg ha h1_nonneg)
      _ = (a * b) • (1 : principalOrderIdeal e) := by
          rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  exact Subtype.coe_le_coe.mpr huv_abs

private lemma isFragment_of_idealMul_self_eq_self {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e x : E} (he : 0 ≤ e) (hxI : x ∈ principalOrderIdeal e) (hx : idealMul e x x = x) :
    IsFragment x e := by
  let _ := principalOrderIdealCommRing he
  let _ : IsArchimedeanLatticeGroup E := ‹IsDedekindComplete E›.isArchimedeanLatticeGroup
  have _ := isFAlgebra_principalOrderIdeal he
  have _ := isSemiprimeFAlgebra_principalOrderIdeal he
  let u : principalOrderIdeal e := ⟨x, hxI⟩
  have hu2 : u * u = u := Subtype.ext hx
  have huidem : u * (1 - u) = 0 := by rw [mul_sub, mul_one, hu2, sub_self]
  let d : principalOrderIdeal e := |u| ⊓ |1 - u|
  have hd_sq : d * d = 0 := le_antisymm
    ((VectorLattice.mul_le_mul inf_le_left inf_le_right (le_inf (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)).trans_eq ((abs_mul u (1 - u)).symm.trans (by rw [huidem, abs_zero])))
    (mul_self_nonneg d)
  have hval : Subtype.val d = 0 :=
    congrArg Subtype.val (IsSemiprimeFAlgebra.eq_zero_of_mul_self_eq_zero hd_sq)
  have habs1 : Subtype.val |u| = |x| := RieszSubspace.coe_abs u
  have habs2 : Subtype.val |1 - u| = |e - x| :=
    (RieszSubspace.coe_abs (1 - u)).trans (by rw [RieszSubspace.coe_sub]; rfl)
  dsimp only [d] at hval
  rw [RieszSubspace.coe_inf_val, habs1, habs2] at hval
  rwa [VectorLattice.isFragment_def, VectorLattice.disjoint_def]

private lemma univEmbed_idealMul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    (e : E) [IsWeakOrderUnit e] {x y : E}
    (hxI : x ∈ principalOrderIdeal e) (hyI : y ∈ principalOrderIdeal e) :
    univEmbed e (idealMul e x y) = univEmbed e x * univEmbed e y := by
  have hxpI := (principalOrderIdeal e).posPart_mem hxI
  have hxmI := (principalOrderIdeal e).negPart_mem hxI
  have hypI := (principalOrderIdeal e).posPart_mem hyI
  have hymI := (principalOrderIdeal e).negPart_mem hyI
  rw [VectorLattice.idealMul_def, map_add, map_sub, map_sub,
    univEmbed_idealPosMul e (posPart_nonneg x) (posPart_nonneg y) hxpI hypI,
    univEmbed_idealPosMul e (posPart_nonneg x) (negPart_nonneg y) hxpI hymI,
    univEmbed_idealPosMul e (negPart_nonneg x) (posPart_nonneg y) hxmI hypI,
    univEmbed_idealPosMul e (negPart_nonneg x) (negPart_nonneg y) hxmI hymI,
    (isLatticeHom_univEmbed e).map_posPart, (isLatticeHom_univEmbed e).map_negPart,
    (isLatticeHom_univEmbed e).map_posPart, (isLatticeHom_univEmbed e).map_negPart]
  conv_rhs => rw [← posPart_sub_negPart (univEmbed e x), ← posPart_sub_negPart (univEmbed e y)]
  ring

end OrderAndIdealHelpers

section AveragingAndStepHelpers

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private lemma iterate_extL1Op_l1Embed {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (g : E) :
    ∀ k : ℕ, (sys.extL1Op^[k]) (sys.triple.l1Embed g) = sys.triple.l1Embed ((sys.op^[k]) g)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_extL1Op_l1Embed sys g k, sys.extL1Op_l1Embed]

private lemma cesaroMean_extL1Op_l1Embed {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (n : ℕ) (g : E) :
    cesaroMean sys.extL1Op n (sys.triple.l1Embed g) =
      sys.triple.l1Embed (cesaroMean sys.op n g) := by
  rw [cesaroMean_def, cesaroMean_def, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ iterate_extL1Op_l1Embed sys g k

private lemma iterate_linear_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : M →ₗ[ℝ] M) (x y : M) : ∀ k : ℕ, (S^[k]) (x + y) = (S^[k]) x + (S^[k]) y
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_linear_add S x y k, map_add]

private lemma iterate_linear_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : M →ₗ[ℝ] M) (c : ℝ) (x : M) : ∀ k : ℕ, (S^[k]) (c • x) = c • (S^[k]) x
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_linear_smul S c x k, map_smul]

private lemma cesaroMean_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : M →ₗ[ℝ] M) (n : ℕ) (x y : M) :
    cesaroMean S n (x + y) = cesaroMean S n x + cesaroMean S n y := by
  rw [cesaroMean_def, cesaroMean_def, cesaroMean_def, ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ iterate_linear_add S x y k)

private lemma cesaroMean_smul {M : Type*} [AddCommGroup M] [Module ℝ M]
    (S : M →ₗ[ℝ] M) (n : ℕ) (c : ℝ) (x : M) :
    cesaroMean S n (c • x) = c • cesaroMean S n x := by
  rw [cesaroMean_def, cesaroMean_def, smul_comm]
  conv_rhs => rw [Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ iterate_linear_smul S c x k)

private lemma cesaroMean_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    {ι : Type*} (s : Finset ι) (S : M →ₗ[ℝ] M) (n : ℕ) (f : ι → M) :
    cesaroMean S n (∑ i ∈ s, f i) = ∑ i ∈ s, cesaroMean S n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cesaroMean_def]
  | @insert i s hi ih => rw [Finset.sum_insert hi, cesaroMean_add, ih, Finset.sum_insert hi]

private lemma idealMul_sum_left {e : E} (he : 0 ≤ e) {ι : Type*} (s : Finset ι)
    {f : ι → E} (hf : ∀ i ∈ s, f i ∈ principalOrderIdeal e) {y : E}
    (hy : y ∈ principalOrderIdeal e) :
    idealMul e (∑ i ∈ s, f i) y = ∑ i ∈ s, idealMul e (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idealMul_zero_left he hy]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,
      idealMul_add_left he (hf i (Finset.mem_insert_self i s))
        (sum_mem fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hy,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma idealMul_sum_right {e : E} (he : 0 ≤ e) {x : E} (hx : x ∈ principalOrderIdeal e)
    {ι : Type*} (s : Finset ι) {g : ι → E} (hg : ∀ i ∈ s, g i ∈ principalOrderIdeal e) :
    idealMul e x (∑ i ∈ s, g i) = ∑ i ∈ s, idealMul e x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [idealMul_zero_right he hx]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,
      idealMul_add_right he hx (hg i (Finset.mem_insert_self i s))
        (sum_mem fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private theorem orderTendsto_map_idealMul_step {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    (hfrag : ∀ p q : E, IsFragment p e → IsFragment q e →
      OrderTendsto (fun n ↦ T (idealMul e p (cesaroMean sys.op n q)))
        (idealMul e (T p) (T q)))
    {m : ℕ} (c : Fin m → ℝ) (p : Fin m → E) (hp : ∀ i, IsFragment (p i) e) :
    OrderTendsto
      (fun n ↦ T (idealMul e (∑ i, c i • p i) (cesaroMean sys.op n (∑ j, c j • p j))))
      (idealMul e (T (∑ i, c i • p i)) (T (∑ j, c j • p j))) := by
  have he : 0 ≤ e := sys.triple.nonneg_unit
  have hpI : ∀ i, p i ∈ principalOrderIdeal e := fun i ↦ (hp i).mem_principalOrderIdeal he
  have hcpI : ∀ i, c i • p i ∈ principalOrderIdeal e :=
    fun i ↦ (principalOrderIdeal e).smul_mem (c i) (hpI i)
  have hScpI : ∀ n j, c j • cesaroMean sys.op n (p j) ∈ principalOrderIdeal e := fun n j ↦
    (principalOrderIdeal e).smul_mem (c j) (cesaroMean_op_mem_principalOrderIdeal sys n (hpI j))
  have hTcpI : ∀ i, c i • T (p i) ∈ principalOrderIdeal e := fun i ↦
    (principalOrderIdeal e).smul_mem (c i) (map_mem_principalOrderIdeal sys.triple (hpI i))
  have h_lhs : ∀ n : ℕ,
      T (idealMul e (∑ i, c i • p i) (cesaroMean sys.op n (∑ j, c j • p j))) =
        ∑ ij : Fin m × Fin m,
          (c ij.1 * c ij.2) • T (idealMul e (p ij.1) (cesaroMean sys.op n (p ij.2))) := by
    intro n
    have hmean_sum : cesaroMean sys.op n (∑ j, c j • p j) =
        ∑ j, c j • cesaroMean sys.op n (p j) :=
      (cesaroMean_sum _ _ _ _).trans
        (Finset.sum_congr rfl fun j _ ↦ cesaroMean_smul sys.op n (c j) (p j))
    rw [hmean_sum, idealMul_sum_left he Finset.univ (fun i _ ↦ hcpI i)
        (sum_mem fun j _ ↦ hScpI n j),
      map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [idealMul_sum_right he (hcpI i) Finset.univ (fun j _ ↦ hScpI n j), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [idealMul_smul_left he (c i) (hpI i) (hScpI n j),
      idealMul_smul_right he (c j) (hpI i) (cesaroMean_op_mem_principalOrderIdeal sys n (hpI j)),
      map_smul, map_smul, smul_smul]
  have h_rhs :
      idealMul e (T (∑ i, c i • p i)) (T (∑ j, c j • p j)) =
        ∑ ij : Fin m × Fin m,
          (c ij.1 * c ij.2) • idealMul e (T (p ij.1)) (T (p ij.2)) := by
    have hT_sum : T (∑ i, c i • p i) = ∑ i, c i • T (p i) :=
      map_sum T _ _ |>.trans (Finset.sum_congr rfl fun i _ ↦ map_smul T (c i) (p i))
    rw [hT_sum, idealMul_sum_left he Finset.univ (fun i _ ↦ hTcpI i)
        (sum_mem fun j _ ↦ hTcpI j),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [idealMul_sum_right he (hTcpI i) Finset.univ (fun j _ ↦ hTcpI j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [idealMul_smul_left he (c i) (map_mem_principalOrderIdeal sys.triple (hpI i)) (hTcpI j),
      idealMul_smul_right he (c j) (map_mem_principalOrderIdeal sys.triple (hpI i))
        (map_mem_principalOrderIdeal sys.triple (hpI j)),
      smul_smul]
  have h_conv := orderTendsto_finset_sum (Finset.univ : Finset (Fin m × Fin m)) fun ij _ ↦
    (hfrag (p ij.1) (p ij.2) (hp ij.1) (hp ij.2)).smul (c ij.1 * c ij.2)
  simpa only [h_lhs, h_rhs] using h_conv

end AveragingAndStepHelpers

/-! ### Section 5 Main Theorem: Six-Way Equivalence of Ergodicity -/

section ErgodicEquivalences

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private lemma riesz_abs_sub_le {M : Type*} [AddCommGroup M] [Lattice M] [IsOrderedAddMonoid M]
    (x y : M) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg]
  exact (abs_add_le x (-y)).trans_eq (by rw [abs_neg])

private theorem theorem12_step_1_2 {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (herg : sys.IsErgodic)
    (f : UniversalCompletion e sys.triple.nonneg_unit) (hf : f ∈ sys.triple.lInftySpace)
    (g : ↥sys.triple.l1Space) :
    OrderTendsto
      (fun n ↦ (sys.triple.extCondExp
        ⟨f * (cesaroMean sys.extL1Op n g).1,
          (sys.triple.holder_lInfty_l1 hf (cesaroMean sys.extL1Op n g).2).1⟩).1)
      ((sys.triple.extCondExp ⟨f, sys.lInftySpace_le_l1Space hf⟩).1 *
        (sys.triple.extCondExp g).1) := by
  set w := sys.triple.lInftyNorm f
  have hw0 : 0 ≤ w := sys.triple.lInftyNorm_nonneg hf
  let f₁ : ↥sys.triple.l1Space := ⟨f, sys.lInftySpace_le_l1Space hf⟩
  obtain ⟨hug, havg_eq⟩ := sys.triple.extCondExp_mul_of_mem_range_extCondExp ⟨g, rfl⟩ f₁
  let a : ℕ → ↥sys.triple.l1Space := fun n ↦
    sys.triple.extCondExp
      ⟨f * (cesaroMean sys.extL1Op n g).1,
        (sys.triple.holder_lInfty_l1 hf (cesaroMean sys.extL1Op n g).2).1⟩
  let b : ↥sys.triple.l1Space :=
    ⟨(sys.triple.extCondExp f₁).1 * (sys.triple.extCondExp g).1,
      (sys.triple.holder_lInfty_l1
        (sys.triple.extCondExp_mem_lInftySpace f₁) (sys.triple.extCondExp g).2).1⟩
  have havg : sys.triple.extCondExp
      ⟨f * (sys.triple.extCondExp g).1,
        (sys.triple.holder_lInfty_l1 hf (sys.triple.extCondExp g).2).1⟩ = b := by
    apply Subtype.ext
    have hcomm_sub :
        (⟨f * (sys.triple.extCondExp g).1,
          (sys.triple.holder_lInfty_l1 hf (sys.triple.extCondExp g).2).1⟩ :
          ↥sys.triple.l1Space) = ⟨(sys.triple.extCondExp g).1 * f₁.1, hug⟩ :=
      Subtype.ext (mul_comm _ _)
    rw [hcomm_sub, havg_eq, mul_comm]
  have hdiff_eq : ∀ n : ℕ,
      a n - b = sys.triple.extCondExp
        ⟨f * (cesaroMean sys.extL1Op n g - sys.triple.extCondExp g).1,
          (sys.triple.holder_lInfty_l1 hf
            (cesaroMean sys.extL1Op n g - sys.triple.extCondExp g).2).1⟩ := by
    intro n
    dsimp only [a]
    rw [← havg, ← map_sub]
    congr 1
    apply Subtype.ext
    change f * (cesaroMean sys.extL1Op n g).1 - f * (sys.triple.extCondExp g).1 =
      f * (cesaroMean sys.extL1Op n g - sys.triple.extCondExp g).1
    rw [← mul_sub]
    rfl
  have habs_le : ∀ n : ℕ,
      |(a n).1 - b.1| ≤
        w * (sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g|).1 := by
    intro n
    change |(a n - b).1| ≤ _
    rw [hdiff_eq n]
    have hhol := (sys.triple.holder_lInfty_l1 hf
      (cesaroMean sys.extL1Op n g - sys.triple.extCondExp g).2).2
    rwa [sys.triple.lpNorm_one_eq_extCondExp_abs] at hhol
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let u1 : ↥sys.triple.l1Space := sys.triple.l1Unit
  have hu1_0 : 0 ≤ u1 := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have hT_nonneg : ∀ y : ↥sys.triple.l1Space, 0 ≤ y → 0 ≤ sys.triple.extCondExp y := fun _ hy ↦
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.map_nonneg hy
  have hbdd_conv : ∀ (h : ↥sys.triple.l1Space) (M : ℕ),
      |h| ≤ (M : ℝ) • u1 →
      OrderTendsto
        (fun n ↦ sys.triple.extCondExp |cesaroMean sys.extL1Op n h - sys.triple.extCondExp h|)
        0 := by
    intro h M hhM
    have hh_U :
        OrderTendsto (fun n ↦ (|cesaroMean sys.extL1Op n h - sys.triple.extCondExp h|).1) 0 := by
      have h1 : OrderTendsto
          (fun n ↦ (cesaroMean sys.extL1Op n h).1 - (sys.triple.extCondExp h).1) 0 := by
        simpa only [sub_self] using
          (sys.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp.mp herg h).sub
            (orderTendsto_const (sys.triple.extCondExp h).1)
      have h2 : OrderTendsto
          (fun n ↦ |(cesaroMean sys.extL1Op n h).1 - (sys.triple.extCondExp h).1|) 0 := by
        simpa only [abs_zero] using h1.abs
      simpa only [← PaperLib.VectorLattice.coe_abs, ← AddSubgroupClass.coe_sub] using h2
    have hh_L1 :
        OrderTendsto (fun n ↦ |cesaroMean sys.extL1Op n h - sys.triple.extCondExp h|) 0 := by
      refine orderTendsto_zero_of_regularSublattice_bdd sys.triple.isRegularSublattice_l1Space
        (B := (2 * (M : ℝ)) • u1) (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hh_U
      calc |cesaroMean sys.extL1Op n h - sys.triple.extCondExp h|
          ≤ |cesaroMean sys.extL1Op n h| + |sys.triple.extCondExp h| := riesz_abs_sub_le _ _
        _ ≤ (M : ℝ) • u1 + (M : ℝ) • u1 :=
            add_le_add
              (abs_cesaroMean_op_le_smul hu1_0 sys.extL1Op sys.isLatticeHom_extL1Op
                sys.extL1Op_l1Unit n (Nat.cast_nonneg M) hhM)
              (abs_map_le_smul sys.triple.conditionalRieszTriple_extCondExp hhM)
        _ = (2 * (M : ℝ)) • u1 := by rw [← add_smul, two_mul]
    have h1 := sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous.orderTendsto hh_L1
    rw [Function.comp_def, map_zero] at h1
    exact h1
  have hT_cesaro_le : ∀ (n : ℕ) (x : ↥sys.triple.l1Space),
      sys.triple.extCondExp |cesaroMean sys.extL1Op n x| ≤ sys.triple.extCondExp |x| := by
    intro n x
    have h_iter_abs : ∀ k : ℕ, |(sys.extL1Op^[k]) x| = (sys.extL1Op^[k]) |x| := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← sys.isLatticeHom_extL1Op.map_abs, ih]
    have h_iter_T : ∀ (k : ℕ) (y : ↥sys.triple.l1Space),
        sys.triple.extCondExp ((sys.extL1Op^[k]) y) = sys.triple.extCondExp y := by
      intro k y
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', sys.extCondExp_extL1Op, ih]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [cesaroMean_zero, abs_zero, map_zero]
      exact hT_nonneg _ (abs_nonneg x)
    · have hmean_le : |cesaroMean sys.extL1Op n x| ≤ cesaroMean sys.extL1Op n |x| := by
        rw [cesaroMean_def, cesaroMean_def, VectorLattice.abs_smul,
          _root_.abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact (riesz_abs_finset_sum_le _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ h_iter_abs k)
      calc sys.triple.extCondExp |cesaroMean sys.extL1Op n x|
          ≤ sys.triple.extCondExp (cesaroMean sys.extL1Op n |x|) :=
            sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone hmean_le
        _ = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, sys.triple.extCondExp ((sys.extL1Op^[k]) |x|) := by
            rw [cesaroMean_def, map_smul, map_sum]
        _ = sys.triple.extCondExp |x| := by
            simp_rw [h_iter_T]
            rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]
  let gM : ℕ → ↥sys.triple.l1Space := fun M ↦ (g⁺ ⊓ (M • u1)) - (g⁻ ⊓ (M • u1))
  let dpos : ℕ → ↥sys.triple.l1Space := fun M ↦ g⁺ - (g⁺ ⊓ (M • u1))
  let dneg : ℕ → ↥sys.triple.l1Space := fun M ↦ g⁻ - (g⁻ ⊓ (M • u1))
  have hdpos0 : ∀ M : ℕ, 0 ≤ dpos M := fun _ ↦ sub_nonneg.mpr inf_le_left
  have hdneg0 : ∀ M : ℕ, 0 ≤ dneg M := fun _ ↦ sub_nonneg.mpr inf_le_left
  have hgM_le : ∀ M : ℕ, |gM M| ≤ ((2 * M : ℕ) : ℝ) • u1 := fun M ↦ by
    calc |gM M|
        ≤ |g⁺ ⊓ (M • u1)| + |g⁻ ⊓ (M • u1)| := riesz_abs_sub_le _ _
      _ = (g⁺ ⊓ (M • u1)) + (g⁻ ⊓ (M • u1)) := by
          rw [abs_of_nonneg (le_inf (posPart_nonneg g) (nsmul_nonneg hu1_0 M)),
            abs_of_nonneg (le_inf (negPart_nonneg g) (nsmul_nonneg hu1_0 M))]
      _ ≤ M • u1 + M • u1 := add_le_add inf_le_right inf_le_right
      _ = ((2 * M : ℕ) : ℝ) • u1 := by
          rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, add_smul, Nat.cast_smul_eq_nsmul]
  have hg_diff_le : ∀ M : ℕ, |g - gM M| ≤ dpos M + dneg M := fun M ↦ by
    have hsplit : g - gM M = dpos M - dneg M := by
      conv_lhs => rw [← posPart_sub_negPart g]
      dsimp only [gM, dpos, dneg]
      abel
    rw [hsplit]
    exact (riesz_abs_sub_le _ _).trans_eq
      (by rw [abs_of_nonneg (hdpos0 M), abs_of_nonneg (hdneg0 M)])
  have hsplit_bound : ∀ M n : ℕ,
      sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g| ≤
        (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M) +
          sys.triple.extCondExp
            |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| := by
    intro M n
    have hdecomp : cesaroMean sys.extL1Op n g - sys.triple.extCondExp g =
        (cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)) +
          (cesaroMean sys.extL1Op n (g - gM M) - sys.triple.extCondExp (g - gM M)) := by
      have h_g : cesaroMean sys.extL1Op n g =
          cesaroMean sys.extL1Op n (gM M) + cesaroMean sys.extL1Op n (g - gM M) := by
        rw [← cesaroMean_add, add_sub_cancel]
      have h_Tg : sys.triple.extCondExp g =
          sys.triple.extCondExp (gM M) + sys.triple.extCondExp (g - gM M) := by
        rw [← map_add, add_sub_cancel]
      rw [h_g, h_Tg]
      abel
    have habs_tri : |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g| ≤
        |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| +
          (|cesaroMean sys.extL1Op n (g - gM M)| + |sys.triple.extCondExp (g - gM M)|) := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (riesz_abs_sub_le _ _))
    have hT_err : sys.triple.extCondExp |sys.triple.extCondExp (g - gM M)| ≤
        sys.triple.extCondExp |g - gM M| :=
      (sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
        (abs_map_le_map_abs sys.triple.conditionalRieszTriple_extCondExp _)).trans_eq
        (sys.triple.conditionalRieszTriple_extCondExp.idem _)
    have hT_diff_le : sys.triple.extCondExp |g - gM M| ≤
        sys.triple.extCondExp (dpos M + dneg M) :=
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone (hg_diff_le M)
    calc sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g|
        ≤ sys.triple.extCondExp
            (|cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| +
              (|cesaroMean sys.extL1Op n (g - gM M)| + |sys.triple.extCondExp (g - gM M)|)) :=
          sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone habs_tri
      _ = sys.triple.extCondExp
            |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| +
          (sys.triple.extCondExp |cesaroMean sys.extL1Op n (g - gM M)| +
            sys.triple.extCondExp |sys.triple.extCondExp (g - gM M)|) := by
          rw [map_add, map_add]
      _ ≤ sys.triple.extCondExp
            |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| +
          (sys.triple.extCondExp (dpos M + dneg M) + sys.triple.extCondExp (dpos M + dneg M)) :=
          add_le_add le_rfl
            (add_le_add ((hT_cesaro_le n _).trans hT_diff_le) (hT_err.trans hT_diff_le))
      _ = (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M) +
            sys.triple.extCondExp
              |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| := by
          rw [← two_smul ℝ, add_comm]
  have hpart_conv : ∀ (w : ↥sys.triple.l1Space), 0 ≤ w →
      OrderTendsto (fun M : ℕ ↦ w - (w ⊓ (M • u1))) 0 := fun w hw0 ↦ by
    have hlub := @IsWeakOrderUnit.isLUB_inf_nsmul ↥sys.triple.l1Space _ _ _ _ _
      (IsDedekindComplete.isArchimedeanLatticeGroup inferInstance) u1
      sys.triple.conditionalRieszTriple_extCondExp.isWeakOrderUnit w hw0
    have hconv := OrderTendsto.of_monotone_isLUB
      (fun m n hmn ↦ inf_le_inf_left w (nsmul_le_nsmul_left hu1_0 hmn)) hlub
    simpa only [sub_self] using (orderTendsto_const w).sub hconv
  have herr_conv :
      OrderTendsto (fun M ↦ (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M)) 0 := by
    have hsum : OrderTendsto (fun M ↦ dpos M + dneg M) 0 := by
      simpa only [add_zero] using
        (hpart_conv g⁺ (posPart_nonneg g)).add (hpart_conv g⁻ (negPart_nonneg g))
    have hT := sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous.orderTendsto hsum
    rw [Function.comp_def, map_zero] at hT
    simpa only [smul_zero] using hT.smul (2 : ℝ)
  have hmem_of_M : ∀ (M : ℕ) {s : ↥sys.triple.l1Space},
      0 ≤ s →
      (∃ n₀ : ℕ, ∀ n ≥ n₀,
        |sys.triple.extCondExp
          |cesaroMean sys.extL1Op n (gM M) - sys.triple.extCondExp (gM M)| - 0| ≤ s) →
      0 ≤ (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M) + s ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          |sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g| - 0| ≤
            (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M) + s := by
    intro M s hs0 ⟨n₀, hn₀⟩
    refine ⟨add_nonneg (smul_nonneg (by positivity)
      (hT_nonneg _ (add_nonneg (hdpos0 M) (hdneg0 M)))) hs0, n₀, fun n hn ↦ ?_⟩
    have h1 := hn₀ n hn
    rw [sub_zero, abs_of_nonneg (hT_nonneg _ (abs_nonneg _))] at h1
    rw [sub_zero, abs_of_nonneg (hT_nonneg _ (abs_nonneg _))]
    exact (hsplit_bound M n).trans (add_le_add le_rfl h1)
  have hg_abs : OrderTendsto
      (fun n ↦ sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g|)
      0 := by
    refine orderTendsto_of_nonneg_upperBounds ?_ fun w hw ↦ ?_
    · obtain ⟨S₀, ⟨s₀, hs₀⟩, _, hglb₀, hbound₀⟩ := hbdd_conv (gM 0) (2 * 0) (hgM_le 0)
      exact ⟨_, hmem_of_M 0 (hglb₀.1 hs₀) (hbound₀ s₀ hs₀)⟩
    · have hw_le_err : ∀ M : ℕ, w ≤ (2 : ℝ) • sys.triple.extCondExp (dpos M + dneg M) := by
        intro M
        obtain ⟨SM, _, _, hglbM, hboundM⟩ := hbdd_conv (gM M) (2 * M) (hgM_le M)
        exact sub_nonpos.mp (hglbM.2 fun s hs ↦ sub_le_iff_le_add'.mpr
          (hw _ (hmem_of_M M (hglbM.1 hs) (hboundM s hs))))
      obtain ⟨U, _, _, hglbU, hboundU⟩ := herr_conv
      refine hglbU.2 fun v hv ↦ ?_
      obtain ⟨M₀, hM₀⟩ := hboundU v hv
      have h1 := hM₀ M₀ le_rfl
      rw [sub_zero, abs_of_nonneg (smul_nonneg (by positivity)
        (hT_nonneg _ (add_nonneg (hdpos0 M₀) (hdneg0 M₀))))] at h1
      exact (hw_le_err M₀).trans h1
  have hg_abs_U :
      OrderTendsto
        (fun n ↦ (sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g|).1)
        0 := by
    simpa only [ZeroMemClass.coe_zero] using
      orderTendsto_of_regularSublattice sys.triple.isRegularSublattice_l1Space hg_abs
  have hmul_conv :
      OrderTendsto
        (fun n ↦
          w * (sys.triple.extCondExp |cesaroMean sys.extL1Op n g - sys.triple.extCondExp g|).1)
        0 := by
    simpa only [mul_zero] using
      orderTendsto_mul_left_of_nonneg_univ sys.triple.nonneg_unit hw0 hg_abs_U
  have habs_conv_U : OrderTendsto (fun n ↦ |(a n).1 - b.1|) 0 :=
    (orderTendsto_const (0 : UniversalCompletion e sys.triple.nonneg_unit)).squeeze
      hmul_conv (fun _ ↦ abs_nonneg _) habs_le
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := habs_conv_U
  refine ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hbound s hs
  exact ⟨n₀, fun n hn ↦ by simpa only [sub_zero, abs_abs] using hn₀ n hn⟩

private theorem theorem12_step_4_5 {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    (hiv : ∀ p q : E, IsFragment p e → IsFragment q e →
      OrderTendsto (fun n ↦ T (idealMul e p (cesaroMean sys.op n q)))
        (idealMul e (T p) (T q)))
    {f : E} (hf : f ∈ principalOrderIdeal e) :
    OrderTendsto
      (fun n ↦ T (idealMul e f (cesaroMean sys.op n f)))
      (idealMul e (T f) (T f)) := by
  let _ : IsArchimedeanLatticeGroup E := ‹IsDedekindComplete E›.isArchimedeanLatticeGroup
  have he : 0 ≤ e := sys.triple.nonneg_unit
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp hf
  obtain ⟨M, hM⟩ := exists_nat_ge r
  have hfM : |f| ≤ (M : ℝ) • e := hr.trans (smul_le_smul_of_nonneg_right hM he)
  have hfpM : f⁺ ≤ M • e := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (sup_le (le_abs_self f) (abs_nonneg f)).trans hfM
  have hfmM : f⁻ ≤ M • e := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (sup_le (neg_le_abs f) (abs_nonneg f)).trans hfM
  let fk : ℕ → E := fun k ↦
    freudenthalStep e f⁺ (M + k + 2) - freudenthalStep e f⁻ (M + k + 2)
  let ε : ℕ → ℝ := fun k ↦ 2 * ((2 : ℝ)⁻¹ ^ (M + k + 2))
  have hε0 : ∀ k : ℕ, 0 ≤ ε k := fun _ ↦ by positivity
  have hε_le_inv : ∀ k : ℕ, ε k ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro k
    have hpow_le : (2 : ℝ)⁻¹ ^ (M + k + 2) ≤ (2 : ℝ)⁻¹ ^ (k + 2) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hinv_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le)
    calc ε k = 2 * ((2 : ℝ)⁻¹ ^ (M + k + 2)) := rfl
      _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (k + 2)) := by linarith
      _ = (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := hinv_le
  have hfk_bound : ∀ k : ℕ, |fk k| ≤ (M : ℝ) • e := fun k ↦ by
    calc |fk k|
        ≤ |freudenthalStep e f⁺ (M + k + 2)| + |freudenthalStep e f⁻ (M + k + 2)| :=
          riesz_abs_sub_le _ _
      _ = freudenthalStep e f⁺ (M + k + 2) + freudenthalStep e f⁻ (M + k + 2) := by
          rw [abs_of_nonneg (freudenthalStep_nonneg he f⁺ _),
            abs_of_nonneg (freudenthalStep_nonneg he f⁻ _)]
      _ ≤ f⁺ + f⁻ := add_le_add (freudenthalStep_le he (posPart_nonneg f) _)
          (freudenthalStep_le he (negPart_nonneg f) _)
      _ = |f| := posPart_add_negPart f
      _ ≤ (M : ℝ) • e := hfM
  have hfkI : ∀ k : ℕ, fk k ∈ principalOrderIdeal e := fun k ↦
    (mem_principalOrderIdeal_iff_of_nonneg he).mpr ⟨(M : ℝ), Nat.cast_nonneg M, hfk_bound k⟩
  have hdiff_bound : ∀ k : ℕ, |f - fk k| ≤ ε k • e := fun k ↦ by
    have hdecomp : f - fk k =
        (f⁺ - freudenthalStep e f⁺ (M + k + 2)) - (f⁻ - freudenthalStep e f⁻ (M + k + 2)) := by
      conv_lhs => rw [← posPart_sub_negPart f]
      dsimp only [fk]
      abel
    rw [hdecomp]
    calc |(f⁺ - freudenthalStep e f⁺ (M + k + 2)) - (f⁻ - freudenthalStep e f⁻ (M + k + 2))|
        ≤ |f⁺ - freudenthalStep e f⁺ (M + k + 2)| +
            |f⁻ - freudenthalStep e f⁻ (M + k + 2)| := riesz_abs_sub_le _ _
      _ ≤ ((2 : ℝ)⁻¹ ^ (M + k + 2)) • e + ((2 : ℝ)⁻¹ ^ (M + k + 2)) • e :=
          add_le_add
            (abs_sub_freudenthalStep_le he (posPart_nonneg f) hfpM (by omega))
            (abs_sub_freudenthalStep_le he (negPart_nonneg f) hfmM (by omega))
      _ = ε k • e := by dsimp only [ε]; rw [← add_smul, two_mul]
  have hfk_conv : ∀ k : ℕ,
      OrderTendsto (fun n ↦ T (idealMul e (fk k) (cesaroMean sys.op n (fk k))))
        (idealMul e (T (fk k)) (T (fk k))) := fun k ↦ by
    obtain ⟨m₁, c₁, p₁, _, hp₁, _, _, hstep₁⟩ := freudenthalStep_isStep he f⁺ (M + k + 2)
    obtain ⟨m₂, c₂, p₂, _, hp₂, _, _, hstep₂⟩ := freudenthalStep_isStep he f⁻ (M + k + 2)
    let c : Fin (m₁ + m₂) → ℝ := Fin.addCases c₁ (fun j ↦ -c₂ j)
    let p : Fin (m₁ + m₂) → E := Fin.addCases p₁ p₂
    have hp : ∀ i, IsFragment (p i) e := fun i ↦ by
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₂ ↦ ?_) i
      · simpa [p] using hp₁ i₁
      · simpa [p] using hp₂ j₂
    have hfk_sum : fk k = ∑ i : Fin (m₁ + m₂), c i • p i := by
      dsimp only [fk]
      rw [hstep₁, hstep₂, sub_eq_add_neg, ← Finset.sum_neg_distrib, Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i₁ _ ↦ by simp [c, p]
      · exact Finset.sum_congr rfl fun j₂ _ ↦ by simp [c, p, neg_smul]
    simpa only [← hfk_sum] using orderTendsto_map_idealMul_step sys hiv c p hp
  have htri4 : ∀ w₁ w₂ w₃ w₄ : E, |w₁ + w₂ + w₃ + w₄| ≤ |w₁| + |w₂| + |w₃| + |w₄| :=
    fun w₁ w₂ w₃ w₄ ↦
      (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have h4term : ∀ k n : ℕ,
      |T (idealMul e f (cesaroMean sys.op n f)) - idealMul e (T f) (T f)| ≤
        (4 * (M : ℝ) * ε k) • e +
          |T (idealMul e (fk k) (cesaroMean sys.op n (fk k))) -
            idealMul e (T (fk k)) (T (fk k))| := by
    intro k n
    have hSnfI : cesaroMean sys.op n f ∈ principalOrderIdeal e :=
      cesaroMean_op_mem_principalOrderIdeal sys n hf
    have hSnfkI : cesaroMean sys.op n (fk k) ∈ principalOrderIdeal e :=
      cesaroMean_op_mem_principalOrderIdeal sys n (hfkI k)
    have hdiffI : f - fk k ∈ principalOrderIdeal e := (principalOrderIdeal e).sub_mem hf (hfkI k)
    have hSndiffI : cesaroMean sys.op n (f - fk k) ∈ principalOrderIdeal e :=
      cesaroMean_op_mem_principalOrderIdeal sys n hdiffI
    have hTfI : T f ∈ principalOrderIdeal e := map_mem_principalOrderIdeal sys.triple hf
    have hTfkI : T (fk k) ∈ principalOrderIdeal e := map_mem_principalOrderIdeal sys.triple (hfkI k)
    have hTdiffI : T (fk k) - T f ∈ principalOrderIdeal e :=
      (principalOrderIdeal e).sub_mem hTfkI hTfI
    have h1 : idealMul e f (cesaroMean sys.op n f) =
        idealMul e (f - fk k) (cesaroMean sys.op n f) +
          idealMul e (fk k) (cesaroMean sys.op n (f - fk k)) +
          idealMul e (fk k) (cesaroMean sys.op n (fk k)) := by
      have hf_split : f = (f - fk k) + fk k := (sub_add_cancel f (fk k)).symm
      have hSnf_split : cesaroMean sys.op n f =
          cesaroMean sys.op n (f - fk k) + cesaroMean sys.op n (fk k) := by
        rw [← cesaroMean_add, sub_add_cancel]
      conv_lhs => lhs; rw [hf_split]
      rw [idealMul_add_left he hdiffI (hfkI k) hSnfI]
      conv_lhs => rhs; rw [hSnf_split]
      rw [idealMul_add_right he (hfkI k) hSndiffI hSnfkI]
      abel
    have h4_eq : idealMul e (T (fk k)) (T (fk k)) - idealMul e (T f) (T f) =
        idealMul e (T (fk k) - T f) (T (fk k)) + idealMul e (T f) (T (fk k) - T f) := by
      have hTfk_split : T (fk k) = (T (fk k) - T f) + T f :=
        (sub_add_cancel (T (fk k)) (T f)).symm
      conv_lhs => lhs; lhs; rw [hTfk_split]
      rw [idealMul_add_left he hTdiffI hTfI hTfkI]
      conv_lhs => lhs; rhs; rhs; rw [hTfk_split]
      rw [idealMul_add_right he hTfI hTdiffI hTfI]
      abel
    have hdecomp_4 :
        T (idealMul e f (cesaroMean sys.op n f)) - idealMul e (T f) (T f) =
          T (idealMul e (f - fk k) (cesaroMean sys.op n f)) +
            T (idealMul e (fk k) (cesaroMean sys.op n (f - fk k))) +
            (T (idealMul e (fk k) (cesaroMean sys.op n (fk k))) -
              idealMul e (T (fk k)) (T (fk k))) +
            (idealMul e (T (fk k)) (T (fk k)) - idealMul e (T f) (T f)) := by
      rw [h1, map_add, map_add]
      abel
    have ht1 : |T (idealMul e (f - fk k) (cesaroMean sys.op n f))| ≤ (ε k * (M : ℝ)) • e :=
      abs_map_le_smul sys.triple
        (abs_idealMul_le_smul he (hε0 k) (Nat.cast_nonneg M) (hdiff_bound k)
          (abs_cesaroMean_op_le_smul he sys.op sys.isLatticeHom_op sys.op_unit n
            (Nat.cast_nonneg M) hfM))
    have ht2 : |T (idealMul e (fk k) (cesaroMean sys.op n (f - fk k)))| ≤ ((M : ℝ) * ε k) • e :=
      abs_map_le_smul sys.triple
        (abs_idealMul_le_smul he (Nat.cast_nonneg M) (hε0 k) (hfk_bound k)
          (abs_cesaroMean_op_le_smul he sys.op sys.isLatticeHom_op sys.op_unit n
            (hε0 k) (hdiff_bound k)))
    have ht4 : |idealMul e (T (fk k)) (T (fk k)) - idealMul e (T f) (T f)| ≤
        (ε k * (M : ℝ) + (M : ℝ) * ε k) • e := by
      have hTdiff_bound : |T (fk k) - T f| ≤ ε k • e := by
        rw [← map_sub, ← neg_sub f (fk k), map_neg, abs_neg]
        exact abs_map_le_smul sys.triple (hdiff_bound k)
      rw [h4_eq, add_smul]
      exact (abs_add_le _ _).trans (add_le_add
        (abs_idealMul_le_smul he (hε0 k) (Nat.cast_nonneg M) hTdiff_bound
          (abs_map_le_smul sys.triple (hfk_bound k)))
        (abs_idealMul_le_smul he (Nat.cast_nonneg M) (hε0 k)
          (abs_map_le_smul sys.triple hfM) hTdiff_bound))
    rw [hdecomp_4]
    refine (htri4 _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add ht1 ht2) le_rfl) ht4).trans_eq ?_)
    have hcoef : ε k * (M : ℝ) + (M : ℝ) * ε k + (ε k * (M : ℝ) + (M : ℝ) * ε k) =
        4 * (M : ℝ) * ε k := by ring
    calc (ε k * (M : ℝ)) • e + ((M : ℝ) * ε k) • e +
          |T (idealMul e (fk k) (cesaroMean sys.op n (fk k))) -
            idealMul e (T (fk k)) (T (fk k))| +
          (ε k * (M : ℝ) + (M : ℝ) * ε k) • e
        = (ε k * (M : ℝ) + (M : ℝ) * ε k + (ε k * (M : ℝ) + (M : ℝ) * ε k)) • e +
            |T (idealMul e (fk k) (cesaroMean sys.op n (fk k))) -
              idealMul e (T (fk k)) (T (fk k))| := by simp only [add_smul]; abel
      _ = (4 * (M : ℝ) * ε k) • e +
            |T (idealMul e (fk k) (cesaroMean sys.op n (fk k))) -
              idealMul e (T (fk k)) (T (fk k))| := by rw [hcoef]
  refine orderTendsto_of_nonneg_upperBounds ?_ fun w hw ↦ ?_
  · obtain ⟨S₀, ⟨s₀, hs₀⟩, _, hglb₀, hbound₀⟩ := hfk_conv 0
    obtain ⟨n₀, hn₀⟩ := hbound₀ s₀ hs₀
    exact ⟨(4 * (M : ℝ) * ε 0) • e + s₀,
      add_nonneg (smul_nonneg (by positivity) he) (hglb₀.1 hs₀),
      n₀, fun n hn ↦ (h4term 0 n).trans (add_le_add le_rfl (hn₀ n hn))⟩
  · refine IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul
      (smul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ)) he) fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨Sk, _, _, hglbk, hboundk⟩ := hfk_conv k
    have hw_le_k : w ≤ (4 * (M : ℝ) * ε k) • e := sub_nonpos.mp (hglbk.2 fun s hs ↦ by
      obtain ⟨n₀, hn₀⟩ := hboundk s hs
      exact sub_le_iff_le_add'.mpr (hw ((4 * (M : ℝ) * ε k) • e + s)
        ⟨add_nonneg (smul_nonneg (by positivity) he) (hglbk.1 hs),
          n₀, fun n hn ↦ (h4term k n).trans (add_le_add le_rfl (hn₀ n hn))⟩))
    have hlt : ((k + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div] using hk
    calc w ≤ (4 * (M : ℝ) * ε k) • e := hw_le_k
      _ = ε k • ((4 * (M : ℝ)) • e) := by rw [smul_smul]; ring_nf
      _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ • ((4 * (M : ℝ)) • e) :=
          smul_le_smul_of_nonneg_right (hε_le_inv k)
            (smul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ)) he)
      _ ≤ δ • ((4 * (M : ℝ)) • e) :=
          smul_le_smul_of_nonneg_right hlt.le
            (smul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ)) he)

/-- **Six-way characterization of ergodicity**:
for a conditional expectation preserving system `(E, T, S, e)`, the following are equivalent:
1. `(E, T, S, e)` is ergodic (`sys.IsErgodic`);
2. `T̂(f · Ŝ_n g)` order-converges to `T̂(f) · T̂(g)` in `L^1(T)` for all `f ∈ L^\infty(T)` and
   `g ∈ L^1(T)`;
3. `T(f · S_n g)` order-converges to `T(f) · T(g)` in `E` for all `f, g ∈ E_e`;
4. `T(p · S_n q)` order-converges to `T(p) · T(q)` in `E` for all fragments `p, q` of `e`;
5. `T(f · S_n f)` order-converges to `(T f)^2` in `E` for all `f ∈ E_e`;
6. `T(p · S_n p)` order-converges to `(T p)^2` in `E` for all fragments `p` of `e`. -/
theorem CondExpPreservingSystem.theorem12_ergodic_tfae {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    List.TFAE
      [ sys.IsErgodic,
        ∀ (f : UniversalCompletion e sys.triple.nonneg_unit) (hf : f ∈ sys.triple.lInftySpace)
          (g : ↥sys.triple.l1Space),
          VectorLattice.OrderTendsto
            (fun n ↦ (sys.triple.extCondExp
              ⟨f * (cesaroMean sys.extL1Op n g).1,
                (sys.triple.holder_lInfty_l1 hf (cesaroMean sys.extL1Op n g).2).1⟩).1)
            ((sys.triple.extCondExp ⟨f, sys.lInftySpace_le_l1Space hf⟩).1 *
              (sys.triple.extCondExp g).1),
        ∀ f ∈ VectorLattice.principalOrderIdeal e, ∀ g ∈ VectorLattice.principalOrderIdeal e,
          VectorLattice.OrderTendsto
            (fun n ↦ T (VectorLattice.idealMul e f (cesaroMean sys.op n g)))
            (VectorLattice.idealMul e (T f) (T g)),
        ∀ p q : E, VectorLattice.IsFragment p e → VectorLattice.IsFragment q e →
          VectorLattice.OrderTendsto
            (fun n ↦ T (VectorLattice.idealMul e p (cesaroMean sys.op n q)))
            (VectorLattice.idealMul e (T p) (T q)),
        ∀ f ∈ VectorLattice.principalOrderIdeal e,
          VectorLattice.OrderTendsto
            (fun n ↦ T (VectorLattice.idealMul e f (cesaroMean sys.op n f)))
            (VectorLattice.idealMul e (T f) (T f)),
        ∀ p : E, VectorLattice.IsFragment p e →
          VectorLattice.OrderTendsto
            (fun n ↦ T (VectorLattice.idealMul e p (cesaroMean sys.op n p)))
            (VectorLattice.idealMul e (T p) (T p)) ] := by
  tfae_have 1 → 2 := fun herg f hf g ↦ theorem12_step_1_2 sys herg f hf g
  tfae_have 2 → 3 := by
    intro hii f hf g hg
    let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
    have he : 0 ≤ e := sys.triple.nonneg_unit
    have hfU : univEmbed e f ∈ sys.triple.lInftySpace := sys.triple.univEmbed_mem_lInftySpace hf
    let g₁ : ↥sys.triple.l1Space := sys.triple.l1Embed g
    have hconv := hii (univEmbed e f) hfU g₁
    have hlhs_eq : (fun n ↦ (sys.triple.extCondExp
        ⟨univEmbed e f * (cesaroMean sys.extL1Op n g₁).1,
          (sys.triple.holder_lInfty_l1 hfU (cesaroMean sys.extL1Op n g₁).2).1⟩).1) =
        fun n ↦ univEmbed e (T (idealMul e f (cesaroMean sys.op n g))) := by
      funext n
      have hinner :
          (⟨univEmbed e f * (cesaroMean sys.extL1Op n g₁).1,
            (sys.triple.holder_lInfty_l1 hfU (cesaroMean sys.extL1Op n g₁).2).1⟩ :
            ↥sys.triple.l1Space) =
          sys.triple.l1Embed (idealMul e f (cesaroMean sys.op n g)) := by
        apply Subtype.ext
        change univEmbed e f * (cesaroMean sys.extL1Op n (sys.triple.l1Embed g)).1 =
          (sys.triple.l1Embed (idealMul e f (cesaroMean sys.op n g))).1
        rw [cesaroMean_extL1Op_l1Embed, sys.triple.coe_l1Embed, sys.triple.coe_l1Embed,
          univEmbed_idealMul e hf (cesaroMean_op_mem_principalOrderIdeal sys n hg)]
      rw [hinner, sys.triple.extCondExp_l1Embed, sys.triple.coe_l1Embed]
    have hrhs_eq :
        (sys.triple.extCondExp ⟨univEmbed e f, sys.lInftySpace_le_l1Space hfU⟩).1 *
            (sys.triple.extCondExp g₁).1 =
        univEmbed e (idealMul e (T f) (T g)) := by
      have hf_emb : (⟨univEmbed e f, sys.lInftySpace_le_l1Space hfU⟩ : ↥sys.triple.l1Space) =
          sys.triple.l1Embed f := Subtype.ext (sys.triple.coe_l1Embed f).symm
      change (sys.triple.extCondExp ⟨univEmbed e f, sys.lInftySpace_le_l1Space hfU⟩).1 *
          (sys.triple.extCondExp (sys.triple.l1Embed g)).1 =
        univEmbed e (idealMul e (T f) (T g))
      rw [hf_emb, sys.triple.extCondExp_l1Embed, sys.triple.extCondExp_l1Embed,
        sys.triple.coe_l1Embed, sys.triple.coe_l1Embed,
        univEmbed_idealMul e (map_mem_principalOrderIdeal sys.triple hf)
          (map_mem_principalOrderIdeal sys.triple hg)]
    rw [hlhs_eq, hrhs_eq] at hconv
    obtain ⟨rf, hrf0, hrf⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp hf
    obtain ⟨rg, hrg0, hrg⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp hg
    refine orderTendsto_of_univEmbed e (bnd := (2 * (rf * rg)) • e) (fun n ↦ ?_) hconv
    refine (riesz_abs_sub_le _ _).trans ((add_le_add
      (abs_map_le_smul sys.triple
        (abs_idealMul_le_smul he hrf0 hrg0 hrf
          (abs_cesaroMean_op_le_smul he sys.op sys.isLatticeHom_op sys.op_unit n hrg0 hrg)))
      (abs_idealMul_le_smul he hrf0 hrg0 (abs_map_le_smul sys.triple hrf)
        (abs_map_le_smul sys.triple hrg))).trans_eq (by rw [← add_smul, two_mul]))
  tfae_have 3 → 4 := fun hiii p q hp hq ↦
    hiii p (hp.mem_principalOrderIdeal sys.triple.nonneg_unit)
      q (hq.mem_principalOrderIdeal sys.triple.nonneg_unit)
  tfae_have 3 → 5 := fun hiii f hf ↦ hiii f hf f hf
  tfae_have 5 → 6 := fun hv p hp ↦ hv p (hp.mem_principalOrderIdeal sys.triple.nonneg_unit)
  tfae_have 4 → 5 := fun hiv _ hf ↦ theorem12_step_4_5 sys hiv hf
  tfae_have 6 → 1 := fun hvi ↦ sys.isErgodic_iff_forall_isFragment.mpr fun p hp hSp ↦ by
    have he : 0 ≤ e := sys.triple.nonneg_unit
    have hpI : p ∈ principalOrderIdeal e := hp.mem_principalOrderIdeal he
    have hconst : (fun n : ℕ ↦ T (idealMul e p (cesaroMean sys.op (n + 1) p))) = fun _ ↦ T p :=
      funext fun n ↦ by
        rw [cesaroMean_eq_self_of_mem_invariantSet (Nat.succ_ne_zero n) hSp,
          idealMul_eq_idealPosMul_of_nonneg he (hp.nonneg_of_nonneg he).1
            (hp.nonneg_of_nonneg he).1 hpI hpI,
          idealPosMul_fragment_self he hp]
    have hconv_shift := orderTendsto_shift_succ (hvi p hp)
    rw [hconst] at hconv_shift
    exact map_eq_self_of_isFragment_map sys.triple hp
      (isFragment_of_idealMul_self_eq_self he (map_mem_principalOrderIdeal sys.triple hpI)
        (hconv_shift.unique (orderTendsto_const (T p))))
  tfae_finish

/-- Ergodicity of `(E, T, S, e)` is equivalent to Cesàro product convergence
`T̂(f · Ŝ_n g) → T̂(f) · T̂(g)` for all `f ∈ L^\infty(T)` and `g ∈ L^1(T)`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_extCondExp_mul
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ (f : UniversalCompletion e sys.triple.nonneg_unit) (hf : f ∈ sys.triple.lInftySpace)
        (g : ↥sys.triple.l1Space),
        VectorLattice.OrderTendsto
          (fun n ↦ (sys.triple.extCondExp
            ⟨f * (cesaroMean sys.extL1Op n g).1,
              (sys.triple.holder_lInfty_l1 hf (cesaroMean sys.extL1Op n g).2).1⟩).1)
          ((sys.triple.extCondExp ⟨f, sys.lInftySpace_le_l1Space hf⟩).1 *
            (sys.triple.extCondExp g).1) :=
  (sys.theorem12_ergodic_tfae).out 1 2

/-- Ergodicity of `(E, T, S, e)` is equivalent to `T(f · S_n g) → T(f) · T(g)` for all
`f, g ∈ E_e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_principalOrderIdeal_orderTendsto_map_idealMul
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ f ∈ VectorLattice.principalOrderIdeal e, ∀ g ∈ VectorLattice.principalOrderIdeal e,
        VectorLattice.OrderTendsto
          (fun n ↦ T (VectorLattice.idealMul e f (cesaroMean sys.op n g)))
          (VectorLattice.idealMul e (T f) (T g)) :=
  (sys.theorem12_ergodic_tfae).out 1 3

/-- Ergodicity of `(E, T, S, e)` is equivalent to `T(p · S_n q) → T(p) · T(q)` for all
fragments `p, q` of `e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ p q : E, VectorLattice.IsFragment p e → VectorLattice.IsFragment q e →
        VectorLattice.OrderTendsto
          (fun n ↦ T (VectorLattice.idealMul e p (cesaroMean sys.op n q)))
          (VectorLattice.idealMul e (T p) (T q)) :=
  (sys.theorem12_ergodic_tfae).out 1 4

/-- Ergodicity of `(E, T, S, e)` is equivalent to `T(f · S_n f) → (T f)^2` for all `f ∈ E_e`. -/
theorem
    CondExpPreservingSystem.isErgodic_iff_forall_principalOrderIdeal_orderTendsto_map_idealMul_self
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ f ∈ VectorLattice.principalOrderIdeal e,
        VectorLattice.OrderTendsto
          (fun n ↦ T (VectorLattice.idealMul e f (cesaroMean sys.op n f)))
          (VectorLattice.idealMul e (T f) (T f)) :=
  (sys.theorem12_ergodic_tfae).out 1 5

/-- Ergodicity of `(E, T, S, e)` is equivalent to `T(p · S_n p) → (T p)^2` for all fragments `p`
of `e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_isFragment_orderTendsto_map_idealMul_self
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ p : E, VectorLattice.IsFragment p e →
        VectorLattice.OrderTendsto
          (fun n ↦ T (VectorLattice.idealMul e p (cesaroMean sys.op n p)))
          (VectorLattice.idealMul e (T p) (T p)) :=
  (sys.theorem12_ergodic_tfae).out 1 6

end ErgodicEquivalences

/-! ### Non-Vacuity Witness on `Fin 2 → ℝ` -/

section Fin2Witness

/-- Non-vacuity witness: on `fin2SwapSystem`, `avgFin2 (f · S_n g)` order-converges to
`avgFin2 f · avgFin2 g` for all `f, g ∈ principalOrderIdeal (fun _ ↦ 1)`. -/
theorem fin2SwapSystem_orderTendsto_map_idealMul :
    ∀ f ∈ VectorLattice.principalOrderIdeal (fun _ : Fin 2 ↦ (1 : ℝ)),
      ∀ g ∈ VectorLattice.principalOrderIdeal (fun _ : Fin 2 ↦ (1 : ℝ)),
        VectorLattice.OrderTendsto
          (fun n ↦ VectorLattice.avgFin2
            (VectorLattice.idealMul (fun _ : Fin 2 ↦ (1 : ℝ)) f (cesaroMean fin2SwapSystem.op n g)))
          (VectorLattice.idealMul (fun _ : Fin 2 ↦ (1 : ℝ))
            (VectorLattice.avgFin2 f) (VectorLattice.avgFin2 g)) :=
  fin2SwapSystem.isErgodic_iff_forall_principalOrderIdeal_orderTendsto_map_idealMul.mp
    fin2SwapSystem_isErgodic

end Fin2Witness

end Papers.arxiv_2312_12454
