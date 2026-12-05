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
public import PaperLib.Probability.Ergodic.Riesz.LInftyIdentification

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isometry of Conditional Expectation Preserving Operators on $L^q(T)$

This module formalizes Section 5 (Theorem `\label{LL}`) of Azouzi and Masmoudi
(`arXiv:2312.12454`), proving that for any conditional expectation preserving system
`(E, T, S, e)` and any exponent `q ∈ [1, ∞]`, the extended operator `Ŝ` leaves `L^q(T)`
invariant and is an isometry for the vector-valued `L^q(T)` norm `‖·‖_{T, q}` under standard
Lean axioms:

1. **Nested $L^q(T) \subseteq L^1(T)$ embeddings (`CondExpPreservingSystem.lpSpace_le_l1Space`,
   `CondExpPreservingSystem.lInftySpace_le_l1Space`)**:
   for `1 ≤ q`, `sys.triple.lpSpace q ≤ sys.triple.l1Space` (via Young's inequality
   `VectorLattice.mul_le_young_univ` for `1 < q`), and
   `sys.triple.lInftySpace ≤ sys.triple.l1Space`.
2. **Commutation of `extL1ConeOp` with `univRpow`
   (`CondExpPreservingSystem.extL1ConeOp_univRpow`)**:
   stepwise approximation from fragments of `e` to `e`-step functions, bounded nonnegative
   elements via Freudenthal's theorem, and general elements of `L^q(T)_+` via monotone
   truncation, proving `(S₊ u)^q = S₊(u^q)` and `T̂₊((S₊ u)^q) = T̂₊(u^q)`.
3. **Isometry on $L^q(T)$ for $q \in [1, \infty)$ (`CondExpPreservingSystem.op_mem_lpSpace`,
   `CondExpPreservingSystem.extLpOp`, `CondExpPreservingSystem.lpNorm_extL1Op_eq`,
   `CondExpPreservingSystem.lpNorm_extLpOp_eq`)**:
   invariance of `sys.triple.lpSpace q` under `sys.extL1Op`, the induced linear endomorphism
   `extLpOp`, and preservation of `sys.triple.lpNorm q`.
4. **Isometry on $L^\infty(T)$ (`CondExpPreservingSystem.op_mem_lInftySpace`,
   `CondExpPreservingSystem.extLInftyOp`, `CondExpPreservingSystem.lInftyNorm_extL1Op_eq`,
   `CondExpPreservingSystem.lInftyNorm_extLInftyOp_eq`)**:
   invariance of `sys.triple.lInftySpace` under `sys.extL1Op`, the induced linear endomorphism
   `extLInftyOp`, and preservation of `sys.triple.lInftyNorm` deduced from the `1 < q < ∞` case
   via `VectorLattice.ConditionalRieszTriple.eq_of_lpNorm_eq`.
5. **Non-vacuity witness (`fin2SwapSystem`)**: instantiation of the `L^q(T)` and `L^\infty(T)`
   invariance and isometry results on `fin2SwapSystem`.

## Main declarations

* `CondExpPreservingSystem.lpSpace_le_l1Space`, `CondExpPreservingSystem.lInftySpace_le_l1Space`
* `CondExpPreservingSystem.extL1ConeOp_univRpow`
* `CondExpPreservingSystem.op_mem_lpSpace`, `CondExpPreservingSystem.extLpOp`,
  `CondExpPreservingSystem.coe_extLpOp`, `CondExpPreservingSystem.lpNorm_extL1Op_eq`,
  `CondExpPreservingSystem.lpNorm_extLpOp_eq`
* `CondExpPreservingSystem.op_mem_lInftySpace`, `CondExpPreservingSystem.extLInftyOp`,
  `CondExpPreservingSystem.coe_extLInftyOp`, `CondExpPreservingSystem.lInftyNorm_extL1Op_eq`,
  `CondExpPreservingSystem.lInftyNorm_extLInftyOp_eq`
* `fin2SwapSystem_op_mem_lpSpace`, `fin2SwapSystem_lpNorm_extLpOp`,
  `fin2SwapSystem_lInftyNorm_extLInftyOp`

## Source correspondence

* `\label{LL}` (Theorem 11, Section 5 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.op_mem_lpSpace`, `CondExpPreservingSystem.extLpOp`,
  `CondExpPreservingSystem.lpNorm_extL1Op_eq`, `CondExpPreservingSystem.lpNorm_extLpOp_eq`,
  `CondExpPreservingSystem.op_mem_lInftySpace`, `CondExpPreservingSystem.extLInftyOp`,
  `CondExpPreservingSystem.lInftyNorm_extL1Op_eq`,
  `CondExpPreservingSystem.lInftyNorm_extLInftyOp_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_12454

open VectorLattice

section OrderHelpers

private lemma isLUB_of_monotone_nat_of_isOrderContinuous
    {X Y : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {φ : X →ₗ[ℝ] Y} (hφ_cont : IsOrderContinuous φ) (hφ_mono : Monotone φ)
    {u : ℕ → X} (hu_mono : Monotone u) {a : X} (hlub : IsLUB (Set.range u) a) :
    IsLUB (Set.range fun n ↦ φ (u n)) (φ a) := by
  let u' : ULift ℕ → X := fun n ↦ u n.down
  have ht : OrderTendsto u' a := by
    refine ⟨Set.range fun n : ℕ ↦ a - u n, ⟨a - u 0, 0, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨a - u (max m n), ⟨max m n, rfl⟩,
        sub_le_sub_left (hu_mono (le_max_left m n)) a,
        sub_le_sub_left (hu_mono (le_max_right m n)) a⟩
    · rintro _ ⟨n, rfl⟩
      exact sub_nonneg.mpr (hlub.1 ⟨n, rfl⟩)
    · intro w hw
      have hub : a - w ∈ upperBounds (Set.range u) := by
        rintro _ ⟨n, rfl⟩
        exact le_sub_comm.mp (hw ⟨n, rfl⟩)
      have h1 := sub_le_sub_left (hlub.2 hub) a
      rwa [sub_sub_cancel, sub_self] at h1
    · rintro _ ⟨n₀, rfl⟩
      refine ⟨⟨n₀⟩, fun n hn ↦ ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlub.1 ⟨n.down, rfl⟩))]
      exact sub_le_sub_left (hu_mono hn) a
  have hφt := hφ_cont u' a ht
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hφ_mono (hlub.1 ⟨n, rfl⟩), fun w hw ↦ ?_⟩
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := hφt
  refine sub_nonpos.mp (hglb.2 fun s hs ↦ ?_)
  obtain ⟨⟨n₀⟩, hn₀⟩ := hbound s hs
  have h1 : φ a - w ≤ φ a - φ (u n₀) := sub_le_sub_left (hw ⟨n₀, rfl⟩) _
  have h2 : φ a - φ (u n₀) ≤ |φ (u' ⟨n₀⟩) - φ a| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  exact (h1.trans h2).trans (hn₀ ⟨n₀⟩ le_rfl)

private lemma directedOn_range_of_monotone {α β : Type*} [SemilatticeSup α]
    [Preorder β] {f : α → β} (hf : Monotone f) :
    DirectedOn (· ≤ ·) (Set.range f) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨f (i ⊔ j), ⟨i ⊔ j, rfl⟩, hf le_sup_left, hf le_sup_right⟩

private lemma isFragment_univEmbed {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e p : E} [IsWeakOrderUnit e] (hp : IsFragment p e) :
    IsFragment (univEmbed e p) 1 := by
  rw [isFragment_iff]
  have hsub : (1 : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) - univEmbed e p =
      univEmbed e (e - p) := by
    rw [map_sub, univEmbed_unit e]
  rw [hsub]
  exact (isLatticeHom_univEmbed e).map_disjoint hp

private lemma isFragment_op_of_isFragment {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    {p : E} (hp : IsFragment p e) :
    IsFragment (sys.op p) e := by
  rw [isFragment_iff]
  have hsub : e - sys.op p = sys.op (e - p) := by
    rw [map_sub, sys.op_unit]
  rw [hsub]
  exact sys.isLatticeHom_op.map_disjoint hp

end OrderHelpers

/-! ### Embeddings $L^q(T) \subseteq L^1(T)$ and $L^\infty(T) \subseteq L^1(T)$ -/

section Embeddings

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- For every `1 ≤ q`, `sys.triple.lpSpace q ≤ sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.lpSpace_le_l1Space {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q) :
    sys.triple.lpSpace q ≤ sys.triple.l1Space := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · rw [sys.triple.lpSpace_one_eq]
  · have h1 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ 1 :=
      instIsWeakOrderUnitOneUniversalCompletion.nonneg
    have hq_sub : 0 < q - 1 := sub_pos.mpr hq_gt
    have hq0 : 0 < q := zero_lt_one.trans hq_gt
    let q' : ℝ := q / (q - 1)
    have hq' : 1 < q' := by
      dsimp only [q']
      rw [one_lt_div hq_sub]
      linarith
    have hq'0 : 0 < q' := zero_lt_one.trans hq'
    have hconj : q⁻¹ + q'⁻¹ = 1 := by
      dsimp only [q']
      field_simp
      ring
    have h1_mem : (1 : UniversalCompletion e sys.triple.nonneg_unit) ∈ sys.triple.l1Cone := by
      rw [← univEmbed_unit e]
      exact sys.triple.univEmbed_mem_l1Cone sys.triple.nonneg_unit
    intro f hf
    rw [sys.triple.mem_lpSpace_iff hq] at hf
    rw [sys.triple.mem_l1Space_iff]
    have hyoung := mul_le_young_univ sys.triple.nonneg_unit (abs_nonneg f) h1 hq_gt hq' hconj
    rw [mul_one, univRpow_fragment sys.triple.nonneg_unit (isFragment_self 1) hq'0] at hyoung
    have hsum_mem : q⁻¹ • univRpow e |f| q +
        q'⁻¹ • (1 : UniversalCompletion e sys.triple.nonneg_unit) ∈ sys.triple.l1Cone :=
      (sys.triple.extCondExpPos_add
        (sys.triple.extCondExpPos_smul (inv_nonneg.mpr hq0.le) hf).1
        (sys.triple.extCondExpPos_smul (inv_nonneg.mpr hq'0.le) h1_mem).1).1
    exact sys.triple.mem_l1Cone_of_nonneg_of_le (abs_nonneg f) hyoung hsum_mem

/-- Inclusion `sys.triple.lInftySpace ≤ sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.lInftySpace_le_l1Space {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.triple.lInftySpace ≤ sys.triple.l1Space := by
  rw [← sys.triple.lpSpace_one_eq]
  exact sys.triple.lInftySpace_le_lpSpace le_rfl

end Embeddings

/-! ### Commutation of `extL1ConeOp` with `univRpow` and `extCondExpPos` -/

section PowerCommutation

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private theorem CondExpPreservingSystem.extL1ConeOp_univRpow_step {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) [IsWeakOrderUnit e]
    {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    (p : Fin k → E) (hp : ∀ i, IsFragment (p i) e)
    (hdisj : ∀ i j, i ≠ j → Disjoint (p i) (p j)) (hsum : ∑ i, p i = e)
    {q : ℝ} (hq : 0 < q) :
    sys.extL1ConeOp (univRpow e (univEmbed e (∑ i, c i • p i)) q) =
      univRpow e (sys.extL1ConeOp (univEmbed e (∑ i, c i • p i))) q := by
  have he0 : 0 ≤ e := sys.triple.nonneg_unit
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ ((hp i).nonneg_of_nonneg he0).1
  have hSp_frag : ∀ i, IsFragment (sys.op (p i)) e := fun i ↦
    isFragment_op_of_isFragment sys (hp i)
  have hSp0 : ∀ i, 0 ≤ sys.op (p i) := fun i ↦ ((hSp_frag i).nonneg_of_nonneg he0).1
  have hup_frag : ∀ i, IsFragment (univEmbed e (p i)) 1 := fun i ↦ isFragment_univEmbed (hp i)
  have hup_disj : ∀ i j, i ≠ j → Disjoint (univEmbed e (p i)) (univEmbed e (p j)) :=
    fun i j hij ↦ (isLatticeHom_univEmbed e).map_disjoint (hdisj i j hij)
  have hup_sum : ∑ i, univEmbed e (p i) = 1 := by
    rw [← map_sum, hsum, univEmbed_unit e]
  have huSp_frag : ∀ i, IsFragment (univEmbed e (sys.op (p i))) 1 := fun i ↦
    isFragment_univEmbed (hSp_frag i)
  have huSp_disj : ∀ i j, i ≠ j →
      Disjoint (univEmbed e (sys.op (p i))) (univEmbed e (sys.op (p j))) :=
    fun i j hij ↦
      (isLatticeHom_univEmbed e).map_disjoint (sys.isLatticeHom_op.map_disjoint (hdisj i j hij))
  have huSp_sum : ∑ i, univEmbed e (sys.op (p i)) = 1 := by
    rw [← map_sum, ← map_sum, hsum, sys.op_unit, univEmbed_unit e]
  have h_emb_x : univEmbed e (∑ i, c i • p i) = ∑ i, c i • univEmbed e (p i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have h_pow_x : univRpow e (univEmbed e (∑ i, c i • p i)) q =
      univEmbed e (∑ i, (c i ^ q) • p i) := by
    rw [h_emb_x, univRpow_step_fn he0 c hc _ hup_frag hup_disj hup_sum hq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have hnonneg_pow : 0 ≤ ∑ i, (c i ^ q) • p i :=
    Finset.sum_nonneg fun i _ ↦ smul_nonneg (Real.rpow_nonneg (hc i) q) (hp0 i)
  have h_lhs : sys.extL1ConeOp (univRpow e (univEmbed e (∑ i, c i • p i)) q) =
      univEmbed e (∑ i, (c i ^ q) • sys.op (p i)) := by
    rw [h_pow_x, sys.extL1ConeOp_univEmbed hnonneg_pow,
      map_sum (univEmbed e), map_sum sys.op, map_sum (univEmbed e)]
    congr 1; funext i; rw [map_smul]
  have h_Sx : sys.extL1ConeOp (univEmbed e (∑ i, c i • p i)) =
      ∑ i, c i • univEmbed e (sys.op (p i)) := by
    rw [sys.extL1ConeOp_univEmbed (Finset.sum_nonneg fun i _ ↦ smul_nonneg (hc i) (hp0 i)),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul]
  have h_rhs : univRpow e (sys.extL1ConeOp (univEmbed e (∑ i, c i • p i))) q =
      univEmbed e (∑ i, (c i ^ q) • sys.op (p i)) := by
    rw [h_Sx, univRpow_step_fn he0 c hc _ huSp_frag huSp_disj huSp_sum hq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  exact h_lhs.trans h_rhs.symm

private theorem CondExpPreservingSystem.extL1ConeOp_univRpow_of_mem_principalOrderIdeal
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    {u : UniversalCompletion e sys.triple.nonneg_unit} (hu0 : 0 ≤ u)
    (huI : u ∈ principalOrderIdeal (1 : UniversalCompletion e sys.triple.nonneg_unit))
    {q : ℝ} (hq : 0 < q) :
    sys.extL1ConeOp (univRpow e u q) = univRpow e (sys.extL1ConeOp u) q := by
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have he0 : 0 ≤ e := sys.triple.nonneg_unit
  have h1 : (0 : UniversalCompletion e he0) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨x, ⟨hxI, hx_eq⟩, _⟩ := principalOrderIdeal_one_eq_range e huI
  have hx0 : 0 ≤ x := inf_eq_left.mp (univEmbed_injective e
    (by rw [(isLatticeHom_univEmbed e).map_inf, hx_eq, map_zero, inf_eq_left.mpr hu0]))
  have hu_l1 : u ∈ sys.triple.l1Cone := by
    rw [← hx_eq]
    exact sys.triple.univEmbed_mem_l1Cone hx0
  have huq_l1 : univRpow e u q ∈ sys.triple.l1Cone := by
    obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp huI
    rw [abs_of_nonneg hu0] at hr
    have hpow_le : univRpow e u q ≤ (r ^ q) • (1 : UniversalCompletion e he0) :=
      (univRpow_mono he0 hu0 hr hq).trans_eq
        (by rw [univRpow_smul he0 hr0 h1 hq, univRpow_fragment he0 (isFragment_self 1) hq])
    have h1_mem : (1 : UniversalCompletion e he0) ∈ sys.triple.l1Cone := by
      rw [← univEmbed_unit e]
      exact sys.triple.univEmbed_mem_l1Cone he0
    exact sys.triple.mem_l1Cone_of_nonneg_of_le (univRpow_nonneg he0 hu0 hq) hpow_le
      (sys.triple.extCondExpPos_smul (Real.rpow_nonneg hr0 q) h1_mem).1
  let xm : ℕ → E := fun m ↦ freudenthalStep e x m
  let um : ℕ → UniversalCompletion e he0 := fun m ↦ univEmbed e (xm m)
  have hxm0 : ∀ m, 0 ≤ xm m := fun m ↦ freudenthalStep_nonneg he0 x m
  have hum0 : ∀ m, 0 ≤ um m := fun m ↦ (isLatticeHom_univEmbed e).nonneg_of_nonneg (hxm0 m)
  have hum_mono : Monotone um := fun _ _ hmn ↦
    (isLatticeHom_univEmbed e).monotone (freudenthalStep_mono he0 x hmn)
  have hum_l1 : ∀ m, um m ∈ sys.triple.l1Cone := fun m ↦
    sys.triple.univEmbed_mem_l1Cone (hxm0 m)
  have hum_lub : IsLUB (Set.range um) u :=
    hx_eq ▸ isLUB_of_monotone_nat_of_isOrderContinuous
      (isOrderContinuous_univEmbed e) (isLatticeHom_univEmbed e).monotone
      (freudenthalStep_mono he0 x) (isLUB_freudenthalStep sys.triple.isWeakOrderUnit hx0)
  have hum_rpow_l1 : ∀ m, univRpow e (um m) q ∈ sys.triple.l1Cone := fun m ↦
    sys.triple.mem_l1Cone_of_nonneg_of_le (univRpow_nonneg he0 (hum0 m) hq)
      (univRpow_mono he0 (hum0 m) (hum_lub.1 ⟨m, rfl⟩) hq) huq_l1
  have hum_rpow_dir : DirectedOn (· ≤ ·) (Set.range fun m ↦ univRpow e (um m) q) :=
    directedOn_range_of_monotone fun _ _ hmn ↦ univRpow_mono he0 (hum0 _) (hum_mono hmn) hq
  have hlub_lhs : IsLUB (Set.range fun m ↦ sys.extL1ConeOp (univRpow e (um m) q))
      (sys.extL1ConeOp (univRpow e u q)) :=
    sys.extL1ConeOp_orderContinuous_below hum_rpow_dir hum_rpow_l1
      (univRpow_orderContinuous_below he0 hq hum0 hum_lub) huq_l1
  have hlub_rhs : IsLUB (Set.range fun m ↦ univRpow e (sys.extL1ConeOp (um m)) q)
      (univRpow e (sys.extL1ConeOp u) q) :=
    univRpow_orderContinuous_below he0 hq
      (fun m ↦ (sys.extCondExpPos_extL1ConeOp (hum_l1 m)).1.1)
      (sys.extL1ConeOp_orderContinuous_below (directedOn_range_of_monotone hum_mono)
        hum_l1 hum_lub hu_l1)
  have hstep_eq : (fun m ↦ sys.extL1ConeOp (univRpow e (um m) q)) =
      fun m ↦ univRpow e (sys.extL1ConeOp (um m)) q := by
    funext m
    obtain ⟨k, c, p, hc, hp, hdisj, hsum, hstep⟩ := freudenthalStep_isStep he0 x m
    dsimp only [um, xm]
    rw [hstep]
    exact sys.extL1ConeOp_univRpow_step c hc p hp hdisj hsum hq
  rw [hstep_eq] at hlub_lhs
  exact hlub_lhs.unique hlub_rhs

/-- For `1 ≤ q` and `0 ≤ u` with `univRpow e u q ∈ sys.triple.l1Cone`, `sys.extL1ConeOp` commutes
with `univRpow e · q`, preserves `L^q(T)_+`, and preserves `extCondExpPos (univRpow e u q)`. -/
theorem CondExpPreservingSystem.extL1ConeOp_univRpow {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q)
    {u : UniversalCompletion e sys.triple.nonneg_unit} (hu0 : 0 ≤ u)
    (huq : univRpow e u q ∈ sys.triple.l1Cone) :
    sys.extL1ConeOp (univRpow e u q) = univRpow e (sys.extL1ConeOp u) q ∧
      univRpow e (sys.extL1ConeOp u) q ∈ sys.triple.l1Cone ∧
      sys.triple.extCondExpPos (univRpow e (sys.extL1ConeOp u) q) =
        sys.triple.extCondExpPos (univRpow e u q) := by
  have he0 : 0 ≤ e := sys.triple.nonneg_unit
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he0) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he0) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h1I :
      (1 : UniversalCompletion e he0) ∈ principalOrderIdeal (1 : UniversalCompletion e he0) :=
    mem_principalOrderIdeal_self _
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hu_lp : u ∈ sys.triple.lpSpace q := by
    rw [sys.triple.mem_lpSpace_iff hq, abs_of_nonneg hu0]
    exact huq
  have hu_l1 : u ∈ sys.triple.l1Cone := by
    have hmem := sys.lpSpace_le_l1Space hq hu_lp
    rw [sys.triple.mem_l1Space_iff, abs_of_nonneg hu0] at hmem
    exact hmem
  let un : ℕ → UniversalCompletion e he0 := fun n ↦ u ⊓ ((n : ℝ) • 1)
  have hun0 : ∀ n, 0 ≤ un n := fun n ↦
    le_inf hu0 (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
  have hunI : ∀ n, un n ∈ principalOrderIdeal (1 : UniversalCompletion e he0) := fun n ↦
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le (hun0 n) inf_le_right
      ((principalOrderIdeal _).smul_mem _ h1I)
  have hun_mono : Monotone un := fun _ _ hmn ↦
    inf_le_inf_left u (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) h1)
  have hun_l1 : ∀ n, un n ∈ sys.triple.l1Cone := fun n ↦
    sys.triple.mem_l1Cone_of_nonneg_of_le (hun0 n) inf_le_left hu_l1
  have hun_lub : IsLUB (Set.range un) u := by
    have hnsmul := instIsWeakOrderUnitOneUniversalCompletion.isLUB_inf_nsmul hu0
    have heq_seq : (fun n : ℕ ↦ u ⊓ n • (1 : UniversalCompletion e he0)) = un :=
      funext fun n ↦ by
        dsimp only [un]
        rw [Nat.cast_smul_eq_nsmul ℝ n (1 : UniversalCompletion e he0)]
    rwa [heq_seq] at hnsmul
  have hun_rpow_l1 : ∀ n, univRpow e (un n) q ∈ sys.triple.l1Cone := fun n ↦
    sys.triple.mem_l1Cone_of_nonneg_of_le (univRpow_nonneg he0 (hun0 n) hq0)
      (univRpow_mono he0 (hun0 n) inf_le_left hq0) huq
  have hun_rpow_dir : DirectedOn (· ≤ ·) (Set.range fun n ↦ univRpow e (un n) q) :=
    directedOn_range_of_monotone fun _ _ hmn ↦ univRpow_mono he0 (hun0 _) (hun_mono hmn) hq0
  have hlub_lhs : IsLUB (Set.range fun n ↦ sys.extL1ConeOp (univRpow e (un n) q))
      (sys.extL1ConeOp (univRpow e u q)) :=
    sys.extL1ConeOp_orderContinuous_below hun_rpow_dir hun_rpow_l1
      (univRpow_orderContinuous_below he0 hq0 hun0 hun_lub) huq
  have hlub_rhs : IsLUB (Set.range fun n ↦ univRpow e (sys.extL1ConeOp (un n)) q)
      (univRpow e (sys.extL1ConeOp u) q) :=
    univRpow_orderContinuous_below he0 hq0
      (fun n ↦ (sys.extCondExpPos_extL1ConeOp (hun_l1 n)).1.1)
      (sys.extL1ConeOp_orderContinuous_below (directedOn_range_of_monotone hun_mono)
        hun_l1 hun_lub hu_l1)
  have htrunc_eq : (fun n ↦ sys.extL1ConeOp (univRpow e (un n) q)) =
      fun n ↦ univRpow e (sys.extL1ConeOp (un n)) q :=
    funext fun n ↦ sys.extL1ConeOp_univRpow_of_mem_principalOrderIdeal (hun0 n) (hunI n) hq0
  rw [htrunc_eq] at hlub_lhs
  have hcomm : sys.extL1ConeOp (univRpow e u q) = univRpow e (sys.extL1ConeOp u) q :=
    hlub_lhs.unique hlub_rhs
  have hcone := sys.extCondExpPos_extL1ConeOp huq
  refine ⟨hcomm, ?_, ?_⟩
  · rw [← hcomm]
    exact hcone.1
  · rw [← hcomm]
    exact hcone.2

end PowerCommutation

/-! ### Theorem `\label{LL}` for $q \in [1, \infty)$ -/

section LpIsometryFinite

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private theorem CondExpPreservingSystem.abs_coe_extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    |(sys.extL1Op f).1| = sys.extL1ConeOp |f.1| := by
  have habs_val : (|f| : ↥sys.triple.l1Space).1 = |f.1| := rfl
  have habs_op : |(sys.extL1Op f).1| = (|sys.extL1Op f| : ↥sys.triple.l1Space).1 := rfl
  rw [habs_op, ← sys.isLatticeHom_extL1Op.map_abs f,
    sys.coe_extL1Op_of_nonneg (abs_nonneg f), habs_val]

/-- `L^q(T)` is invariant under `sys.extL1Op` for every `1 ≤ q`
(Theorem `\label{LL}` of `arXiv:2312.12454`, case `q < ∞`). -/
theorem CondExpPreservingSystem.op_mem_lpSpace {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q)
    {x : UniversalCompletion e sys.triple.nonneg_unit} (hx : x ∈ sys.triple.lpSpace q) :
    (sys.extL1Op ⟨x, sys.lpSpace_le_l1Space hq hx⟩).1 ∈ sys.triple.lpSpace q := by
  rw [sys.triple.mem_lpSpace_iff hq] at hx ⊢
  rw [sys.abs_coe_extL1Op]
  exact (sys.extL1ConeOp_univRpow hq (abs_nonneg x) hx).2.1

/-- Linear endomorphism of `L^q(T)` (`1 ≤ q`) induced by `sys.extL1Op`. -/
@[expose] noncomputable def CondExpPreservingSystem.extLpOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q) :
    ↥(sys.triple.lpSpace q) →ₗ[ℝ] ↥(sys.triple.lpSpace q) where
  toFun x := ⟨(sys.extL1Op ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩).1, sys.op_mem_lpSpace hq x.2⟩
  map_add' x y := by
    apply Subtype.ext
    have hxy : (⟨(x + y).1, sys.lpSpace_le_l1Space hq (x + y).2⟩ : ↥sys.triple.l1Space) =
        ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩ + ⟨y.1, sys.lpSpace_le_l1Space hq y.2⟩ := rfl
    change (sys.extL1Op ⟨(x + y).1, sys.lpSpace_le_l1Space hq (x + y).2⟩).1 =
      (sys.extL1Op ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩).1 +
        (sys.extL1Op ⟨y.1, sys.lpSpace_le_l1Space hq y.2⟩).1
    rw [hxy, map_add]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    have hrx : (⟨(r • x).1, sys.lpSpace_le_l1Space hq (r • x).2⟩ : ↥sys.triple.l1Space) =
        r • ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩ := rfl
    change (sys.extL1Op ⟨(r • x).1, sys.lpSpace_le_l1Space hq (r • x).2⟩).1 =
      r • (sys.extL1Op ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩).1
    rw [hrx, map_smul]
    rfl

/-- Underlying element of `sys.extLpOp hq x` in `UniversalCompletion`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.coe_extLpOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q)
    (x : ↥(sys.triple.lpSpace q)) :
    ((sys.extLpOp hq x : ↥(sys.triple.lpSpace q)) :
      UniversalCompletion e sys.triple.nonneg_unit) =
      (sys.extL1Op ⟨x.1, sys.lpSpace_le_l1Space hq x.2⟩).1 :=
  rfl

/-- `sys.extL1Op` is an isometry for `sys.triple.lpNorm q` for every `1 ≤ q`
(Theorem `\label{LL}` of `arXiv:2312.12454`, case `q < ∞`). -/
theorem CondExpPreservingSystem.lpNorm_extL1Op_eq {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q)
    {x : UniversalCompletion e sys.triple.nonneg_unit} (hx : x ∈ sys.triple.lpSpace q) :
    sys.triple.lpNorm q (sys.extL1Op ⟨x, sys.lpSpace_le_l1Space hq hx⟩).1 =
      sys.triple.lpNorm q x := by
  have hx_lp : x ∈ sys.triple.lpSpace q := hx
  rw [sys.triple.mem_lpSpace_iff hq] at hx
  rw [sys.triple.lpNorm_def, sys.triple.lpNorm_def, sys.abs_coe_extL1Op,
    (sys.extL1ConeOp_univRpow hq (abs_nonneg x) hx).2.2]

/-- Bundled `L^q(T)` isometry statement for `sys.extLpOp hq` (`1 ≤ q`). -/
theorem CondExpPreservingSystem.lpNorm_extLpOp_eq {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {q : ℝ} (hq : 1 ≤ q)
    (x : ↥(sys.triple.lpSpace q)) :
    sys.triple.lpNorm q (sys.extLpOp hq x).1 = sys.triple.lpNorm q x.1 :=
  sys.lpNorm_extL1Op_eq hq x.2

end LpIsometryFinite

/-! ### Theorem `\label{LL}` for $q = \infty$ -/

section LInftyIsometry

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- `L^\infty(T)` is invariant under `sys.extL1Op`
(Theorem `\label{LL}` of `arXiv:2312.12454`, case `q = ∞`). -/
theorem CondExpPreservingSystem.op_mem_lInftySpace {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {x : UniversalCompletion e sys.triple.nonneg_unit} (hx : x ∈ sys.triple.lInftySpace) :
    (sys.extL1Op ⟨x, sys.lInftySpace_le_l1Space hx⟩).1 ∈ sys.triple.lInftySpace := by
  obtain ⟨u, huR, hxu⟩ := (sys.triple.mem_lInftySpace_iff).mp hx
  have hu_fix : sys.extL1Op u = u := by
    simpa only [CondExpPreservingSystem.extL1System_op] using
      sys.extL1System.op_eq_self_of_mem_range huR
  let x₁ : ↥sys.triple.l1Space := ⟨x, sys.lInftySpace_le_l1Space hx⟩
  have hx₁_le : |x₁| ≤ u := Subtype.mk_le_mk.mpr hxu
  have hop_le : |sys.extL1Op x₁| ≤ u := by
    calc |sys.extL1Op x₁|
        = sys.extL1Op |x₁| := (sys.isLatticeHom_extL1Op.map_abs x₁).symm
      _ ≤ sys.extL1Op u := sys.isLatticeHom_extL1Op.monotone hx₁_le
      _ = u := hu_fix
  exact (sys.triple.mem_lInftySpace_iff).mpr ⟨u, huR, Subtype.mk_le_mk.mp hop_le⟩

/-- Linear endomorphism of `L^\infty(T)` induced by `sys.extL1Op`. -/
@[expose] noncomputable def CondExpPreservingSystem.extLInftyOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    ↥sys.triple.lInftySpace →ₗ[ℝ] ↥sys.triple.lInftySpace where
  toFun x := ⟨(sys.extL1Op ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩).1, sys.op_mem_lInftySpace x.2⟩
  map_add' x y := by
    apply Subtype.ext
    have hxy : (⟨(x + y).1, sys.lInftySpace_le_l1Space (x + y).2⟩ : ↥sys.triple.l1Space) =
        ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩ + ⟨y.1, sys.lInftySpace_le_l1Space y.2⟩ := rfl
    change (sys.extL1Op ⟨(x + y).1, sys.lInftySpace_le_l1Space (x + y).2⟩).1 =
      (sys.extL1Op ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩).1 +
        (sys.extL1Op ⟨y.1, sys.lInftySpace_le_l1Space y.2⟩).1
    rw [hxy, map_add]
    rfl
  map_smul' r x := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    have hrx : (⟨(r • x).1, sys.lInftySpace_le_l1Space (r • x).2⟩ : ↥sys.triple.l1Space) =
        r • ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩ := rfl
    change (sys.extL1Op ⟨(r • x).1, sys.lInftySpace_le_l1Space (r • x).2⟩).1 =
      r • (sys.extL1Op ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩).1
    rw [hrx, map_smul]
    rfl

/-- Underlying element of `sys.extLInftyOp x` in `UniversalCompletion`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.coe_extLInftyOp {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (x : ↥sys.triple.lInftySpace) :
    ((sys.extLInftyOp x : ↥sys.triple.lInftySpace) :
      UniversalCompletion e sys.triple.nonneg_unit) =
      (sys.extL1Op ⟨x.1, sys.lInftySpace_le_l1Space x.2⟩).1 :=
  rfl

/-- `sys.extL1Op` is an isometry for `sys.triple.lInftyNorm`
(Theorem `\label{LL}` of `arXiv:2312.12454`, case `q = ∞`). -/
theorem CondExpPreservingSystem.lInftyNorm_extL1Op_eq {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T)
    {x : UniversalCompletion e sys.triple.nonneg_unit} (hx : x ∈ sys.triple.lInftySpace) :
    sys.triple.lInftyNorm (sys.extL1Op ⟨x, sys.lInftySpace_le_l1Space hx⟩).1 =
      sys.triple.lInftyNorm x := by
  refine sys.triple.eq_of_lpNorm_eq (sys.op_mem_lInftySpace hx) hx fun q hq ↦ ?_
  exact sys.lpNorm_extL1Op_eq hq.le (sys.triple.lInftySpace_le_lpSpace hq.le hx)

/-- Bundled `L^\infty(T)` isometry statement for `sys.extLInftyOp`. -/
theorem CondExpPreservingSystem.lInftyNorm_extLInftyOp_eq {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (x : ↥sys.triple.lInftySpace) :
    sys.triple.lInftyNorm (sys.extLInftyOp x).1 = sys.triple.lInftyNorm x.1 :=
  sys.lInftyNorm_extL1Op_eq x.2

end LInftyIsometry

/-! ### Non-Vacuity Witness on `Fin 2 → ℝ` -/

section Fin2Witness

/-- Non-vacuity witness for `L^q(T)` invariance on `fin2SwapSystem`. -/
theorem fin2SwapSystem_op_mem_lpSpace {q : ℝ} (hq : 1 ≤ q)
    {x : UniversalCompletion (fun _ : Fin 2 ↦ (1 : ℝ)) fin2SwapSystem.triple.nonneg_unit}
    (hx : x ∈ fin2SwapSystem.triple.lpSpace q) :
    (fin2SwapSystem.extL1Op ⟨x, fin2SwapSystem.lpSpace_le_l1Space hq hx⟩).1 ∈
      fin2SwapSystem.triple.lpSpace q :=
  fin2SwapSystem.op_mem_lpSpace hq hx

/-- Non-vacuity witness for the `L^q(T)` isometry (`1 ≤ q`) on `fin2SwapSystem`. -/
theorem fin2SwapSystem_lpNorm_extLpOp {q : ℝ} (hq : 1 ≤ q)
    (x : ↥(fin2SwapSystem.triple.lpSpace q)) :
    fin2SwapSystem.triple.lpNorm q (fin2SwapSystem.extLpOp hq x).1 =
      fin2SwapSystem.triple.lpNorm q x.1 :=
  fin2SwapSystem.lpNorm_extLpOp_eq hq x

/-- Non-vacuity witness for the `L^\infty(T)` isometry on `fin2SwapSystem`. -/
theorem fin2SwapSystem_lInftyNorm_extLInftyOp
    (x : ↥fin2SwapSystem.triple.lInftySpace) :
    fin2SwapSystem.triple.lInftyNorm (fin2SwapSystem.extLInftyOp x).1 =
      fin2SwapSystem.triple.lInftyNorm x.1 :=
  fin2SwapSystem.lInftyNorm_extLInftyOp_eq x

end Fin2Witness

end Papers.arxiv_2312_12454
