module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Pintu Debnath and Sayan Goswami, "Combined exponential patterns in multiplicative IP* sets",
   arXiv:2310.18873 (v1), https://arxiv.org/abs/2310.18873. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2310_18873.Defs

/-!
# Combined Exponential and Finite-Product Patterns in Multiplicative `IP*` Sets

This module formalizes the main combined arithmetic-exponential theorems of Section 1 and
Subsection 2.1 of Pintu Debnath and Sayan Goswami, *"Combined exponential patterns in multiplicative
$IP^{\star}$ sets"* (`arXiv:2310.18873v1`), together with principal-ultrafilter counterexamples and
concrete co-infinite composite-number `MIP*` witnesses:

1. **Combined arithmetic-exponential theorems (`Set`)**:
   - Bergelson--Hindman's combined `FS ∪ FP` theorem (`Set.exists_sumSubsystem_fs_union_fp_subset`,
     `\label{aip}`).
   - Sisto's separate exponential-pattern theorem
     (`Set.IsInjMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo` and
     `Set.IsMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo`, `\label{mip}`).
   - Debnath--Goswami's joint exponential-and-product theorem
     (`Set.IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset`,
     `Set.IsInjMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`, and
     `Set.IsMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`, `\label{mipnew}`).
2. **Principal idempotent counterexamples and intended-domain non-vacuity (`Set`)**:
   - `Set.not_isInjMulIPSet_iff_exists_idempotent_pnat` and
     `Set.not_isInjMulIPStar_iff_forall_idempotent_pnat`: refutation of the unrestricted
     $E(\beta\mathbb{N}_+, \cdot)$ characterization of injective-sequence `MIP`/`MIP*` sets stated
     in lines 156–161, witnessed by the principal idempotent $\mathrm{pure}(1)$.
   - Non-degenerate intended-domain `MIP*` witnesses `Set.compositePNat` (`{n : ℕ+ | n ≠ 1 ∧
     ¬ Nat.Prime (n : ℕ)}`, proved `IsInjMulIPStar` in `Set.isInjMulIPStar_compositePNat`) and
     `insert 1 Set.compositePNat` (proved `IsMulIPStar` in
     `Set.isMulIPStar_insert_one_compositePNat`), both having infinite complement (all prime
     numbers, `Set.infinite_compl_insert_one_compositePNat` and `Set.infinite_compl_compositePNat`).

## Main declarations

- `Set.exists_sumSubsystem_fs_union_fp_subset`.
- `Set.IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset`,
  `Set.IsInjMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`,
  `Set.IsMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`.
- `Set.IsInjMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo`,
  `Set.IsMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo`.
- `Set.not_isInjMulIPSet_iff_exists_idempotent_pnat`,
  `Set.not_isInjMulIPStar_iff_forall_idempotent_pnat`.
- `Set.compositePNat`, `Set.isInjMulIPStar_compositePNat`,
  `Set.isMulIPStar_insert_one_compositePNat`, `Set.infinite_compl_insert_one_compositePNat`,
  `Set.infinite_compl_compositePNat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.18873v1`):
- Lines 156–161 (Stone--Čech `MIP`/`MIP*` characterization): repaired via
  `Set.isInjMulIPSet_iff_exists_remainder_idempotent` and
  `Set.isInjMulIPStar_iff_forall_remainder_idempotent` (`PaperLib`), with counterexamples
  `Set.not_isInjMulIPSet_iff_exists_idempotent_pnat` and
  `Set.not_isInjMulIPStar_iff_forall_idempotent_pnat`.
- `\label{aip}` (Theorem 1.1, lines 174–179): `Set.exists_sumSubsystem_fs_union_fp_subset`.
- `\label{mip}` (Theorem 1.3, lines 197–206):
  `Set.IsInjMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo`,
  `Set.IsMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo`.
- `\label{mipnew}` (Theorem 1.4, lines 214–218, proved in lines 228–283):
  `Set.IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset`,
  `Set.IsInjMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`,
  `Set.IsMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset`.
-/

@[expose] public section

open Filter Topology
open scoped Finset PaperLib.UltrafilterSemigroup

namespace Papers.arxiv_2310_18873

/-! ### 1. Combined arithmetic-exponential theorems -/

section MainTheorems

private lemma mem_Ioi_of_mem_remainderSet_pnat {u : Ultrafilter ℕ+}
    (hu : u ∈ Ultrafilter.remainderSet ℕ+) (M : ℕ+) : Set.Ioi M ∈ u := by
  have hcompl_fin : ((Set.Ioi M)ᶜ : Set ℕ+).Finite := by
    have hsub : ((Set.Ioi M)ᶜ : Set ℕ+) ⊆ (PNat.val ⁻¹' {k : ℕ | k ≤ (M : ℕ)}) := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hy
      exact hy
    exact ((Set.finite_le_nat (M : ℕ)).preimage PNat.coe_injective.injOn).subset hsub
  rcases Ultrafilter.mem_or_compl_mem u (Set.Ioi M) with hmem | hcmem
  · exact hmem
  · exact False.elim
      (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hu _ hcompl_fin hcmem)

private lemma strictMono_snoc_pnat {r : ℕ} {tuple : Fin (r + 1) → ℕ+} (hmono : StrictMono tuple)
    {a : ℕ+} (ha_gt : tuple (Fin.last r) < a) :
    StrictMono (Fin.snoc (α := fun _ ↦ ℕ+) tuple a) := by
  intro i j
  refine i.lastCases ?_ fun i' ↦ ?_
  · intro hij; exact absurd hij (not_lt_of_ge (Fin.le_last j))
  · refine j.lastCases ?_ fun j' ↦ ?_
    · intro _
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hmono.monotone (Fin.le_last i')).trans_lt ha_gt
    · intro hij
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- Bergelson--Hindman's combined finite-sums and finite-products theorem: for every additive
`IP*`-set `A : Set ℕ+` and every sequence `x : Stream' ℕ+`, there exists a sum subsystem `y` of `x`
such that `{s | Hindman.FS y s} ∪ {s | Hindman.FP y s} ⊆ A`. -/
theorem exists_sumSubsystem_fs_union_fp_subset {A : Set ℕ+} (hA : A.IsIPStar) (x : Stream' ℕ+) :
    ∃ y : Stream' ℕ+, Hindman.IsSumSubsystem x y ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A :=
  hA.exists_isSumSubsystem_fs_union_fp_subset x

/-- Debnath--Goswami's joint exponential-and-product theorem in sharpened strictly increasing form:
for every injective-sequence multiplicative `IP*`-set `A : Set ℕ+`, there exists a strictly
increasing sequence `x : Stream' ℕ+` with `2 ≤ x.get n` for all `n` such that
`{s | Hindman.FP x s} ∪ Hindman.expPatternOne x ∪ Hindman.expPatternTwo x ⊆ A`. -/
theorem IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset
    {A : Set ℕ+} (hA : A.IsInjMulIPStar) :
    ∃ x : Stream' ℕ+, StrictMono x ∧ (∀ n : ℕ, (2 : ℕ+) ≤ x.get n) ∧
      ({s : ℕ+ | Hindman.FP x s} ∪ expPatternOne x ∪ expPatternTwo x) ⊆ A := by
  obtain ⟨p, hp_cl, hp_idem, hp_rem⟩ :=
    Ultrafilter.exists_mem_closure_addIdempotentSet_and_mul_self_pnat
  have hAp : A ∈ p := Set.isInjMulIPStar_iff_forall_remainder_idempotent.mp hA p hp_rem hp_idem
  let Astar : Set ℕ+ := Ultrafilter.betaStar p A
  have hAstar_p : Astar ∈ p := Ultrafilter.betaStar_mem_of_isIdempotentElem hp_idem hAp
  have hAstar_sub : Astar ⊆ A := Ultrafilter.betaStar_subset p A
  have hshift_p : ∀ y ∈ Astar, Set.leftPreimageSet y Astar ∈ p :=
    fun y hy ↦ Ultrafilter.leftPreimageSet_betaStar_mem hp_idem hy
  have hex0 : (Astar ∩ Set.Ioi (1 : ℕ+)).Nonempty :=
    Ultrafilter.nonempty_of_mem
      (Filter.inter_mem hAstar_p (mem_Ioi_of_mem_remainderSet_pnat hp_rem 1))
  let x1 : ℕ+ := Classical.choose hex0
  have hx1_spec : x1 ∈ Astar ∧ (1 : ℕ+) < x1 := Classical.choose_spec hex0
  let State : ℕ → Type := fun r ↦
    { tuple : Fin (r + 1) → ℕ+ //
      StrictMono tuple ∧
      (∀ i, (2 : ℕ+) ≤ tuple i) ∧
      expPatternOneFin tuple ⊆ A ∧
      expPatternTwoFin tuple ⊆ A ∧
      (∀ y, Hindman.FPFin tuple y → y ∈ Astar) }
  let state0 : State 0 := by
    refine ⟨fun _ ↦ x1, fun i j hij ↦ absurd hij (by omega), fun _ ↦ hx1_spec.2, ?_, ?_, ?_⟩
    · rintro z ⟨H, hHne, rfl⟩
      have hHeq : H = {0} := by
        obtain ⟨j, hj⟩ := hHne
        ext i
        rw [Fin.eq_zero i, Fin.eq_zero j] at *
        exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hj⟩
      rw [hHeq]
      simpa using hAstar_sub hx1_spec.1
    · rintro z ⟨H, hHne, rfl⟩
      have hHeq : H = {0} := by
        obtain ⟨j, hj⟩ := hHne
        ext i
        rw [Fin.eq_zero i, Fin.eq_zero j] at *
        exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hj⟩
      rw [hHeq]
      simpa using hAstar_sub hx1_spec.1
    · intro y hy
      cases hy with
      | head _ => exact hx1_spec.1
      | of_tail _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
      | cons _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
  let stateStep : ∀ r : ℕ, State r → State (r + 1) :=
    fun r ⟨tuple, hmono, hge2, hexp1, hexp2, hfp⟩ ↦ by
    let E1 : Set ℕ+ := expPatternOneFin tuple
    let E2 : Set ℕ+ := expPatternTwoFin tuple
    let Pset : Set ℕ+ := {y : ℕ+ | Hindman.FPFin tuple y}
    have hE1_fin : E1.Finite := finite_expPatternOneFin tuple
    have hE2_fin : E2.Finite := finite_expPatternTwoFin tuple
    have hP_fin : Pset.Finite := Hindman.finite_setOf_fpFin tuple
    have hB_mem : (⋂ z1 ∈ E1, {n : ℕ+ | n ^ (z1 : ℕ) ∈ A}) ∈ p :=
      (Filter.biInter_mem hE1_fin).mpr fun z1 _ ↦
        Set.isInjMulIPStar_iff_forall_remainder_idempotent.mp
          (IsInjMulIPStar.preimage_pow_left hA z1) p hp_rem hp_idem
    have hFP_mem : (⋂ y ∈ Pset, Set.leftPreimageSet y Astar) ∈ p :=
      (Filter.biInter_mem hP_fin).mpr fun y hy ↦ hshift_p y (hfp y hy)
    let D : Set ℕ+ :=
      (⋂ z1 ∈ E1, {n : ℕ+ | n ^ (z1 : ℕ) ∈ A}) ∩ Astar ∩
        (⋂ y ∈ Pset, Set.leftPreimageSet y Astar) ∩ Set.Ioi (tuple (Fin.last r))
    have hD_p : D ∈ p :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hB_mem hAstar_p) hFP_mem)
        (mem_Ioi_of_mem_remainderSet_pnat hp_rem (tuple (Fin.last r)))
    have hopen : IsOpen {q : Ultrafilter ℕ+ | D ∈ q} := ultrafilter_isOpen_basic D
    have hmeet : ({q : Ultrafilter ℕ+ | D ∈ q} ∩ Ultrafilter.addIdempotentSet ℕ+).Nonempty :=
      mem_closure_iff.mp hp_cl {q : Ultrafilter ℕ+ | D ∈ q} hopen hD_p
    let q : Ultrafilter ℕ+ := Classical.choose hmeet
    have hq_spec := Classical.choose_spec hmeet
    have hD_q : D ∈ q := hq_spec.1
    have hq_idem : q + q = q := hq_spec.2
    have hC_q : (⋂ z2 ∈ E2, {m : ℕ+ | z2 ^ (m : ℕ) ∈ A}) ∈ q := by
      refine (Filter.biInter_mem hE2_fin).mpr fun z2 hz2 ↦ ?_
      have hz2_ge2 : (2 : ℕ+) ≤ z2 := two_le_of_mem_expPatternTwoFin hge2 hz2
      exact Set.isIPStar_iff_forall_idempotent_ultrafilter.mp
        (IsInjMulIPStar.isIPStar_pow_right hA hz2_ge2) q hq_idem
    have hE_ne : ((⋂ z2 ∈ E2, {m : ℕ+ | z2 ^ (m : ℕ) ∈ A}) ∩ D).Nonempty :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hC_q hD_q)
    let a : ℕ+ := Classical.choose hE_ne
    have ha := Classical.choose_spec hE_ne
    have ha_C : ∀ z2 ∈ E2, z2 ^ (a : ℕ) ∈ A := fun z2 hz2 ↦ Set.mem_iInter₂.mp ha.1 z2 hz2
    have ha_B : ∀ z1 ∈ E1, a ^ (z1 : ℕ) ∈ A := fun z1 hz1 ↦ Set.mem_iInter₂.mp ha.2.1.1.1 z1 hz1
    have ha_star : a ∈ Astar := ha.2.1.1.2
    have ha_FP : ∀ y ∈ Pset, y * a ∈ Astar := fun y hy ↦ Set.mem_iInter₂.mp ha.2.1.2 y hy
    have ha_gt : tuple (Fin.last r) < a := ha.2.2
    refine ⟨Fin.snoc (α := fun _ ↦ ℕ+) tuple a, strictMono_snoc_pnat hmono ha_gt, ?_, ?_, ?_, ?_⟩
    · intro i
      refine i.lastCases ?_ fun i' ↦ ?_
      · rw [Fin.snoc_last]; exact (hge2 (Fin.last r)).trans ha_gt.le
      · rw [Fin.snoc_castSucc]; exact hge2 i'
    · rw [expPatternOneFin_snoc]
      rintro w ((rfl | hw1) | ⟨z1, hz1, rfl⟩)
      · exact hAstar_sub ha_star
      · exact hexp1 hw1
      · exact ha_B z1 hz1
    · rw [expPatternTwoFin_snoc]
      rintro w ((rfl | hw2) | ⟨z2, hz2, rfl⟩)
      · exact hAstar_sub ha_star
      · exact hexp2 hw2
      · exact ha_C z2 hz2
    · intro m hm
      rw [Hindman.fpFin_snoc_iff] at hm
      rcases hm with rfl | hm_old | ⟨y, hy, rfl⟩
      · exact ha_star
      · exact hfp m hm_old
      · exact ha_FP y hy
  let seqState : (r : ℕ) → State r := Nat.rec state0 stateStep
  have hcompat : ∀ (r : ℕ) (i : Fin (r + 1)),
      (seqState (r + 1)).1 i.castSucc = (seqState r).1 i := by
    intro r i
    change (stateStep r (seqState r)).1 i.castSucc = (seqState r).1 i
    rcases seqState r with ⟨tuple, _, _, _, _, _⟩
    dsimp only [stateStep]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) _ tuple i
  have hcompat_le : ∀ {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (i : Fin (r₁ + 1)),
      (seqState r₂).1 (Fin.castLE (Nat.add_le_add_right hle 1) i) = (seqState r₁).1 i := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _; rfl
    | @step m hle ih =>
      intro i
      have hcast :
          Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hle) 1) i =
            (Fin.castLE (Nat.add_le_add_right hle 1) i).castSucc := rfl
      rw [hcast, hcompat m, ih i]
  let x : Stream' ℕ+ := fun n ↦ (seqState n).1 (Fin.last n)
  have hx_prefix : ∀ (r : ℕ) (i : Fin (r + 1)), x.get i.1 = (seqState r).1 i := by
    intro r i
    have hle : i.1 ≤ r := Nat.lt_succ_iff.mp i.2
    have heq := hcompat_le hle (Fin.last i.1)
    have hfin : Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.1) = i := Fin.ext rfl
    rw [hfin] at heq
    exact heq.symm
  have hx_strict : StrictMono x := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h0 : x.get n = (seqState (n + 1)).1 (Fin.castSucc (Fin.last n)) :=
      hx_prefix (n + 1) (Fin.castSucc (Fin.last n))
    have h1 : x.get (n + 1) = (seqState (n + 1)).1 (Fin.last (n + 1)) :=
      hx_prefix (n + 1) (Fin.last (n + 1))
    change x.get n < x.get (n + 1)
    rw [h0, h1]
    exact (seqState (n + 1)).2.1 (Fin.castSucc_lt_last (Fin.last n))
  have hx_ge2 : ∀ n : ℕ, (2 : ℕ+) ≤ x.get n :=
    fun n ↦ (seqState n).2.2.1 (Fin.last n)
  refine ⟨x, hx_strict, hx_ge2, ?_⟩
  rintro z ((hzFP | hzE1) | hzE2)
  · obtain ⟨r, hr⟩ := Hindman.fp_iff_exists_fpFin.mp hzFP
    rcases r with _ | r
    · exact False.elim (Hindman.not_fpFin_zero _ _ hr)
    · have hfun : (fun i : Fin (r + 1) ↦ x.get i.1) = (seqState r).1 := by
        funext i; exact hx_prefix r i
      rw [hfun] at hr
      exact hAstar_sub ((seqState r).2.2.2.2.2 z hr)
  · rw [expPatternOne_eq_iUnion_fin, Set.mem_iUnion] at hzE1
    obtain ⟨N, hzN⟩ := hzE1
    rcases N with _ | r
    · obtain ⟨H, ⟨i, _⟩, _⟩ := hzN
      exact Fin.elim0 i
    · have hfun : (fun i : Fin (r + 1) ↦ x.get i.1) = (seqState r).1 := by
        funext i; exact hx_prefix r i
      rw [hfun] at hzN
      exact (seqState r).2.2.2.1 hzN
  · rw [expPatternTwo_eq_iUnion_fin, Set.mem_iUnion] at hzE2
    obtain ⟨N, hzN⟩ := hzE2
    rcases N with _ | r
    · obtain ⟨H, ⟨i, _⟩, _⟩ := hzN
      exact Fin.elim0 i
    · have hfun : (fun i : Fin (r + 1) ↦ x.get i.1) = (seqState r).1 := by
        funext i; exact hx_prefix r i
      rw [hfun] at hzN
      exact (seqState r).2.2.2.2.1 hzN

/-- Joint exponential-and-product theorem for injective-sequence multiplicative `IP*`-sets
(`Set.IsInjMulIPStar`): every `A : Set ℕ+` satisfying `A.IsInjMulIPStar` contains
`{s | Hindman.FP x s} ∪ expPatternOne x ∪ expPatternTwo x` for some sequence
`x : Stream' ℕ+`. -/
theorem IsInjMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset
    {A : Set ℕ+} (hA : A.IsInjMulIPStar) :
    ∃ x : Stream' ℕ+,
      ({s : ℕ+ | Hindman.FP x s} ∪ expPatternOne x ∪ expPatternTwo x) ⊆ A := by
  obtain ⟨x, _, _, hsub⟩ :=
    IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset hA
  exact ⟨x, hsub⟩

/-- Joint exponential-and-product theorem specialized to unrestricted multiplicative `IP*`-sets
(`Set.IsMulIPStar`), producing a strictly increasing sequence `x` with `2 ≤ x.get n` (avoiding the
trivial constant sequence `x_n = 1` when `1 ∈ A`). -/
theorem IsMulIPStar.exists_fp_union_expPatternOne_union_expPatternTwo_subset
    {A : Set ℕ+} (hA : A.IsMulIPStar) :
    ∃ x : Stream' ℕ+, StrictMono x ∧ (∀ n : ℕ, (2 : ℕ+) ≤ x.get n) ∧
      ({s : ℕ+ | Hindman.FP x s} ∪ expPatternOne x ∪ expPatternTwo x) ⊆ A :=
  IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset
    hA.isInjMulIPStar

/-- Separate exponential-pattern theorem (Sisto 2011, Corollary 16) for injective-sequence
multiplicative `IP*`-sets: for every `A : Set ℕ+` satisfying `A.IsInjMulIPStar`, there exist
strictly increasing sequences `x, y : Stream' ℕ+` with entries `≥ 2` such that
`(FP x ∪ EXP₁ x) ⊆ A` and `(FS y ∪ EXP₂ y) ⊆ A`. -/
theorem IsInjMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo
    {A : Set ℕ+} (hA : A.IsInjMulIPStar) :
    ∃ x y : Stream' ℕ+, StrictMono x ∧ StrictMono y ∧
      ({s : ℕ+ | Hindman.FP x s} ∪ expPatternOne x) ⊆ A ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ expPatternTwo y) ⊆ A := by
  obtain ⟨x, hx_strict, _, hx_sub⟩ :=
    IsInjMulIPStar.exists_strictMono_fp_union_expPatternOne_union_expPatternTwo_subset hA
  obtain ⟨p, hp_cl, hp_idem, hp_rem⟩ :=
    Ultrafilter.exists_mem_closure_addIdempotentSet_and_mul_self_pnat
  have hAp : A ∈ p := Set.isInjMulIPStar_iff_forall_remainder_idempotent.mp hA p hp_rem hp_idem
  have hmeet : ({q : Ultrafilter ℕ+ | A ∈ q} ∩ Ultrafilter.addIdempotentSet ℕ+).Nonempty :=
    mem_closure_iff.mp hp_cl {q : Ultrafilter ℕ+ | A ∈ q} (ultrafilter_isOpen_basic A) hAp
  obtain ⟨q, hAq, hq_idem⟩ := hmeet
  have hq_rem : q ∈ Ultrafilter.remainderSet ℕ+ :=
    Ultrafilter.mem_remainderSet_of_add_self_pnat hq_idem
  let Astar : Set ℕ+ := Ultrafilter.betaAddStar q A
  have hAstar_q : Astar ∈ q := Ultrafilter.betaAddStar_mem_of_add_self hq_idem hAq
  have hAstar_sub : Astar ⊆ A := Ultrafilter.betaAddStar_subset q A
  have hadd_q : ∀ s ∈ Astar, Set.leftAddPreimageSet s Astar ∈ q :=
    fun s hs ↦ Ultrafilter.leftAddPreimageSet_betaAddStar_mem hq_idem hs
  have hex0 : (Astar ∩ Set.Ioi (1 : ℕ+)).Nonempty :=
    Ultrafilter.nonempty_of_mem
      (Filter.inter_mem hAstar_q (mem_Ioi_of_mem_remainderSet_pnat hq_rem 1))
  let y1 : ℕ+ := Classical.choose hex0
  have hy1_spec : y1 ∈ Astar ∧ (1 : ℕ+) < y1 := Classical.choose_spec hex0
  let YState : ℕ → Type := fun r ↦
    { tuple : Fin (r + 1) → ℕ+ //
      StrictMono tuple ∧
      (∀ i, (2 : ℕ+) ≤ tuple i) ∧
      expPatternTwoFin tuple ⊆ A ∧
      (∀ s, Hindman.FSFin tuple s → s ∈ Astar) }
  let ystate0 : YState 0 := by
    refine ⟨fun _ ↦ y1, fun i j hij ↦ absurd hij (by omega), fun _ ↦ hy1_spec.2, ?_, ?_⟩
    · rintro z ⟨H, hHne, rfl⟩
      have hHeq : H = {0} := by
        obtain ⟨j, hj⟩ := hHne
        ext i
        rw [Fin.eq_zero i, Fin.eq_zero j] at *
        exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hj⟩
      rw [hHeq]
      simpa using hAstar_sub hy1_spec.1
    · intro s hs
      cases hs with
      | head _ => exact hy1_spec.1
      | of_tail _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
      | cons _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
  let ystateStep : ∀ r : ℕ, YState r → YState (r + 1) :=
    fun r ⟨tuple, hmono, hge2, hexp2, hfs⟩ ↦ by
    let E2 : Set ℕ+ := expPatternTwoFin tuple
    let Sset : Set ℕ+ := {s : ℕ+ | Hindman.FSFin tuple s}
    have hE2_fin : E2.Finite := finite_expPatternTwoFin tuple
    have hS_fin : Sset.Finite := Hindman.finite_setOf_fsFin tuple
    have hC_q : (⋂ z2 ∈ E2, {m : ℕ+ | z2 ^ (m : ℕ) ∈ A}) ∈ q := by
      refine (Filter.biInter_mem hE2_fin).mpr fun z2 hz2 ↦ ?_
      have hz2_ge2 : (2 : ℕ+) ≤ z2 := two_le_of_mem_expPatternTwoFin hge2 hz2
      exact Set.isIPStar_iff_forall_idempotent_ultrafilter.mp
        (IsInjMulIPStar.isIPStar_pow_right hA hz2_ge2) q hq_idem
    have hFS_q : (⋂ s ∈ Sset, Set.leftAddPreimageSet s Astar) ∈ q :=
      (Filter.biInter_mem hS_fin).mpr fun s hs ↦ hadd_q s (hfs s hs)
    have hcand_q :
        ((⋂ z2 ∈ E2, {m : ℕ+ | z2 ^ (m : ℕ) ∈ A}) ∩ Astar ∩
          (⋂ s ∈ Sset, Set.leftAddPreimageSet s Astar) ∩
          Set.Ioi (tuple (Fin.last r))) ∈ q :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hC_q hAstar_q) hFS_q)
        (mem_Ioi_of_mem_remainderSet_pnat hq_rem (tuple (Fin.last r)))
    have hcand_ne := Ultrafilter.nonempty_of_mem hcand_q
    let b : ℕ+ := Classical.choose hcand_ne
    have hb := Classical.choose_spec hcand_ne
    have hb_C : ∀ z2 ∈ E2, z2 ^ (b : ℕ) ∈ A := fun z2 hz2 ↦ Set.mem_iInter₂.mp hb.1.1.1 z2 hz2
    have hb_star : b ∈ Astar := hb.1.1.2
    have hb_FS : ∀ s ∈ Sset, s + b ∈ Astar := fun s hs ↦ Set.mem_iInter₂.mp hb.1.2 s hs
    have hb_gt : tuple (Fin.last r) < b := hb.2
    refine ⟨Fin.snoc (α := fun _ ↦ ℕ+) tuple b, strictMono_snoc_pnat hmono hb_gt, ?_, ?_, ?_⟩
    · intro i
      refine i.lastCases ?_ fun i' ↦ ?_
      · rw [Fin.snoc_last]; exact (hge2 (Fin.last r)).trans hb_gt.le
      · rw [Fin.snoc_castSucc]; exact hge2 i'
    · rw [expPatternTwoFin_snoc]
      rintro w ((rfl | hw2) | ⟨z2, hz2, rfl⟩)
      · exact hAstar_sub hb_star
      · exact hexp2 hw2
      · exact hb_C z2 hz2
    · intro m hm
      rw [Hindman.fsFin_snoc_iff] at hm
      rcases hm with rfl | hm_old | ⟨s, hs, rfl⟩
      · exact hb_star
      · exact hfs m hm_old
      · exact hb_FS s hs
  let seqY : (r : ℕ) → YState r := Nat.rec ystate0 ystateStep
  have hy_compat : ∀ (r : ℕ) (i : Fin (r + 1)),
      (seqY (r + 1)).1 i.castSucc = (seqY r).1 i := by
    intro r i
    change (ystateStep r (seqY r)).1 i.castSucc = (seqY r).1 i
    rcases seqY r with ⟨tuple, _, _, _, _⟩
    dsimp only [ystateStep]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) _ tuple i
  have hy_compat_le : ∀ {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (i : Fin (r₁ + 1)),
      (seqY r₂).1 (Fin.castLE (Nat.add_le_add_right hle 1) i) = (seqY r₁).1 i := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _; rfl
    | @step m hle ih =>
      intro i
      have hcast :
          Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hle) 1) i =
            (Fin.castLE (Nat.add_le_add_right hle 1) i).castSucc := rfl
      rw [hcast, hy_compat m, ih i]
  let y : Stream' ℕ+ := fun n ↦ (seqY n).1 (Fin.last n)
  have hy_prefix : ∀ (r : ℕ) (i : Fin (r + 1)), y.get i.1 = (seqY r).1 i := by
    intro r i
    have hle : i.1 ≤ r := Nat.lt_succ_iff.mp i.2
    have heq := hy_compat_le hle (Fin.last i.1)
    have hfin : Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.1) = i := Fin.ext rfl
    rw [hfin] at heq
    exact heq.symm
  have hy_strict : StrictMono y := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have h0 : y.get n = (seqY (n + 1)).1 (Fin.castSucc (Fin.last n)) :=
      hy_prefix (n + 1) (Fin.castSucc (Fin.last n))
    have h1 : y.get (n + 1) = (seqY (n + 1)).1 (Fin.last (n + 1)) :=
      hy_prefix (n + 1) (Fin.last (n + 1))
    change y.get n < y.get (n + 1)
    rw [h0, h1]
    exact (seqY (n + 1)).2.1 (Fin.castSucc_lt_last (Fin.last n))
  refine ⟨x, y, hx_strict, hy_strict, fun z hz ↦ hx_sub (Or.inl hz), ?_⟩
  rintro z (hzFS | hzE2)
  · obtain ⟨r, hr⟩ := Hindman.fs_iff_exists_fsFin.mp hzFS
    rcases r with _ | r
    · exact False.elim (Hindman.not_fsFin_zero _ _ hr)
    · have hfun : (fun i : Fin (r + 1) ↦ y.get i.1) = (seqY r).1 := by
        funext i; exact hy_prefix r i
      rw [hfun] at hr
      exact hAstar_sub ((seqY r).2.2.2.2 z hr)
  · rw [expPatternTwo_eq_iUnion_fin, Set.mem_iUnion] at hzE2
    obtain ⟨N, hzN⟩ := hzE2
    rcases N with _ | r
    · obtain ⟨H, ⟨i, _⟩, _⟩ := hzN
      exact Fin.elim0 i
    · have hfun : (fun i : Fin (r + 1) ↦ y.get i.1) = (seqY r).1 := by
        funext i; exact hy_prefix r i
      rw [hfun] at hzN
      exact (seqY r).2.2.2.1 hzN

/-- Separate exponential-pattern theorem (Sisto 2011, Corollary 16) specialized to unrestricted
multiplicative `IP*`-sets (`Set.IsMulIPStar`). -/
theorem IsMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo
    {A : Set ℕ+} (hA : A.IsMulIPStar) :
    ∃ x y : Stream' ℕ+, StrictMono x ∧ StrictMono y ∧
      ({s : ℕ+ | Hindman.FP x s} ∪ expPatternOne x) ⊆ A ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ expPatternTwo y) ⊆ A :=
  IsInjMulIPStar.exists_fp_expPatternOne_and_fs_expPatternTwo hA.isInjMulIPStar

end MainTheorems

/-! ### 2. Counterexamples for `pure (1 : ℕ+) ∈ E(βℕ+, ·)` and intended-domain non-vacuity -/

section CounterexampleAndWitness

/-- Counterexample to the unrestricted `E(βℕ+, ·)` sufficient condition for injective-sequence
multiplicative `IP` sets: `{(1 : ℕ+)}` belongs to the principal multiplicative idempotent `pure 1`,
yet `{(1 : ℕ+)}` is not an injective-sequence multiplicative `IP`-set. -/
theorem not_isInjMulIPSet_iff_exists_idempotent_pnat :
    ∃ A : Set ℕ+, (∃ p : Ultrafilter ℕ+, p * p = p ∧ A ∈ p) ∧ ¬ A.IsInjMulIPSet :=
  ⟨{(1 : ℕ+)}, ⟨pure 1, Ultrafilter.pure_one_mul_self_pnat, Ultrafilter.mem_pure.mpr rfl⟩,
    Set.not_isInjMulIPSet_singleton_one⟩

/-- Counterexample to the unrestricted `E(βℕ+, ·)` biconditional for injective-sequence
multiplicative `IP*` sets: `({(1 : ℕ+)})ᶜ = ℕ+ \ {1}` intersects `FP(x)` for every injective
sequence `x : Stream' ℕ+`, yet does not belong to the principal multiplicative idempotent
`pure 1`. -/
theorem not_isInjMulIPStar_iff_forall_idempotent_pnat :
    ∃ A : Set ℕ+, A.IsInjMulIPStar ∧ ¬ (∀ p : Ultrafilter ℕ+, p * p = p → A ∈ p) := by
  refine ⟨({(1 : ℕ+)})ᶜ, Set.isInjMulIPStar_compl_singleton_one, fun hall ↦ ?_⟩
  have hmem := Ultrafilter.mem_pure.mp (hall (pure 1) Ultrafilter.pure_one_mul_self_pnat)
  exact hmem rfl

/-- The set `{n : ℕ+ | n ≠ 1 ∧ ¬ Nat.Prime (n : ℕ)}` of composite positive integers. -/
def compositePNat : Set ℕ+ :=
  {n : ℕ+ | n ≠ 1 ∧ ¬ Nat.Prime (n : ℕ)}

/-- Definitional equality for `Set.compositePNat`. -/
theorem compositePNat_def : compositePNat = {n : ℕ+ | n ≠ 1 ∧ ¬ Nat.Prime (n : ℕ)} := rfl

/-- Membership characterization for `Set.compositePNat`. -/
@[simp, grind =] theorem mem_compositePNat_iff {n : ℕ+} :
    n ∈ compositePNat ↔ n ≠ 1 ∧ ¬ Nat.Prime (n : ℕ) := Iff.rfl

/-- `Set.compositePNat` is an injective-sequence multiplicative `IP*`-set (`IsInjMulIPStar`). -/
theorem isInjMulIPStar_compositePNat : compositePNat.IsInjMulIPStar := by
  rw [Set.isInjMulIPStar_iff]
  intro B hB
  obtain ⟨x, _, hge2, hx⟩ := Set.isInjMulIPSet_iff_exists_strictMono.mp hB
  have hprod_B : x.get 0 * x.get 1 ∈ B := hx _ (Hindman.FP.mul_two x 0 1 (by decide))
  refine ⟨x.get 0 * x.get 1, ?_, hprod_B⟩
  have h0 : 2 ≤ (x.get 0 : ℕ) := hge2 0
  have h1 : 2 ≤ (x.get 1 : ℕ) := hge2 1
  rw [mem_compositePNat_iff]
  refine ⟨?_, ?_⟩
  · intro heq
    have hc : (x.get 0 : ℕ) * (x.get 1 : ℕ) = 1 := by
      simpa only [PNat.mul_coe, PNat.one_coe] using congrArg PNat.val heq
    have : 4 ≤ (x.get 0 : ℕ) * (x.get 1 : ℕ) := Nat.mul_le_mul h0 h1
    omega
  · rw [PNat.mul_coe]
    intro hprime
    rcases hprime.eq_one_or_self_of_dvd (x.get 0 : ℕ) (dvd_mul_right _ _) with h_one | h_self
    · omega
    · have hmul_eq : (x.get 0 : ℕ) * 1 = (x.get 0 : ℕ) * (x.get 1 : ℕ) := by
        simpa only [mul_one] using h_self
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < (x.get 0 : ℕ)) hmul_eq
      omega

/-- Adjoining `1` to `Set.compositePNat` yields an unrestricted multiplicative `IP*`-set
(`IsMulIPStar`). -/
theorem isMulIPStar_insert_one_compositePNat : (insert (1 : ℕ+) compositePNat).IsMulIPStar :=
  Set.isMulIPStar_pnat_iff_isInjMulIPStar.mpr
    ⟨isInjMulIPStar_compositePNat.mono (Set.subset_insert _ _), Set.mem_insert 1 _⟩

/-- The complement `(insert (1 : ℕ+) compositePNat)ᶜ` consists of all prime numbers and is
infinite, certifying that `insert 1 compositePNat` is a non-trivial co-infinite `IsMulIPStar`
witness. -/
theorem infinite_compl_insert_one_compositePNat :
    ((insert (1 : ℕ+) compositePNat)ᶜ : Set ℕ+).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes ((B : ℕ) + 1)
  let pPos : ℕ+ := ⟨p, hp_prime.pos⟩
  have hp_mem : pPos ∈ ((insert (1 : ℕ+) compositePNat)ᶜ : Set ℕ+) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_compositePNat_iff, not_or, not_and]
    refine ⟨?_, fun _ hnot ↦ hnot hp_prime⟩
    intro heq
    have : p = 1 := congrArg PNat.val heq
    exact hp_prime.ne_one this
  have hle : p ≤ (B : ℕ) := hB hp_mem
  omega

/-- The complement `compositePNatᶜ` in `ℕ+` is infinite. -/
theorem infinite_compl_compositePNat : (compositePNatᶜ : Set ℕ+).Infinite :=
  infinite_compl_insert_one_compositePNat.mono
    (Set.compl_subset_compl.mpr (Set.subset_insert _ _))

end CounterexampleAndWitness

end Papers.arxiv_2310_18873
