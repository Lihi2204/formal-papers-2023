module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Tactic.Positivity

/-!
# Cycle-Weighted Random Permutations and Cycle-Containment Asymptotics

Combinatorics and probability for cycle-weighted random permutations
$\sigma_n \in \mathfrak{S}_n$ with cycle weights $\theta_k \ge 0$, normalization
$h_n$, cycle-containment probability identity `\eqref{eq:Pcycles_proof}`, stability
condition `\eqref{eq:stab}`, and Lemma `\ref{lem:Pcycles}` (`\eqref{eq:Pcycles}`).

## Main declarations

- `CycleDiscrete.instMeasurableSpaceFin`,
  `CycleDiscrete.instDiscreteMeasurableSpaceFin`: scoped discrete $\sigma$-algebra on
  `Equiv.Perm (Fin n)`.
- `cycleCount`, `IsCycleTuple`, `IsCanonCycleTuple`,
  `canonCycleTuples`: cycle counts $C_k(\pi)$, cycle tuples, and canonical
  minimal-element-first cycle tuples.
- `cycleWeight`, `cycleWeightNorm`,
  `cycleWeightedMeasure`, `CycleWeightStable`: cycle-weighted
  distribution `\eqref{eq:dist}`, normalization constant $h_n$, and stability condition
  `\eqref{eq:stab}`.
- `cycleWeightedMeasure_real_contains_cycles`,
  `tendsto_mul_cycleWeightedMeasure_real_contains_cycles`,
  `isEquivalent_cycleWeightedMeasure_real_contains_cycles`,
  `tendsto_mul_cycleWeightedMeasure_real_contains_fixed_cycles`,
  `isEquivalent_cycleWeightedMeasure_real_contains_fixed_cycles`: exact product
  formula `\eqref{eq:Pcycles_proof}` and Lemma `\ref{lem:Pcycles}` (`\eqref{eq:Pcycles}`).

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Eq. `\eqref{eq:dist}`: `cycleWeightedMeasure`,
  `cycleWeightedMeasure_singleton`,
  `isProbabilityMeasure_cycleWeightedMeasure`.
- Eq. `\eqref{eq:stab}`: `CycleWeightStable`,
  `CycleWeightStable.tendsto_div_sub`.
- Lemma `\ref{lem:Pcycles}` (`\eqref{eq:Pcycles}`, `\eqref{eq:Pcycles_proof}`):
  `cycleWeightedMeasure_real_contains_cycles`,
  `tendsto_mul_cycleWeightedMeasure_real_contains_cycles`,
  `isEquivalent_cycleWeightedMeasure_real_contains_cycles`,
  `tendsto_mul_cycleWeightedMeasure_real_contains_fixed_cycles`,
  `isEquivalent_cycleWeightedMeasure_real_contains_fixed_cycles`.

-/

@[expose] public section

noncomputable section

open Equiv Equiv.Perm Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2309_10721

namespace CycleDiscrete

/-- Scoped discrete measurable space (`⊤`) on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpaceFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Scoped discrete measurable-space witness on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteMeasurableSpaceFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

end CycleDiscrete

open scoped CycleDiscrete

section CycleCounts

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of $k$-cycles in a permutation $\sigma \in \mathrm{Perm}(\alpha)$: equals
`σ.fixedPointCount` for $k = 1$, `σ.cycleType.count k` for $k \ge 2$, and $0$ for $k = 0$. -/
def cycleCount (σ : Perm α) (k : ℕ) : ℕ :=
  if k = 1 then σ.fixedPointCount else σ.cycleType.count k

/-- Definitional unfolding of `cycleCount`. -/
theorem cycleCount_def (σ : Perm α) (k : ℕ) :
    cycleCount σ k = if k = 1 then σ.fixedPointCount else σ.cycleType.count k := rfl

@[simp, grind =]
theorem cycleCount_zero (σ : Perm α) : cycleCount σ 0 = 0 := by
  rw [cycleCount_def]
  simp only [Nat.zero_ne_one, ↓reduceIte, Multiset.count_eq_zero]
  exact fun h ↦ by linarith [two_le_of_mem_cycleType h]

@[simp, grind =]
theorem cycleCount_one (σ : Perm α) : cycleCount σ 1 = σ.fixedPointCount := by
  simp [cycleCount_def]

/-- For $k \ne 1$, `cycleCount σ k = σ.cycleType.count k`. -/
theorem cycleCount_of_ne_one (σ : Perm α) {k : ℕ} (hk : k ≠ 1) :
    cycleCount σ k = σ.cycleType.count k := by
  simp [cycleCount_def, hk]

/-- For $k > |\alpha|$, a permutation on $\alpha$ has no $k$-cycles. -/
theorem cycleCount_eq_zero_of_lt (σ : Perm α) {k : ℕ} (hk : Fintype.card α < k) :
    cycleCount σ k = 0 := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [cycleCount_one, fixedPointCount_def]
    have hle : #σ.fixedPointFinset ≤ Fintype.card α :=
      (Finset.card_le_univ _).trans_eq Finset.card_univ
    omega
  · rw [cycleCount_of_ne_one σ hk1, Multiset.count_eq_zero]
    intro hmem
    have hle : k ≤ Fintype.card α :=
      (Multiset.le_sum_of_mem hmem).trans σ.sum_cycleType_le
    omega

private lemma sum_count_smul_eq_sum (s : Multiset ℕ) {t : Finset ℕ} (hs : ∀ k ∈ s, k ∈ t) :
    ∑ k ∈ t, s.count k • k = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ t := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons, ← ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)]
    simp [Multiset.count_cons, add_mul, ite_mul, Finset.sum_add_distrib, ha, add_comm]

/-- Cycle-count identity `∑ k ∈ Icc 1 |α|, k * cycleCount σ k = |α|`. -/
theorem sum_mul_cycleCount (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), k * cycleCount σ k = Fintype.card α := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hc0 | hcpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hc0
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hcpos⟩), one_mul,
      cycleCount_one]
    have hother : ∑ k ∈ (Finset.Icc 1 (Fintype.card α)).erase 1, k * cycleCount σ k =
        σ.cycleType.sum := by
      have hcongr : ∑ k ∈ (Finset.Icc 1 (Fintype.card α)).erase 1, k * cycleCount σ k =
          ∑ k ∈ Finset.Icc 2 (Fintype.card α), σ.cycleType.count k • k := by
        refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun k hk ↦ ⟨k, ?_, rfl⟩) (fun k hk ↦ ?_)
        · have hk' := Finset.mem_erase.mp hk
          have hkIcc := Finset.mem_Icc.mp hk'.2
          exact Finset.mem_Icc.mpr ⟨by omega, hkIcc.2⟩
        · have hkIcc := Finset.mem_Icc.mp hk
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hkIcc.2⟩⟩
        · have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
          rw [cycleCount_of_ne_one σ hk1, smul_eq_mul, mul_comm]
      rw [hcongr]
      exact sum_count_smul_eq_sum σ.cycleType fun k hk ↦
        Finset.mem_Icc.mpr ⟨two_le_of_mem_cycleType hk,
          (Multiset.le_sum_of_mem hk).trans σ.sum_cycleType_le⟩
    rw [hother, sum_cycleType, fixedPointCount_def, fixedPointFinset_eq_compl_support]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ σ.support)
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_univ] at hsum
    have hle := (Finset.card_le_univ σ.support).trans_eq Finset.card_univ
    omega

private lemma support_cycleFactor_eq_cycleOrbit {σ c : Perm α}
    (hc : c ∈ σ.cycleFactorsFinset) {x : α} (hx : x ∈ c.support) :
    c.support = σ.cycleOrbit x := by
  rw [cycle_is_cycleOf hx hc]
  ext y
  rw [mem_support_cycleOf_iff, mem_cycleOrbit_iff]
  exact ⟨And.left, fun hy ↦ ⟨hy, mem_cycleFactorsFinset_support_le hc hx⟩⟩

/-- Counting $k$-cycles via `cycleCount` equals counting cycle orbits of cardinality $k$. -/
theorem cycleCount_eq_card_orbits (σ : Perm α) (k : ℕ) :
    cycleCount σ k = #{o ∈ Finset.univ.image σ.cycleOrbit | #o = k} := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [cycleCount_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro o ho heq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho
    exact absurd heq (Finset.card_ne_zero.mpr ⟨x, self_mem_cycleOrbit σ x⟩)
  by_cases hk1 : k = 1
  · subst hk1
    rw [cycleCount_one, fixedPointCount_def]
    refine Finset.card_bij (fun x _ ↦ σ.cycleOrbit x) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ _ heq ↦ ?_) (fun o ho ↦ ?_)
    · have hfx : σ x = x := mem_fixedPointFinset_iff.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      rw [card_cycleOrbit, (cycleLength_eq_one_iff σ x).mpr hfx]
    · have hfx₁ : σ x₁ = x₁ := mem_fixedPointFinset_iff.mp hx₁
      exact (cycleOrbit_eq_iff_sameCycle.mp heq).eq_of_left hfx₁
    · obtain ⟨ho_mem, hcard⟩ := Finset.mem_filter.mp ho
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho_mem
      rw [card_cycleOrbit, cycleLength_eq_one_iff] at hcard
      exact ⟨x, mem_fixedPointFinset_iff.mpr hcard, rfl⟩
  · rw [cycleCount_of_ne_one σ hk1, CycleType.count_def, Fintype.card_subtype]
    refine Finset.card_bij
      (fun c _ ↦ (c : Perm α).support)
      (fun c hc ↦ ?_)
      (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
      (fun o ho ↦ ?_)
    · have hsupp := (Finset.mem_filter.mp hc).2
      obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
      refine Finset.mem_filter.mpr ⟨?_, hsupp⟩
      rw [support_cycleFactor_eq_cycleOrbit c.2 hx]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · have h1 := mem_cycleFactorsFinset_iff.mp c₁.2
      have h2 := mem_cycleFactorsFinset_iff.mp c₂.2
      refine Subtype.ext (Perm.ext fun y ↦ ?_)
      by_cases hy : y ∈ (c₁ : Perm α).support
      · exact (h1.2 y hy).trans (h2.2 y (heq ▸ hy)).symm
      · have hy2 : y ∉ (c₂ : Perm α).support := heq ▸ hy
        rw [notMem_support.mp hy, notMem_support.mp hy2]
    · obtain ⟨ho_mem, hcard⟩ := Finset.mem_filter.mp ho
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho_mem
      have hx_supp : x ∈ σ.support := by
        rw [Perm.mem_support, ne_eq, ← cycleLength_eq_one_iff, ← card_cycleOrbit]
        omega
      have hc : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        cycleOf_mem_cycleFactorsFinset_iff.mpr hx_supp
      have hsupp : (σ.cycleOf x).support = σ.cycleOrbit x := by
        ext y
        rw [mem_support_cycleOf_iff, mem_cycleOrbit_iff]
        exact ⟨And.left, fun h ↦ ⟨h, hx_supp⟩⟩
      exact ⟨⟨σ.cycleOf x, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp ▸ hcard⟩, hsupp⟩

private lemma sameCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : α) :
    (Equiv.permCongr e σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have hinv (w : α) : (Equiv.permCongr e σ)⁻¹ (e w) = e (σ⁻¹ w) := by
    apply (Equiv.permCongr e σ).injective
    change (Equiv.permCongr e σ) ((Equiv.permCongr e σ).symm (e w)) = _
    rw [Equiv.apply_symm_apply, Equiv.permCongr_apply, e.symm_apply_apply]
    exact congrArg e (σ.apply_symm_apply w).symm
  have hpow (m : ℤ) (z : α) : ((Equiv.permCongr e σ) ^ m) (e z) = e ((σ ^ m) z) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, mul_apply, zpow_one, ih, Equiv.permCongr_apply,
        e.symm_apply_apply, zpow_add, mul_apply, zpow_one]
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, mul_apply, zpow_neg_one, ih, hinv,
        zpow_add, mul_apply, zpow_neg_one]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, e.injective (hm ▸ (hpow m x).symm)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, hpow m x⟩

private lemma cycleOrbit_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) (x : α) :
    ((Equiv.permCongr e σ).cycleOrbit (e x)).map e.symm.toEmbedding = σ.cycleOrbit x := by
  ext z
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_cycleOrbit_iff] at hw ⊢
    rw [← e.apply_symm_apply w] at hw
    exact (sameCycle_permCongr e σ x (e.symm w)).mp hw
  · intro hz
    rw [mem_cycleOrbit_iff] at hz
    refine ⟨e z, mem_cycleOrbit_iff.mpr ((sameCycle_permCongr e σ x z).mpr hz),
      e.symm_apply_apply z⟩

/-- Transporting `cycleCount` across a bijection `e : α ≃ β` via conjugation `Perm.congr e`. -/
@[simp]
theorem cycleCount_congr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (σ : Perm α) (k : ℕ) : (cycleCount (Equiv.permCongr e σ)) k = cycleCount σ k := by
  rw [cycleCount_eq_card_orbits, cycleCount_eq_card_orbits]
  refine Finset.card_bij (fun o _ ↦ o.map e.symm.toEmbedding) (fun o ho ↦ ?_)
    (fun o₁ _ o₂ _ h ↦ Finset.map_injective _ h) (fun o ho ↦ ?_)
  · obtain ⟨ho_im, hcard⟩ := Finset.mem_filter.mp ho
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ho_im
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← cycleOrbit_permCongr e σ (e.symm y), e.apply_symm_apply]
    · rw [Finset.card_map, hcard]
  · obtain ⟨ho_im, hcard⟩ := Finset.mem_filter.mp ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho_im
    have heq := cycleOrbit_permCongr e σ x
    refine ⟨(Equiv.permCongr e σ).cycleOrbit (e x), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩, ?_⟩, heq⟩
    rw [← Finset.card_map (e.symm.toEmbedding), heq, hcard]

end CycleCounts

section CycleTuples

variable {α : Type*}

/-- Next index modulo $k$ on `Fin k` ($0 < k$). -/
def finSuccMod {k : ℕ} (hk : 0 < k) (a : Fin k) : Fin k :=
  ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Definitional unfolding of `finSuccMod`. -/
theorem finSuccMod_def {k : ℕ} (hk : 0 < k) (a : Fin k) :
    finSuccMod hk a = ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩ := rfl

/-- Value of `finSuccMod` modulo $k$. -/
@[simp]
theorem val_finSuccMod {k : ℕ} (hk : 0 < k) (a : Fin k) :
    (finSuccMod hk a).val = (a.val + 1) % k := rfl

/-- An injective $k$-tuple `tup : Fin k → α` ($0 < k$) is realized as a cycle of `σ : Perm α`
when `σ (tup a) = tup (finSuccMod hk a)` for all `a : Fin k`. -/
def IsCycleTuple (σ : Perm α) {k : ℕ} (hk : 0 < k) (tup : Fin k → α) : Prop :=
  Function.Injective tup ∧ ∀ a : Fin k, σ (tup a) = tup (finSuccMod hk a)

/-- Definitional unfolding of `IsCycleTuple`. -/
theorem isCycleTuple_def (σ : Perm α) {k : ℕ} (hk : 0 < k) (tup : Fin k → α) :
    IsCycleTuple σ hk tup ↔
      Function.Injective tup ∧ ∀ a : Fin k, σ (tup a) = tup (finSuccMod hk a) := Iff.rfl

/-- Adding `m` steps modulo `k` under `σ` in a realized cycle tuple. -/
theorem IsCycleTuple.pow_apply {σ : Perm α} {k : ℕ} {hk : 0 < k} {tup : Fin k → α}
    (h : IsCycleTuple σ hk tup) (m : ℕ) (a : Fin k) :
    (σ ^ m) (tup a) = tup ⟨(a.val + m) % k, Nat.mod_lt _ hk⟩ := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, one_apply]
    congr 1; ext; simp [Nat.mod_eq_of_lt a.isLt]
  | succ m ih =>
    rw [pow_succ, mul_apply, h.2 a, ih (finSuccMod hk a)]
    congr 1; ext
    dsimp [finSuccMod]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]

/-- In a finite permutation, a realized cycle tuple has range equal to the cycle orbit of any
of its entries. -/
theorem IsCycleTuple.image_eq_cycleOrbit [Fintype α] [DecidableEq α]
    {σ : Perm α} {k : ℕ} {hk : 0 < k} {tup : Fin k → α} (h : IsCycleTuple σ hk tup) (a : Fin k) :
    Finset.univ.image tup = σ.cycleOrbit (tup a) := by
  ext y
  rw [Finset.mem_image, mem_cycleOrbit_iff]
  constructor
  · rintro ⟨b, -, rfl⟩
    let d : ℕ := (b.val + k - a.val % k) % k
    have hm : (a.val + d) % k = b.val := by
      have ha : a.val < k := a.isLt
      have hb : b.val < k := b.isLt
      dsimp only [d]
      rw [Nat.mod_eq_of_lt ha]
      rcases le_or_gt a.val b.val with hab | hba
      · have heq : (b.val + k - a.val) % k = b.val - a.val := by
          rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [heq, Nat.add_sub_cancel' hab, Nat.mod_eq_of_lt hb]
      · have heq : (b.val + k - a.val) % k = b.val + k - a.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [heq, show a.val + (b.val + k - a.val) = b.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hb]
    refine ⟨(d : ℤ), ?_⟩
    rw [zpow_natCast, h.pow_apply d a]
    congr 1; ext; exact hm
  · rintro ⟨m, rfl⟩
    obtain ⟨n, -, hn⟩ := (show σ.SameCycle (tup a) ((σ ^ m) (tup a)) from ⟨m, rfl⟩).exists_pow_eq''
    rw [← hn.2, h.pow_apply n a]
    exact ⟨⟨(a.val + n) % k, Nat.mod_lt _ hk⟩, Finset.mem_univ _, rfl⟩

/-- Canonical cycle tuple: an `IsCycleTuple` whose initial entry `tup 0` is minimal. -/
def IsCanonCycleTuple [LinearOrder α] (σ : Perm α) {k : ℕ} (hk : 0 < k) (tup : Fin k → α) :
    Prop :=
  IsCycleTuple σ hk tup ∧ ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a

/-- Definitional unfolding of `IsCanonCycleTuple`. -/
theorem isCanonCycleTuple_def [LinearOrder α] (σ : Perm α) {k : ℕ} (hk : 0 < k)
    (tup : Fin k → α) :
    IsCanonCycleTuple σ hk tup ↔
      IsCycleTuple σ hk tup ∧ ∀ a : Fin k, tup ⟨0, hk⟩ ≤ tup a := Iff.rfl

section CanonSet

variable [Fintype α] [LinearOrder α]

/-- The finite set of canonical $k$-cycle tuples of `σ : Perm α`. -/
noncomputable def canonCycleTuples (σ : Perm α) {k : ℕ} (_hk : 0 < k) : Finset (Fin k → α) :=
  (Finset.univ.image σ.cycleOrbit).filter (fun o ↦ #o = k) |>.attach.image
    fun o a ↦ (σ ^ a.val) (o.1.min' (by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp o.2).1
      rw [← hx]; exact ⟨x, self_mem_cycleOrbit σ x⟩))

/-- Membership in `canonCycleTuples` characterizes `IsCanonCycleTuple`. -/
theorem mem_canonCycleTuples_iff (σ : Perm α) {k : ℕ} (hk : 0 < k) (tup : Fin k → α) :
    tup ∈ canonCycleTuples σ hk ↔ IsCanonCycleTuple σ hk tup := by
  classical
  constructor
  · intro htup
    rw [canonCycleTuples, Finset.mem_image] at htup
    obtain ⟨⟨o, ho⟩, -, rfl⟩ := htup
    obtain ⟨ho_im, ho_card⟩ := Finset.mem_filter.mp ho
    obtain ⟨x, -, hxo⟩ := Finset.mem_image.mp ho_im
    have hne : o.Nonempty := by rw [← hxo]; exact ⟨x, self_mem_cycleOrbit σ x⟩
    have hx₀_len : σ.cycleLength (o.min' hne) = k := by
      have hsc : σ.SameCycle x (o.min' hne) := mem_cycleOrbit_iff.mp (hxo ▸ o.min'_mem hne)
      rw [← card_cycleOrbit, (cycleOrbit_eq_iff_sameCycle.mpr hsc).symm, hxo, ho_card]
    have hx₀_pow : (σ ^ k) (o.min' hne) = o.min' hne := by
      rw [← hx₀_len, pow_cycleLength_apply]
    refine ⟨⟨?_, ?_⟩, fun a ↦ ?_⟩
    · intro a b hab
      have hpow : (σ ^ a.val) (o.min' hne) = (σ ^ b.val) (o.min' hne) := hab
      have hinj (i j : Fin k) (hij : (σ ^ i.val) (o.min' hne) = (σ ^ j.val) (o.min' hne)) :
          i = j := by
        by_contra hne_ij
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm (Ne.symm hne_ij)
            (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne_ij)))
        have hfix : (σ ^ (j.val - i.val)) (o.min' hne) = o.min' hne :=
          (σ ^ i.val).injective (by rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hij])
        have hdvd := (pow_apply_eq_self_iff_cycleLength_dvd σ (o.min' hne) _).mp hfix
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
        have hjlt := j.isLt
        omega
      exact hinj a b hpow
    · intro a
      dsimp only [finSuccMod]
      rw [← mul_apply, ← pow_succ']
      by_cases hlast : a.val + 1 = k
      · simp [hlast, hx₀_pow]
      · rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
    · dsimp only
      refine o.min'_le _ ?_
      have ho_min : o.min' hne ∈ σ.cycleOrbit x := hxo.symm ▸ o.min'_mem hne
      have hsc : σ.SameCycle (o.min' hne) ((σ ^ a.val) (o.min' hne)) := ⟨a.val, rfl⟩
      have hmem : (σ ^ a.val) (o.min' hne) ∈ σ.cycleOrbit x :=
        mem_cycleOrbit_iff.mpr ((mem_cycleOrbit_iff.mp ho_min).trans hsc)
      exact (congrArg (fun s ↦ (σ ^ a.val) (o.min' hne) ∈ s) hxo).mp hmem
  · rintro ⟨htup, hmin⟩
    have ho_eq : Finset.univ.image tup = σ.cycleOrbit (tup ⟨0, hk⟩) :=
      htup.image_eq_cycleOrbit ⟨0, hk⟩
    have ho_mem : σ.cycleOrbit (tup ⟨0, hk⟩) ∈
        (Finset.univ.image σ.cycleOrbit).filter (fun o ↦ #o = k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [← ho_eq, Finset.card_image_of_injective _ htup.1, Finset.card_fin]
    have hne : (σ.cycleOrbit (tup ⟨0, hk⟩)).Nonempty :=
      ⟨tup ⟨0, hk⟩, self_mem_cycleOrbit σ _⟩
    have hmin_eq : (σ.cycleOrbit (tup ⟨0, hk⟩)).min' hne = tup ⟨0, hk⟩ := by
      refine le_antisymm (Finset.min'_le _ _ (self_mem_cycleOrbit σ _))
        (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      rw [← ho_eq, Finset.mem_image] at hy
      obtain ⟨a, -, rfl⟩ := hy
      exact hmin a
    rw [canonCycleTuples, Finset.mem_image]
    refine ⟨⟨σ.cycleOrbit (tup ⟨0, hk⟩), ho_mem⟩, Finset.mem_attach _ _, ?_⟩
    funext a
    dsimp only
    rw [hmin_eq]
    simpa [Nat.mod_eq_of_lt a.isLt] using htup.pow_apply a.val ⟨0, hk⟩

/-- Number of canonical $k$-cycle tuples equals `cycleCount σ k` ($0 < k$). -/
theorem card_canonCycleTuples (σ : Perm α) {k : ℕ} (hk : 0 < k) :
    #(canonCycleTuples σ hk) = cycleCount σ k := by
  classical
  rw [canonCycleTuples, Finset.card_image_of_injective, Finset.card_attach,
    cycleCount_eq_card_orbits]
  rintro ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩ heq
  have h1 := congrFun heq ⟨0, hk⟩
  dsimp only [Fin.val_zero] at h1
  simp only [pow_zero, Perm.one_apply] at h1
  obtain ⟨h1_im, _⟩ := Finset.mem_filter.mp ho₁
  obtain ⟨h2_im, _⟩ := Finset.mem_filter.mp ho₂
  obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp h1_im
  obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp h2_im
  have hm₁ := Finset.min'_mem _ ⟨x₁, self_mem_cycleOrbit σ x₁⟩
  have hm₂ := Finset.min'_mem _ ⟨x₂, self_mem_cycleOrbit σ x₂⟩
  rw [h1] at hm₁
  have hsc₁ : σ.SameCycle x₁ _ := mem_cycleOrbit_iff.mp hm₁
  have hsc₂ : σ.SameCycle x₂ _ := mem_cycleOrbit_iff.mp hm₂
  exact Subtype.ext (cycleOrbit_eq_iff_sameCycle.mpr (hsc₁.trans hsc₂.symm))

end CanonSet

section DisjointCycleExtract

private lemma finSuccMod_inj {k : ℕ} (hk : 0 < k) : Function.Injective (finSuccMod hk) := by
  intro a₁ a₂ h
  have hval := congrArg Fin.val h
  dsimp [finSuccMod] at hval
  have h1 : a₁.val + 1 ≤ k := a₁.isLt
  have h2 : a₂.val + 1 ≤ k := a₂.isLt
  ext
  rcases eq_or_lt_of_le h1 with h1e | h1l <;> rcases eq_or_lt_of_le h2 with h2e | h2l
  · omega
  · rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2l] at hval; omega
  · rw [h2e, Nat.mod_self, Nat.mod_eq_of_lt h1l] at hval; omega
  · rw [Nat.mod_eq_of_lt h1l, Nat.mod_eq_of_lt h2l] at hval; omega

private lemma cycleExtractStep_eq {α : Type*} {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → α) (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂))))
    {j₁ j₂ : Fin r} {a₁ : Fin (k j₁)} {a₂ : Fin (k j₂)} (h : tup j₁ a₁ = tup j₂ a₂) :
    tup j₁ (finSuccMod (hk j₁) a₁) = tup j₂ (finSuccMod (hk j₂) a₂) := by
  rcases eq_or_ne j₁ j₂ with rfl | hne
  · rw [hinj j₁ h]
  · exact absurd ⟨a₂, h.symm⟩ (Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩)

private lemma cycleExtractPres {α : Type*} [DecidableEq α] {r : ℕ} {k : Fin r → ℕ}
    (hk : ∀ j, 0 < k j) (tup : ∀ j : Fin r, Fin (k j) → α)
    {σ : Perm α} (hσ : ∀ j, IsCycleTuple σ (hk j) (tup j)) :
    ∀ x : α, σ x ∉ Finset.univ.biUnion (fun j ↦ Finset.univ.image (tup j)) ↔
      x ∉ Finset.univ.biUnion (fun j ↦ Finset.univ.image (tup j)) := by
  let I : Finset α := Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)
  have hI_mem (x : α) : x ∈ I ↔ ∃ j : Fin r, ∃ a : Fin (k j), tup j a = x := by simp [I]
  intro x
  have hfwd (y : α) : y ∈ I → σ y ∈ I := fun hy ↦ by
    obtain ⟨j, a, rfl⟩ := (hI_mem y).mp hy
    rw [(hσ j).2 a]
    exact (hI_mem _).mpr ⟨j, _, rfl⟩
  refine not_congr ⟨fun hσx ↦ ?_, hfwd x⟩
  obtain ⟨j, a, ha⟩ := (hI_mem (σ x)).mp hσx
  let a0 : Fin (k j) := ⟨(a.val + k j - 1) % k j, Nat.mod_lt _ (hk j)⟩
  have hsucc : finSuccMod (hk j) a0 = a := by
    ext; dsimp [finSuccMod, a0]
    have ha_lt := a.isLt
    rcases eq_or_ne a.val 0 with ha0 | han0
    · have hk1 : 1 ≤ k j := hk j
      rw [ha0, Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt (hk j) zero_lt_one), Nat.sub_add_cancel hk1, Nat.mod_self]
    · have heq : (a.val + k j - 1) % k j = a.val - 1 := by
        rw [show a.val + k j - 1 = (a.val - 1) + k j by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [heq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha_lt]
  have hx_eq : σ x = σ (tup j a0) := by rw [(hσ j).2 a0, hsucc, ha]
  rw [σ.injective hx_eq]
  exact (hI_mem _).mpr ⟨j, a0, rfl⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Given `r` pairwise disjoint injective cycle tuples in `α`, permutations containing all `r`
cycles biject cleanly onto permutations of the complement of the covered elements. -/
private def cycleExtractEquiv {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → α)
    (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂)))) :
    {σ : Perm α // ∀ j, IsCycleTuple σ (hk j) (tup j)} ≃
      Perm {x : α // x ∉ Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)} :=
  let I : Finset α := Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)
  have hI_mem (x : α) : x ∈ I ↔ ∃ j : Fin r, ∃ a : Fin (k j), tup j a = x := by simp [I]
  let g : α → α := fun x ↦ if hx : x ∈ I then
    let j := ((hI_mem x).mp hx).choose
    let a := ((hI_mem x).mp hx).choose_spec.choose
    tup j (finSuccMod (hk j) a) else x
  have hg_tup (j : Fin r) (a : Fin (k j)) : g (tup j a) = tup j (finSuccMod (hk j) a) := by
    have hx : tup j a ∈ I := (hI_mem _).mpr ⟨j, a, rfl⟩
    dsimp only [g]; rw [dite_eq_left hx]
    exact cycleExtractStep_eq hk tup hinj hdisj
      ((hI_mem (tup j a)).mp hx).choose_spec.choose_spec
  have hf_inj : Set.InjOn g (I : Set α) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_biUnion.mp hx₁
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp hx₂
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp hj₂
    rw [hg_tup j₁ a₁, hg_tup j₂ a₂] at heq
    rcases eq_or_ne j₁ j₂ with rfl | hne
    · rw [finSuccMod_inj (hk j₁) (hinj j₁ heq)]
    · exact absurd ⟨_, heq.symm⟩ (Set.disjoint_left.mp (hdisj hne) ⟨_, rfl⟩)
  have hg_bij_I : ∀ x ∈ I, g x ∈ I := fun x hx ↦ by
    dsimp [g]; rw [dite_eq_left hx]; exact (hI_mem _).mpr ⟨_, _, rfl⟩
  have hg_img : I.image g = I :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hg_bij_I x hx)
      (by rw [Finset.card_image_of_injOn hf_inj])
  { toFun := fun σ ↦ σ.1.subtypePerm (cycleExtractPres hk tup σ.2)
    invFun := fun τ ↦ ⟨
      { toFun := fun x ↦ if hx : x ∈ I then g x else (τ ⟨x, hx⟩).1
        invFun := fun y ↦ if hy : y ∈ I then (Finset.mem_image.mp (hg_img ▸ hy)).choose
          else (τ.symm ⟨y, hy⟩).1
        left_inv := fun x ↦ by
          dsimp only
          by_cases hx : x ∈ I
          · have hgx : g x ∈ I := hg_bij_I x hx
            have hgx' : g x ∈ I.image g := by rwa [hg_img]
            rw [dite_eq_left hx, dite_eq_left hgx]
            have hspec := (Finset.mem_image.mp hgx').choose_spec
            exact hf_inj hspec.1 hx hspec.2
          · have htx : (τ ⟨x, hx⟩).1 ∉ I := (τ ⟨x, hx⟩).2
            rw [dite_eq_right hx, dite_eq_right htx]
            exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
        right_inv := fun y ↦ by
          dsimp only
          by_cases hy : y ∈ I
          · have hy' : y ∈ I.image g := by rwa [hg_img]
            have hspec := (Finset.mem_image.mp hy').choose_spec
            rw [dite_eq_left hy, dite_eq_left hspec.1, hspec.2]
          · have hty : (τ.symm ⟨y, hy⟩).1 ∉ I := (τ.symm ⟨y, hy⟩).2
            rw [dite_eq_right hy, dite_eq_right hty]
            exact congrArg Subtype.val (τ.apply_symm_apply ⟨y, hy⟩) },
      fun j ↦ ⟨hinj j, fun a ↦ by
        rw [Equiv.coe_fn_mk, dite_eq_left ((hI_mem _).mpr ⟨j, a, rfl⟩), hg_tup j a]⟩⟩
    left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Perm.ext fun x ↦ by
      dsimp only; rw [Equiv.coe_fn_mk]
      by_cases hx : x ∈ I
      · rw [dite_eq_left hx]
        obtain ⟨j, a, rfl⟩ := (hI_mem x).mp hx
        rw [hg_tup j a, (hσ j).2 a]
      · rw [dite_eq_right hx, subtypePerm_apply]
    right_inv := fun τ ↦ Perm.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      rw [subtypePerm_apply]
      change (if hx' : x ∈ I then g x else (τ ⟨x, hx'⟩).1) = (τ ⟨x, hx⟩).1
      exact dite_eq_right hx }

private lemma cycleOrbit_subtypePerm_notMem {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → α)
    (σ : {σ : Perm α // ∀ j, IsCycleTuple σ (hk j) (tup j)})
    (hpres : ∀ x : α, σ.1 x ∉ Finset.univ.biUnion (fun j ↦ Finset.univ.image (tup j)) ↔
      x ∉ Finset.univ.biUnion (fun j ↦ Finset.univ.image (tup j)))
    {x : α} (hxI : x ∉ Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)) :
    ((σ.1.subtypePerm
        (p := fun y : α ↦ y ∉ Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j))
        hpres).cycleOrbit ⟨x, hxI⟩).map (Function.Embedding.subtype _) = σ.1.cycleOrbit x := by
  ext y
  rw [Finset.mem_map, mem_cycleOrbit_iff]
  constructor
  · rintro ⟨⟨z, hzI⟩, hz, rfl⟩
    exact sameCycle_subtypePerm.mp (mem_cycleOrbit_iff.mp hz)
  · intro hy
    have hyI : y ∉ Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j) := by
      intro hy_in
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hy_in
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
      have hxo : x ∈ σ.1.cycleOrbit (tup j a) := mem_cycleOrbit_iff.mpr hy.symm
      rw [← (σ.2 j).image_eq_cycleOrbit a] at hxo
      exact hxI (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxo⟩)
    exact ⟨⟨y, hyI⟩, mem_cycleOrbit_iff.mpr (sameCycle_subtypePerm.mpr hy), rfl⟩

private lemma cycleCount_cycleExtractEquiv {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → α)
    (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂))))
    (σ : {σ : Perm α // ∀ j, IsCycleTuple σ (hk j) (tup j)}) (m : ℕ) :
    cycleCount σ.1 m =
      #{j : Fin r | k j = m} +
        (cycleCount (cycleExtractEquiv hk tup hinj hdisj σ)) m := by
  let I : Finset α := Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)
  let τ : Perm {x : α // x ∉ I} := σ.1.subtypePerm (cycleExtractPres hk tup σ.2)
  change cycleCount σ.1 m = #{j : Fin r | k j = m} + cycleCount τ m
  rw [cycleCount_eq_card_orbits, cycleCount_eq_card_orbits]
  let O₁ : Finset (Finset α) :=
    (Finset.univ.filter fun j : Fin r ↦ k j = m).image fun j ↦ Finset.univ.image (tup j)
  let O₂ : Finset (Finset α) :=
    ((Finset.univ.image τ.cycleOrbit).filter fun o ↦ #o = m).image
      fun o ↦ o.map (Function.Embedding.subtype fun x : α ↦ x ∉ I)
  have hO₁_inj : Set.InjOn (fun j : Fin r ↦ Finset.univ.image (tup j))
      (Finset.univ.filter fun j : Fin r ↦ k j = m) := fun j₁ _ j₂ _ heq ↦ by
    by_contra hne
    have hmem : tup j₁ ⟨0, hk j₁⟩ ∈ Finset.univ.image (tup j₁) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    dsimp only at heq
    rw [heq, Finset.mem_image] at hmem
    obtain ⟨a, -, ha⟩ := hmem
    exact Set.disjoint_left.mp (hdisj hne) ⟨⟨0, hk j₁⟩, rfl⟩ ⟨a, ha⟩
  have hO₂_inj : Function.Injective (fun o : Finset {x : α // x ∉ I} ↦
      o.map (Function.Embedding.subtype fun x : α ↦ x ∉ I)) := fun o₁ o₂ heq ↦ by
    ext ⟨x, hx⟩
    have := Finset.ext_iff.mp heq x
    simpa [hx] using this
  have hdisjO : _root_.Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]
    intro o ho1 ho2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ho1
    obtain ⟨o', -, ho'⟩ := Finset.mem_image.mp ho2
    have hmem : tup j ⟨0, hk j⟩ ∈ Finset.univ.image (tup j) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← ho', Finset.mem_map] at hmem
    obtain ⟨⟨x, hxI⟩, -, rfl⟩ := hmem
    exact hxI (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hunion : (Finset.univ.image σ.1.cycleOrbit).filter (fun o ↦ #o = m) = O₁ ∪ O₂ := by
    ext o
    rw [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ho_im, ho_card⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho_im
      by_cases hxI : x ∈ I
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxI
        obtain ⟨a, -, hx_eq⟩ := Finset.mem_image.mp hj
        rw [← hx_eq] at ho_card ⊢
        have hoid : σ.1.cycleOrbit (tup j a) = Finset.univ.image (tup j) :=
          ((σ.2 j).image_eq_cycleOrbit a).symm
        rw [hoid] at ho_card ⊢
        refine Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
        simpa [Finset.card_image_of_injective _ (hinj j)] using ho_card
      · have heqo := cycleOrbit_subtypePerm_notMem hk tup σ (cycleExtractPres hk tup σ.2) hxI
        refine Or.inr (Finset.mem_image.mpr
          ⟨τ.cycleOrbit ⟨x, hxI⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, heqo⟩)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [← heqo, Finset.card_map] at ho_card
          exact ho_card
    · rintro (ho1 | ho2)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho1
        have hkm : k j = m := (Finset.mem_filter.mp hj).2
        refine ⟨?_, by rw [Finset.card_image_of_injective _ (hinj j), Finset.card_fin, hkm]⟩
        rw [(σ.2 j).image_eq_cycleOrbit ⟨0, hk j⟩]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp ho2
        obtain ⟨ho'_im, ho'_card⟩ := Finset.mem_filter.mp ho'
        obtain ⟨⟨x, hxI⟩, -, rfl⟩ := Finset.mem_image.mp ho'_im
        have heqo := cycleOrbit_subtypePerm_notMem hk tup σ (cycleExtractPres hk tup σ.2) hxI
        rw [heqo]
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          by rw [← heqo, Finset.card_map]; exact ho'_card⟩
  rw [hunion, Finset.card_union_of_disjoint hdisjO,
    Finset.card_image_of_injOn hO₁_inj, Finset.card_image_of_injective _ hO₂_inj]

end DisjointCycleExtract

end CycleTuples

section CycleWeightedModel

/-- Unnormalized cycle-weight factor $\prod_{k=1}^{|\alpha|} \theta_k^{C_k(\sigma)}$ for a
permutation $\sigma \in \mathrm{Perm}(\alpha)$. -/
def cycleWeight (θ : ℕ → ℝ≥0) {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℝ≥0 :=
  ∏ k ∈ Finset.Icc 1 (Fintype.card α), θ k ^ cycleCount σ k

/-- Definitional unfolding of `cycleWeight`. -/
theorem cycleWeight_def (θ : ℕ → ℝ≥0) {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleWeight θ σ = ∏ k ∈ Finset.Icc 1 (Fintype.card α), θ k ^ cycleCount σ k := rfl

/-- `cycleWeight θ σ` coincides with any larger truncation `Finset.Icc 1 M` (`|α| ≤ M`). -/
theorem cycleWeight_eq_prod_Icc (θ : ℕ → ℝ≥0) {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) {M : ℕ} (hM : Fintype.card α ≤ M) :
    cycleWeight θ σ = ∏ k ∈ Finset.Icc 1 M, θ k ^ cycleCount σ k := by
  rw [cycleWeight_def]
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hM) fun k hk hnot ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hgt : Fintype.card α < k := by
    by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩)
  rw [cycleCount_eq_zero_of_lt σ hgt, pow_zero]

/-- Conjugating a permutation by a bijection preserves its cycle weight. -/
theorem cycleWeight_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (θ : ℕ → ℝ≥0) (e : α ≃ β) (σ : Perm α) :
    cycleWeight θ (Equiv.permCongr e σ) = cycleWeight θ σ := by
  rw [cycleWeight_def, cycleWeight_def, Fintype.card_congr e]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [cycleCount_congr]

/-- Cycle weights are invariant under constant weights `1`. -/
@[simp]
theorem cycleWeight_one {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycleWeight (fun _ ↦ 1) σ = 1 := by
  simp [cycleWeight_def]

/-- Normalization constant $h_n = (n!)^{-1} \sum_{\pi \in \mathfrak{S}_n} \prod_{k \ge 1}
\theta_k^{C_k(\pi)}$. -/
def cycleWeightNorm (θ : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (n.factorial : ℝ≥0)⁻¹ * ∑ σ : Perm (Fin n), cycleWeight θ σ

/-- Definitional unfolding of `cycleWeightNorm`. -/
theorem cycleWeightNorm_def (θ : ℕ → ℝ≥0) (n : ℕ) :
    cycleWeightNorm θ n = (n.factorial : ℝ≥0)⁻¹ * ∑ σ : Perm (Fin n), cycleWeight θ σ := rfl

@[simp]
theorem cycleWeightNorm_zero (θ : ℕ → ℝ≥0) : cycleWeightNorm θ 0 = 1 := by
  simp [cycleWeightNorm_def, cycleWeight_def]

@[simp]
theorem cycleWeightNorm_const_one (n : ℕ) : cycleWeightNorm (fun _ ↦ 1) n = 1 := by
  rw [cycleWeightNorm_def]
  simp only [cycleWeight_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Total sum of unnormalized weights over `Perm (Fin n)` equals `n! * cycleWeightNorm θ n`. -/
theorem sum_cycleWeight_eq (θ : ℕ → ℝ≥0) (n : ℕ) :
    ∑ σ : Perm (Fin n), cycleWeight θ σ = (n.factorial : ℝ≥0) * cycleWeightNorm θ n := by
  rw [cycleWeightNorm_def, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- Total sum of unnormalized weights over `Perm α` depends only on `|α|`. -/
theorem sum_cycleWeight_eq_of_fintype (θ : ℕ → ℝ≥0) {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ σ : Perm α, cycleWeight θ σ =
      ((Fintype.card α).factorial : ℝ≥0) * cycleWeightNorm θ (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← sum_cycleWeight_eq θ (Fintype.card α)]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ ↦ (cycleWeight_congr θ e σ).symm

/-- Cycle-weighted probability measure on `Perm (Fin n)`. When `cycleWeightNorm θ n = 0`
(impossible whenever all $\theta_k > 0$), totalizes to `0`. -/
def cycleWeightedMeasure (θ : ℕ → ℝ≥0) (n : ℕ) [MeasurableSpace (Perm (Fin n))] :
    Measure (Perm (Fin n)) :=
  ∑ σ : Perm (Fin n),
    ((cycleWeight θ σ : ℝ≥0∞) / ((cycleWeightNorm θ n : ℝ≥0∞) * (n.factorial : ℝ≥0∞))) •
      Measure.dirac σ

/-- Definitional unfolding of `cycleWeightedMeasure`. -/
theorem cycleWeightedMeasure_def (θ : ℕ → ℝ≥0) (n : ℕ) [MeasurableSpace (Perm (Fin n))] :
    cycleWeightedMeasure θ n =
      ∑ σ : Perm (Fin n),
        ((cycleWeight θ σ : ℝ≥0∞) / ((cycleWeightNorm θ n : ℝ≥0∞) * (n.factorial : ℝ≥0∞))) •
          Measure.dirac σ := rfl

/-- Point-mass probability under `cycleWeightedMeasure θ n` at $\pi \in \mathfrak{S}_n$. -/
theorem cycleWeightedMeasure_singleton (θ : ℕ → ℝ≥0) (n : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (π : Perm (Fin n)) :
    cycleWeightedMeasure θ n {π} =
      (cycleWeight θ π : ℝ≥0∞) / ((cycleWeightNorm θ n : ℝ≥0∞) * (n.factorial : ℝ≥0∞)) := by
  classical
  rw [cycleWeightedMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton π), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton π),
    _root_.Set.indicator_apply, _root_.Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Real point-mass probability under `cycleWeightedMeasure θ n` at $\pi \in \mathfrak{S}_n$. -/
theorem cycleWeightedMeasure_real_singleton (θ : ℕ → ℝ≥0) (n : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (π : Perm (Fin n)) :
    (cycleWeightedMeasure θ n).real {π} =
      (cycleWeight θ π : ℝ) / ((cycleWeightNorm θ n : ℝ) * (n.factorial : ℝ)) := by
  rw [Measure.real, cycleWeightedMeasure_singleton, ENNReal.toReal_div]
  simp [ENNReal.toReal_mul]

/-- Total mass of `cycleWeightedMeasure θ n` equals `1` whenever `0 < cycleWeightNorm θ n`. -/
theorem cycleWeightedMeasure_univ {θ : ℕ → ℝ≥0} {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (hn : 0 < cycleWeightNorm θ n) :
    cycleWeightedMeasure θ n _root_.Set.univ = 1 := by
  rw [cycleWeightedMeasure_def, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ← ENNReal.sum_div]
  have hsum : ∑ σ : Perm (Fin n), (cycleWeight θ σ : ℝ≥0∞) =
      (cycleWeightNorm θ n : ℝ≥0∞) * (n.factorial : ℝ≥0∞) := by
    have hs := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (sum_cycleWeight_eq θ n)
    simpa [ENNReal.coe_mul, mul_comm] using hs
  rw [hsum, ENNReal.div_self]
  · exact mul_ne_zero (ENNReal.coe_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)

/-- Whenever `0 < cycleWeightNorm θ n`, `cycleWeightedMeasure θ n` is a probability measure. -/
theorem isProbabilityMeasure_cycleWeightedMeasure {θ : ℕ → ℝ≥0} {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] (hn : 0 < cycleWeightNorm θ n) :
    IsProbabilityMeasure (cycleWeightedMeasure θ n) :=
  ⟨cycleWeightedMeasure_univ hn⟩

/-- With constant weights `θ _ = 1`, `cycleWeightedMeasure (fun _ ↦ 1) n` coincides with
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem cycleWeightedMeasure_const_one (n : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    cycleWeightedMeasure (fun _ ↦ 1) n = Equiv.Perm.uniformMeasure (Fin n) := by
  classical
  ext s hs
  have hpts (μ : Measure (Perm (Fin n))) :
      μ s = ∑ σ ∈ Finset.univ.filter (· ∈ s), μ {σ} := by
    conv_lhs => rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext σ; simp]
    exact MeasureTheory.sum_measure_singleton.symm
  rw [hpts (cycleWeightedMeasure _ n), hpts (Equiv.Perm.uniformMeasure (Fin n))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [cycleWeightedMeasure_singleton, cycleWeight_one, cycleWeightNorm_const_one,
    ENNReal.coe_one, one_mul, uniformMeasure_singleton, Fintype.card_fin, one_div]

/-- Exact finite-$n$ probability that a cycle-weighted random permutation contains $r$ specified
disjoint cycles of lengths $k_1, \dots, k_r$ with sum $s$. -/
theorem cycleWeightedMeasure_real_contains_cycles (θ : ℕ → ℝ≥0) (n : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 0 < cycleWeightNorm θ n)
    {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → Fin n)
    (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂)))) :
    (cycleWeightedMeasure θ n).real
        {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup j)} =
      ((cycleWeightNorm θ (n - ∑ j : Fin r, k j) : ℝ) *
        (((n - ∑ j : Fin r, k j).factorial : ℝ)) /
        ((cycleWeightNorm θ n : ℝ) * (n.factorial : ℝ))) *
        ∏ j : Fin r, (θ (k j) : ℝ) := by
  classical
  let s : ℕ := ∑ j : Fin r, k j
  let E : Finset (Perm (Fin n)) := Finset.univ.filter fun σ ↦ ∀ j, IsCycleTuple σ (hk j) (tup j)
  have hE_eq : {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup j)} = (E : Set _) := by
    ext σ; simp [E]
  have hE_real : (cycleWeightedMeasure θ n).real (E : Set (Perm (Fin n))) =
      ∑ σ ∈ E, (cycleWeightedMeasure θ n).real {σ} := by
    rw [Measure.real, ← MeasureTheory.sum_measure_singleton (s := E),
      ENNReal.toReal_sum fun σ _ ↦ by
        rw [cycleWeightedMeasure_singleton]
        exact ENNReal.div_ne_top ENNReal.coe_ne_top
          (mul_ne_zero (ENNReal.coe_ne_zero.mpr hn.ne')
            (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))]
    rfl
  rw [hE_eq, hE_real]
  simp_rw [cycleWeightedMeasure_real_singleton, ← Finset.sum_div]
  let I : Finset (Fin n) := Finset.univ.biUnion fun j ↦ Finset.univ.image (tup j)
  have hI_card : #I = s := by
    rw [Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (hinj _), Finset.card_univ, Fintype.card_fin]
      rfl
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨a₂, -, ha₂⟩ := Finset.mem_image.mp hx₂
        exact Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
  have hcard_compl : Fintype.card {x : Fin n // x ∉ I} = n - s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI_card]
  have hs_le : s ≤ n := by
    rw [← hI_card]
    exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  let eqv := cycleExtractEquiv hk tup hinj hdisj
  have hweight (σ : {σ : Perm (Fin n) // ∀ j, IsCycleTuple σ (hk j) (tup j)}) :
      cycleWeight θ σ.1 = (∏ j : Fin r, θ (k j)) * cycleWeight θ (eqv σ) := by
    have hk_le (j : Fin r) : k j ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hs_le
    rw [cycleWeight_def, cycleWeight_eq_prod_Icc θ (eqv σ) (M := n)
        (by rw [hcard_compl]; exact Nat.sub_le n s), Fintype.card_fin]
    have hcount (m : ℕ) : cycleCount σ.1 m = #{j : Fin r | k j = m} + (cycleCount (eqv σ)) m :=
      cycleCount_cycleExtractEquiv hk tup hinj hdisj σ m
    simp_rw [hcount, pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod_fib : ∏ m ∈ Finset.Icc 1 n, θ m ^ #{j : Fin r | k j = m} =
        ∏ j : Fin r, θ (k j) := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 n)
        (g := k) (f := fun j ↦ θ (k j)) (fun j _ ↦ Finset.mem_Icc.mpr ⟨hk j, hk_le j⟩)
      rw [← hfib]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    exact hprod_fib
  have hsum_w : ∑ σ ∈ E, (cycleWeight θ σ : ℝ) =
      (∏ j : Fin r, (θ (k j) : ℝ)) *
        ((cycleWeightNorm θ (n - s) : ℝ) * ((n - s).factorial : ℝ)) := by
    have hcoe_sum : (∑ σ ∈ E, (cycleWeight θ σ : ℝ)) =
        ((∑ σ : {σ : Perm (Fin n) // ∀ j, IsCycleTuple σ (hk j) (tup j)},
          cycleWeight θ σ.1 : ℝ≥0) : ℝ) := by
      rw [← NNReal.coe_sum]
      exact congrArg NNReal.toReal (Finset.sum_subtype E
        (p := fun σ : Perm (Fin n) ↦ ∀ j : Fin r, IsCycleTuple σ (hk j) (tup j))
        (fun σ ↦ by simp [E]) (fun σ ↦ cycleWeight θ σ))
    rw [hcoe_sum]
    have hsum_eqv :
        (∑ σ : {σ : Perm (Fin n) // ∀ j, IsCycleTuple σ (hk j) (tup j)}, cycleWeight θ σ.1) =
          (∏ j : Fin r, θ (k j)) *
            (((n - s).factorial : ℝ≥0) * cycleWeightNorm θ (n - s)) := by
      simp_rw [hweight, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl), sum_cycleWeight_eq_of_fintype θ, hcard_compl]
    rw [hsum_eqv]
    simp [mul_comm, mul_assoc]
  rw [hsum_w]
  dsimp only [s]
  ring

/-- Two distinct canonical cycle tuples of the same permutation have disjoint ranges
(equivalently, distinct cycle orbits). -/
theorem IsCanonCycleTuple.disjoint_of_ne {α : Type*} [LinearOrder α]
    {σ : Perm α} {k₁ k₂ : ℕ} {hk₁ : 0 < k₁} {hk₂ : 0 < k₂}
    {tup₁ : Fin k₁ → α} {tup₂ : Fin k₂ → α}
    (h₁ : IsCanonCycleTuple σ hk₁ tup₁) (h₂ : IsCanonCycleTuple σ hk₂ tup₂)
    (hne : (⟨k₁, tup₁⟩ : Σ k, Fin k → α) ≠ ⟨k₂, tup₂⟩) :
    _root_.Disjoint (_root_.Set.range tup₁) (_root_.Set.range tup₂) := by
  classical
  rw [_root_.Set.disjoint_left]
  rintro x ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
  have hstep (k : ℕ) (hk : 0 < k) (t : Fin k → α) (ht : IsCycleTuple σ hk t) (a b : Fin k) :
      ∃ m : ℕ, (σ ^ m) (t a) = t b := by
    let d : ℕ := (b.val + k - a.val % k) % k
    have hm : (a.val + d) % k = b.val := by
      have ha : a.val < k := a.isLt
      have hb : b.val < k := b.isLt
      dsimp only [d]
      rw [Nat.mod_eq_of_lt ha]
      rcases le_or_gt a.val b.val with hab | hba
      · have heq : (b.val + k - a.val) % k = b.val - a.val := by
          rw [show b.val + k - a.val = (b.val - a.val) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [heq, Nat.add_sub_cancel' hab, Nat.mod_eq_of_lt hb]
      · have heq : (b.val + k - a.val) % k = b.val + k - a.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [heq, show a.val + (b.val + k - a.val) = b.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hb]
    refine ⟨d, ?_⟩
    rw [ht.pow_apply d a]
    congr 1; ext; exact hm
  have hsub₁ : Finset.univ.image tup₁ ⊆ Finset.univ.image tup₂ := by
    intro y hy
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm⟩ := hstep k₁ hk₁ tup₁ h₁.1 a₁ b₁
    rw [← hm, ← ha₂, h₂.1.pow_apply]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsub₂ : Finset.univ.image tup₂ ⊆ Finset.univ.image tup₁ := by
    intro y hy
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨m, hm⟩ := hstep k₂ hk₂ tup₂ h₂.1 a₂ b₂
    rw [← hm, ha₂, h₁.1.pow_apply]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have himg_eq : Finset.univ.image tup₁ = Finset.univ.image tup₂ := le_antisymm hsub₁ hsub₂
  have hk_eq : k₁ = k₂ := by
    have hc := congrArg Finset.card himg_eq
    rwa [Finset.card_image_of_injective _ h₁.1.1, Finset.card_image_of_injective _ h₂.1.1,
      Finset.card_fin, Finset.card_fin] at hc
  subst hk_eq
  have hmem₁ : tup₂ ⟨0, hk₁⟩ ∈ Finset.univ.image tup₁ := by
    rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hmem₂ : tup₁ ⟨0, hk₁⟩ ∈ Finset.univ.image tup₂ := by
    rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨b₁, -, hb₁⟩ := Finset.mem_image.mp hmem₁
  obtain ⟨b₂, -, hb₂⟩ := Finset.mem_image.mp hmem₂
  have h0_eq : tup₁ ⟨0, hk₁⟩ = tup₂ ⟨0, hk₁⟩ :=
    le_antisymm (hb₁ ▸ h₁.2 b₁) (hb₂ ▸ h₂.2 b₂)
  have htup_eq : tup₁ = tup₂ := funext fun a ↦ by
    simpa [Nat.mod_eq_of_lt a.isLt] using
      (h₁.1.pow_apply a.val ⟨0, hk₁⟩).symm.trans
        ((congrArg (⇑(σ ^ a.val)) h0_eq).trans (h₂.1.pow_apply a.val ⟨0, hk₁⟩))
  exact hne (congrArg (Sigma.mk k₁) htup_eq)

end CycleWeightedModel

section StabilityAndLemmaPcycles

/-- The stability condition: $\lim_{n \to \infty} h_{n-1} / h_n = 1$. -/
def CycleWeightStable (θ : ℕ → ℝ≥0) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (cycleWeightNorm θ (n - 1) : ℝ) / (cycleWeightNorm θ n : ℝ))
    Filter.atTop (𝓝 1)

/-- Definitional unfolding of `CycleWeightStable`. -/
theorem cycleWeightStable_def (θ : ℕ → ℝ≥0) :
    CycleWeightStable θ ↔
      Filter.Tendsto (fun n : ℕ ↦ (cycleWeightNorm θ (n - 1) : ℝ) / (cycleWeightNorm θ n : ℝ))
        Filter.atTop (𝓝 1) := Iff.rfl

/-- Stability forces `0 < cycleWeightNorm θ n` for all sufficiently large `n`. -/
theorem CycleWeightStable.eventually_pos {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ) :
    ∀ᶠ n in Filter.atTop, 0 < cycleWeightNorm θ n := by
  have hne : ∀ᶠ n in Filter.atTop,
      (cycleWeightNorm θ (n - 1) : ℝ) / (cycleWeightNorm θ n : ℝ) ≠ 0 :=
    hθ.eventually_ne one_ne_zero
  filter_upwards [hne] with n hn
  by_contra hle
  have hz : cycleWeightNorm θ n = 0 := le_antisymm (not_lt.mp hle) bot_le
  simp [hz] at hn

/-- Under stability, $h_{n-s} / h_n \to 1$ as $n \to \infty$ for every fixed $s \in \mathbb{N}$. -/
theorem CycleWeightStable.tendsto_div_sub {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ) (s : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (cycleWeightNorm θ (n - s) : ℝ) / (cycleWeightNorm θ n : ℝ))
      Filter.atTop (𝓝 1) := by
  induction s with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hθ.eventually_pos] with n hn
    simp [div_self (NNReal.coe_ne_zero.mpr hn.ne')]
  | succ s ih =>
    have hshift : Filter.Tendsto
        (fun n : ℕ ↦ (cycleWeightNorm θ (n - 1 - s) : ℝ) / (cycleWeightNorm θ (n - 1) : ℝ))
        Filter.atTop (𝓝 1) :=
      ih.comp (Filter.tendsto_sub_atTop_nat 1)
    have hmul : Filter.Tendsto (fun n : ℕ ↦
        ((cycleWeightNorm θ (n - 1 - s) : ℝ) / (cycleWeightNorm θ (n - 1) : ℝ)) *
        ((cycleWeightNorm θ (n - 1) : ℝ) / (cycleWeightNorm θ n : ℝ))) Filter.atTop (𝓝 (1 * 1)) :=
      hshift.mul hθ
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [(Filter.tendsto_sub_atTop_nat 1).eventually hθ.eventually_pos,
      hθ.eventually_pos] with n hn1 hn
    rw [show n - 1 - s = n - (s + 1) by omega]
    have hne1 : (cycleWeightNorm θ (n - 1) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hn1.ne'
    have hne0 : (cycleWeightNorm θ n : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hn.ne'
    field_simp [hne1, hne0]

/-- Asymptotic factorial ratio: $(n - s)! n^s / n! \to 1$ as $n \to \infty$. -/
theorem tendsto_sub_factorial_mul_pow_div_factorial (s : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (((n - s).factorial : ℝ) * (n : ℝ) ^ s) / (n.factorial : ℝ))
      Filter.atTop (𝓝 1) := by
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range s, ((n : ℝ) / ((n : ℝ) - (j : ℝ))))
      Filter.atTop (𝓝 1) := by
    rw [show (1 : ℝ) = ∏ _j ∈ Finset.range s, (1 : ℝ) by simp]
    refine tendsto_finsetProd _ fun j _ ↦ ?_
    have hden : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (j : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ 1 / (1 - (j : ℝ) / (n : ℝ))) Filter.atTop (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub0 : (n : ℝ) - (j : ℝ) ≠ 0 := by
      have : (j : ℝ) < (n : ℝ) := mod_cast (by omega : j < n)
      linarith
    field_simp [hn0, hsub0]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  have hdesc : ((n - s).factorial : ℝ) * (n.descFactorial s : ℝ) = (n.factorial : ℝ) :=
    mod_cast Nat.factorial_mul_descFactorial hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod] at hdesc
  have hdesc_eq : (∏ j ∈ Finset.range s, ((n - j : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range s, ((n : ℝ) - (j : ℝ)) :=
    Finset.prod_congr rfl fun j hj ↦ Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hn)
  rw [hdesc_eq] at hdesc
  have hpow : (n : ℝ) ^ s = ∏ _j ∈ Finset.range s, (n : ℝ) := by simp
  have hsubf : ((n - s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc_ne : (∏ j ∈ Finset.range s, ((n : ℝ) - (j : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj_lt : j < n := (Finset.mem_range.mp hj).trans_le hn
    have : (j : ℝ) < (n : ℝ) := mod_cast hj_lt
    linarith
  rw [Finset.prod_div_distrib, ← hpow, ← hdesc]
  field_simp [hsubf, hdesc_ne]

section CycleContainmentAsymptotics

open scoped CycleDiscrete

/-- Normalized cycle-containment limit: under stability,
$n^{k_1 + \dots + k_r} \mathbb{P}(\sigma_n \text{ contains } \boldsymbol{i}^{(1)},
\dots, \boldsymbol{i}^{(r)}) \to \prod_{j=1}^r \theta_{k_j}$. -/
theorem tendsto_mul_cycleWeightedMeasure_real_contains_cycles {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ (n : ℕ), 0 < n → ∀ j : Fin r, Fin (k j) → Fin n)
    (hinj : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n) (j : Fin r), Function.Injective (tup n hn j))
    (hdisj : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n),
      Pairwise (fun j₁ j₂ ↦
        _root_.Disjoint (Set.range (tup n hn j₁)) (Set.range (tup n hn j₂)))) :
    Filter.Tendsto (fun n : ℕ ↦ if hn : 0 < n then
      (n : ℝ) ^ (∑ j : Fin r, k j) *
        (cycleWeightedMeasure θ n).real
          {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup n hn j)}
      else 0)
      Filter.atTop (𝓝 (∏ j : Fin r, (θ (k j) : ℝ))) := by
  let s : ℕ := ∑ j : Fin r, k j
  have hratio : Filter.Tendsto (fun n : ℕ ↦
      (((cycleWeightNorm θ (n - s) : ℝ) / (cycleWeightNorm θ n : ℝ)) *
        ((((n - s).factorial : ℝ) * (n : ℝ) ^ s) / (n.factorial : ℝ))) *
        ∏ j : Fin r, (θ (k j) : ℝ))
      Filter.atTop (𝓝 ((1 * 1) * ∏ j : Fin r, (θ (k j) : ℝ))) :=
    (((hθ.tendsto_div_sub s).mul (tendsto_sub_factorial_mul_pow_div_factorial s)).mul
      tendsto_const_nhds)
  rw [one_mul, one_mul] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hθ.eventually_pos, hinj, hdisj] with n hn1 hn hni hnd
  have hn0 : 0 < n := hn1
  rw [dite_eq_left hn0,
    cycleWeightedMeasure_real_contains_cycles θ n hn hk (tup n hn0) (hni hn0) (hnd hn0)]
  have hhn : (cycleWeightNorm θ n : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hn.ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  dsimp only [s]
  field_simp [hhn, hnf]

/-- Cycle-containment asymptotic: under stability,
$$
  \mathbb{P}\{\sigma_n \text{ contains the cycles } \boldsymbol{i}^{(1)}, \dots,
    \boldsymbol{i}^{(r)}\}
  \sim \frac{\prod_{j=1}^r \theta_{k_j}}{n^{k_1 + \dots + k_r}},
  \qquad n \to \infty,
$$
including when $\prod_{j=1}^r \theta_{k_j} = 0$. -/
theorem isEquivalent_cycleWeightedMeasure_real_contains_cycles {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ (n : ℕ), 0 < n → ∀ j : Fin r, Fin (k j) → Fin n)
    (hinj : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n) (j : Fin r), Function.Injective (tup n hn j))
    (hdisj : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n),
      Pairwise (fun j₁ j₂ ↦
        _root_.Disjoint (Set.range (tup n hn j₁)) (Set.range (tup n hn j₂)))) :
    (fun n : ℕ ↦ if hn : 0 < n then
      (cycleWeightedMeasure θ n).real
        {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup n hn j)}
      else 0) ~[Filter.atTop]
      (fun n : ℕ ↦ (∏ j : Fin r, (θ (k j) : ℝ)) / (n : ℝ) ^ (∑ j : Fin r, k j)) := by
  let P := ∏ j : Fin r, (θ (k j) : ℝ)
  let s : ℕ := ∑ j : Fin r, k j
  by_cases hP : P = 0
  · have hP0 : (fun n : ℕ ↦ P / (n : ℝ) ^ s) = 0 := funext fun n ↦ by simp [hP]
    rw [hP0]
    refine Asymptotics.isEquivalent_zero_iff_eventually_zero.mpr ?_
    filter_upwards [eventually_ge_atTop 1, hθ.eventually_pos, hinj, hdisj] with n hn1 hn hni hnd
    have hn0 : 0 < n := hn1
    rw [dite_eq_left hn0,
      cycleWeightedMeasure_real_contains_cycles θ n hn hk (tup n hn0) (hni hn0) (hnd hn0)]
    change _ * P = 0
    simp [hP]
  · have hlim := tendsto_mul_cycleWeightedMeasure_real_contains_cycles hθ hk tup hinj hdisj
    have hdiv : Filter.Tendsto (fun n : ℕ ↦
        (if hn : 0 < n then
          (cycleWeightedMeasure θ n).real
            {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup n hn j)}
        else 0) / (P / (n : ℝ) ^ s)) Filter.atTop (𝓝 1) := by
      have ht : Filter.Tendsto (fun n : ℕ ↦
          (if hn : 0 < n then
            (n : ℝ) ^ s * (cycleWeightedMeasure θ n).real
              {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j) (tup n hn j)}
          else 0) / P) Filter.atTop (𝓝 (P / P)) := hlim.div_const P
      rw [div_self hP] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn0_pos : 0 < n := hn1
      have hn0 : (n : ℝ) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn0_pos.ne')
      rw [dite_eq_left hn0_pos, dite_eq_left hn0_pos]
      field_simp [hP, hn0]
    exact Asymptotics.isEquivalent_of_tendsto_one hdiv

/-- Fixed 1-based positive integer tuple specialization of
`tendsto_mul_cycleWeightedMeasure_real_contains_cycles`: for fixed disjoint injective tuples
`tup : ∀ j : Fin r, Fin (k j) → ℕ` of positive integers (`1 ≤ tup j a`), embedding `tup j a - 1`
into `Fin n` for `n` at least the maximum entry yields the limiting cycle-containment product
$\prod_{j=1}^r \theta_{k_j}$. -/
theorem tendsto_mul_cycleWeightedMeasure_real_contains_fixed_cycles {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → ℕ) (hpos : ∀ j a, 1 ≤ tup j a)
    (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂)))) :
    Filter.Tendsto (fun n : ℕ ↦
      if hbound : ∀ j a, tup j a ≤ n then
        (n : ℝ) ^ (∑ j : Fin r, k j) *
          (cycleWeightedMeasure θ n).real
            {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j)
              (fun a ↦ ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) (hbound j a)⟩)}
      else 0)
      Filter.atTop (𝓝 (∏ j : Fin r, (θ (k j) : ℝ))) := by
  classical
  let M : ℕ := Finset.univ.sup fun j : Fin r ↦ Finset.univ.sup fun a : Fin (k j) ↦ tup j a
  have hle_M (j : Fin r) (a : Fin (k j)) : tup j a ≤ M :=
    (Finset.le_sup (f := fun a ↦ tup j a) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun j : Fin r ↦ Finset.univ.sup fun a ↦ tup j a) (Finset.mem_univ j))
  let tupFin (n : ℕ) (hn : 0 < n) (j : Fin r) (a : Fin (k j)) : Fin n :=
    if hb : tup j a ≤ n then ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) hb⟩ else ⟨0, hn⟩
  have hev_M : ∀ᶠ n in Filter.atTop, M ≤ n := eventually_ge_atTop M
  have hinj' : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n) (j : Fin r),
      Function.Injective (tupFin n hn j) := by
    filter_upwards [hev_M] with n hnM hn j a₁ a₂ heq
    have hb₁ : tup j a₁ ≤ n := (hle_M j a₁).trans hnM
    have hb₂ : tup j a₂ ≤ n := (hle_M j a₂).trans hnM
    dsimp only [tupFin] at heq
    rw [dite_eq_left hb₁, dite_eq_left hb₂] at heq
    have hv : tup j a₁ - 1 = tup j a₂ - 1 := congrArg Fin.val heq
    have h1 := hpos j a₁; have h2 := hpos j a₂
    exact hinj j (by omega)
  have hdisj' : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n),
      Pairwise (fun j₁ j₂ ↦
        _root_.Disjoint (Set.range (tupFin n hn j₁)) (Set.range (tupFin n hn j₂))) := by
    filter_upwards [hev_M] with n hnM hn j₁ j₂ hne
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    have hb₁ : tup j₁ a₁ ≤ n := (hle_M j₁ a₁).trans hnM
    have hb₂ : tup j₂ a₂ ≤ n := (hle_M j₂ a₂).trans hnM
    dsimp only [tupFin] at ha₂
    rw [dite_eq_left hb₂, dite_eq_left hb₁] at ha₂
    have hv : tup j₂ a₂ - 1 = tup j₁ a₁ - 1 := congrArg Fin.val ha₂
    have h1 := hpos j₁ a₁; have h2 := hpos j₂ a₂
    exact Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩ ⟨a₂, by omega⟩
  refine (tendsto_mul_cycleWeightedMeasure_real_contains_cycles hθ hk tupFin hinj' hdisj').congr' ?_
  filter_upwards [eventually_ge_atTop (max M 1)] with n hn
  have hnM : M ≤ n := (le_max_left M 1).trans hn
  have hn0 : 0 < n := (le_max_right M 1).trans hn
  have hbound : ∀ j a, tup j a ≤ n := fun j a ↦ (hle_M j a).trans hnM
  rw [dite_eq_left hn0, dite_eq_left hbound]
  congr 3; ext σ; refine forall_congr' fun j ↦ ?_
  have hfun : tupFin n hn0 j = fun a ↦
      ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) (hbound j a)⟩ :=
    funext fun a ↦ dite_eq_left (hbound j a)
  rw [hfun]

/-- Fixed 1-based positive integer tuple specialization of
`isEquivalent_cycleWeightedMeasure_real_contains_cycles` (asymptotic equivalence for fixed disjoint
cycles in $\mathfrak{S}_n$). -/
theorem isEquivalent_cycleWeightedMeasure_real_contains_fixed_cycles {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {r : ℕ} {k : Fin r → ℕ} (hk : ∀ j, 0 < k j)
    (tup : ∀ j : Fin r, Fin (k j) → ℕ) (hpos : ∀ j a, 1 ≤ tup j a)
    (hinj : ∀ j, Function.Injective (tup j))
    (hdisj : Pairwise (fun j₁ j₂ ↦ _root_.Disjoint (Set.range (tup j₁)) (Set.range (tup j₂)))) :
    (fun n : ℕ ↦
      if hbound : ∀ j a, tup j a ≤ n then
        (cycleWeightedMeasure θ n).real
          {σ : Perm (Fin n) | ∀ j : Fin r, IsCycleTuple σ (hk j)
            (fun a ↦ ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) (hbound j a)⟩)}
      else 0) ~[Filter.atTop]
      (fun n : ℕ ↦ (∏ j : Fin r, (θ (k j) : ℝ)) / (n : ℝ) ^ (∑ j : Fin r, k j)) := by
  classical
  let M : ℕ := Finset.univ.sup fun j : Fin r ↦ Finset.univ.sup fun a : Fin (k j) ↦ tup j a
  have hle_M (j : Fin r) (a : Fin (k j)) : tup j a ≤ M :=
    (Finset.le_sup (f := fun a ↦ tup j a) (Finset.mem_univ a)).trans
      (Finset.le_sup (f := fun j : Fin r ↦ Finset.univ.sup fun a ↦ tup j a) (Finset.mem_univ j))
  let tupFin (n : ℕ) (hn : 0 < n) (j : Fin r) (a : Fin (k j)) : Fin n :=
    if hb : tup j a ≤ n then ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) hb⟩ else ⟨0, hn⟩
  have hinj' : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n) (j : Fin r),
      Function.Injective (tupFin n hn j) := by
    filter_upwards [eventually_ge_atTop M] with n hnM hn j a₁ a₂ heq
    have hb₁ : tup j a₁ ≤ n := (hle_M j a₁).trans hnM
    have hb₂ : tup j a₂ ≤ n := (hle_M j a₂).trans hnM
    dsimp only [tupFin] at heq
    rw [dite_eq_left hb₁, dite_eq_left hb₂] at heq
    have hv : tup j a₁ - 1 = tup j a₂ - 1 := congrArg Fin.val heq
    have h1 := hpos j a₁; have h2 := hpos j a₂
    exact hinj j (by omega)
  have hdisj' : ∀ᶠ n in Filter.atTop, ∀ (hn : 0 < n),
      Pairwise (fun j₁ j₂ ↦
        _root_.Disjoint (Set.range (tupFin n hn j₁)) (Set.range (tupFin n hn j₂))) := by
    filter_upwards [eventually_ge_atTop M] with n hnM hn j₁ j₂ hne
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    have hb₁ : tup j₁ a₁ ≤ n := (hle_M j₁ a₁).trans hnM
    have hb₂ : tup j₂ a₂ ≤ n := (hle_M j₂ a₂).trans hnM
    dsimp only [tupFin] at ha₂
    rw [dite_eq_left hb₂, dite_eq_left hb₁] at ha₂
    have hv : tup j₂ a₂ - 1 = tup j₁ a₁ - 1 := congrArg Fin.val ha₂
    have h1 := hpos j₁ a₁; have h2 := hpos j₂ a₂
    exact Set.disjoint_left.mp (hdisj hne) ⟨a₁, rfl⟩ ⟨a₂, by omega⟩
  refine (isEquivalent_cycleWeightedMeasure_real_contains_cycles hθ hk tupFin hinj'
    hdisj').congr_left ?_
  filter_upwards [eventually_ge_atTop (max M 1)] with n hn
  have hnM : M ≤ n := (le_max_left M 1).trans hn
  have hn0 : 0 < n := (le_max_right M 1).trans hn
  have hbound : ∀ j a, tup j a ≤ n := fun j a ↦ (hle_M j a).trans hnM
  rw [dite_eq_left hn0, dite_eq_left hbound]
  congr 2; ext σ; refine forall_congr' fun j ↦ ?_
  have hfun : tupFin n hn0 j = fun a ↦
      ⟨tup j a - 1, Nat.sub_one_lt_of_le (hpos j a) (hbound j a)⟩ :=
    funext fun a ↦ dite_eq_left (hbound j a)
  rw [hfun]

end CycleContainmentAsymptotics

end StabilityAndLemmaPcycles

end Papers.arxiv_2309_10721
