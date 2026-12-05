module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.LeftRight
public import Papers.arxiv_2311_00446.BilliardTrajectories

/-!
# Weyl-Group Trajectory Construction (`arXiv:2311.00446v1`)

Defines the collision-time discontinuity set $\mathcal{D}(Z_0)$, the unextended Weyl sum
$\widetilde{X}(t)$, the canonical $\mathcal{Q}$-representative `sortConfig`, and the continuous
extension $X(t)$ across $\mathcal{D}(Z_0)$ (Section 3, Eqs. (37)--(45)) for Mark
Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `discontinuitySet`, `finite_discontinuitySet`, `ncard_discontinuitySet_le`: the collision
  time set $\mathcal{D}(Z_0) = \{s \in \mathbb{R} : X_0 + s V_0 \in \Pi\}$, its finiteness for
  non-persistent-contact data, and the upper bound $\#\mathcal{D}(Z_0) \le N(N-1)/2$.
* `weylRawTrajectory`, `weylTrajectory`: the raw Weyl sum $\widetilde{X}(t)$ and its continuous
  extension $X(t)$.
* `sortConfig`, `eq_sortConfig_of_mem_fundamentalTable`, `weylTrajectory_eq_sortConfig`:
  uniqueness of $\mathcal{Q}$-representatives in Weyl orbits and identification of $X(t)$ with
  the nondecreasing sorting of $X_0 + t V_0$.
* `weylTrajectory_local_affine`, `continuous_weylTrajectory`: local Weyl-chamber affine forms,
  left/right velocities, and global continuity of $X$.

## Source correspondence

* Section 3, Eqs. (37)--(45) and continuity argument: `discontinuitySet`,
  `weylRawTrajectory`, `weylTrajectory`, `tendsto_weylRawTrajectory`, `continuous_weylTrajectory`.

## Implementation notes

* The cardinality bound `ncard_discontinuitySet_le` proves $\#\mathcal{D}(Z_0) \le N(N-1)/2$
  (equality can fail when particles share velocities or collide in the past/future only for some
  pairs), and `tendsto_weylRawTrajectory` proves existence of the punctured limit without
  assuming $X_0 + \tau V_0 \neq 0$ (which can fail for $N = 2$ at an origin collision).
-/

namespace Papers.arxiv_2311_00446

open scoped Topology

public section

/-- The discontinuity / collision-time set $\mathcal{D}(Z_0) :=
\{s \in \mathbb{R} : X_0 + s V_0 \in \Pi\}$. -/
def discontinuitySet (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) : Set ℝ :=
  {s : ℝ | Z₀.1 + s • Z₀.2 ∈ hyperplanePencil N}

theorem discontinuitySet_def (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) :
    discontinuitySet N Z₀ = {s : ℝ | Z₀.1 + s • Z₀.2 ∈ hyperplanePencil N} := by
  rfl

@[simp]
theorem mem_discontinuitySet_iff {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N} {s : ℝ} :
    s ∈ discontinuitySet N Z₀ ↔
      ∃ i j : Fin N, i < j ∧ (Z₀.1 + s • Z₀.2) i = (Z₀.1 + s • Z₀.2) j := by
  simp [discontinuitySet, mem_hyperplanePencil_iff]

theorem isClosed_discontinuitySet (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) :
    IsClosed (discontinuitySet N Z₀) := by
  have hpre : discontinuitySet N Z₀ =
      (fun s : ℝ => Z₀.1 + s • Z₀.2) ⁻¹' hyperplanePencil N := by
    rfl
  rw [hpre]
  refine IsClosed.preimage ?_ ?_
  · exact continuous_const.add (continuous_id.smul continuous_const)
  · have hEq : hyperplanePencil N =
        ⋃ (p : {p : Fin N × Fin N // p.1 < p.2}), wallHyperplane N p.1.1 p.1.2 := by
      ext Y
      simp [mem_hyperplanePencil_iff, mem_wallHyperplane_iff]
    rw [hEq]
    exact isClosed_iUnion_of_finite fun p => isClosed_wallHyperplane N p.1.1 p.1.2

private theorem pair_collision_subset_singleton {N : ℕ} (Z₀ : ConfigSpace N × ConfigSpace N)
    {i j : Fin N} (hnp : Z₀.1 i ≠ Z₀.1 j ∨ Z₀.2 i ≠ Z₀.2 j) :
    ∃ t₀ : ℝ, {s : ℝ | (Z₀.1 + s • Z₀.2) i = (Z₀.1 + s • Z₀.2) j} ⊆ {t₀} := by
  by_cases hv : Z₀.2 i = Z₀.2 j
  · have hx : Z₀.1 i ≠ Z₀.1 j := hnp.resolve_right (not_not.mpr hv)
    refine ⟨0, fun s hs => ?_⟩
    exfalso
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv] at hs
    exact hx (by linarith)
  · refine ⟨(Z₀.1 j - Z₀.1 i) / (Z₀.2 i - Z₀.2 j), fun s hs => ?_⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hs
    have hdiff : Z₀.2 i - Z₀.2 j ≠ 0 := sub_ne_zero.mpr hv
    rw [Set.mem_singleton_iff, eq_div_iff hdiff]
    linarith

/-- $\mathcal{D}(Z_0)$ is finite whenever no pair has persistent contact $(X_0)_i = (X_0)_j$
and $(V_0)_i = (V_0)_j$. -/
theorem finite_discontinuitySet {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hnp : ∀ i j : Fin N, i < j → Z₀.1 i ≠ Z₀.1 j ∨ Z₀.2 i ≠ Z₀.2 j) :
    (discontinuitySet N Z₀).Finite := by
  have hsub : discontinuitySet N Z₀ ⊆
      ⋃ (p : {p : Fin N × Fin N // p.1 < p.2}),
        {s : ℝ | (Z₀.1 + s • Z₀.2) p.1.1 = (Z₀.1 + s • Z₀.2) p.1.2} := by
    intro s hs
    obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hs
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, heq⟩
  refine Set.Finite.subset (Set.finite_iUnion fun p => ?_) hsub
  obtain ⟨t₀, ht₀⟩ := pair_collision_subset_singleton Z₀ (hnp p.1.1 p.1.2 p.2)
  exact (Set.finite_singleton t₀).subset ht₀

/-- For $Z_0 \in \mathcal{G}$, the collision-time set $\mathcal{D}(Z_0)$ is finite. -/
theorem finite_discontinuitySet_of_mem_goodInitialData {N : ℕ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ goodInitialData N) :
    (discontinuitySet N Z₀).Finite :=
  finite_discontinuitySet (mem_goodInitialData_iff.mp hZ₀).2.1

/-- The cardinality of $\mathcal{D}(Z_0)$ is bounded above by $N(N - 1)/2$. -/
theorem ncard_discontinuitySet_le {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hnp : ∀ i j : Fin N, i < j → Z₀.1 i ≠ Z₀.1 j ∨ Z₀.2 i ≠ Z₀.2 j) :
    (discontinuitySet N Z₀).ncard ≤ N * (N - 1) / 2 := by
  classical
  let f : {p : Fin N × Fin N // p.1 < p.2} → ℝ := fun p =>
    (pair_collision_subset_singleton Z₀ (hnp p.1.1 p.1.2 p.2)).choose
  have hsub : discontinuitySet N Z₀ ⊆ Set.range f := by
    intro s hs
    obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hs
    let p : {p : Fin N × Fin N // p.1 < p.2} := ⟨(i, j), hij⟩
    have hsp := (pair_collision_subset_singleton Z₀ (hnp i j hij)).choose_spec heq
    exact ⟨p, (Set.mem_singleton_iff.mp hsp).symm⟩
  have hcard_pairs : Fintype.card {p : Fin N × Fin N // p.1 < p.2} ≤ N * (N - 1) / 2 := by
    let g : {p : Fin N × Fin N // p.1 < p.2} → Finset (Fin N) := fun p => {p.1.1, p.1.2}
    have hginj : Function.Injective g := by
      intro p q hpq
      have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
      have h1 : p.1.1 = q.1.1 := by
        have hp_in : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := by
          have := Finset.mem_insert_self p.1.1 ({p.1.2} : Finset (Fin N))
          change p.1.1 ∈ g p at this
          rw [hpq] at this
          exact this
        have hq_in : q.1.1 ∈ ({p.1.1, p.1.2} : Finset (Fin N)) := by
          have := Finset.mem_insert_self q.1.1 ({q.1.2} : Finset (Fin N))
          change q.1.1 ∈ g q at this
          rw [← hpq] at this
          exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
        rcases hp_in with h11 | h12 <;> rcases hq_in with h21 | h22
        · exact h11
        · exact h11
        · exact h21.symm
        · have hlt1 : p.1.1 < q.1.1 := lt_of_lt_of_eq p.2 h22.symm
          have hlt2 : q.1.1 < p.1.1 := lt_of_lt_of_eq q.2 h12.symm
          exact absurd hlt2 (not_lt_of_gt hlt1)
      have hp2_mem : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := by
        have hmem2 : p.1.2 ∈ g p := by simp [g]
        rwa [hpq] at hmem2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_mem
      have h2 : p.1.2 = q.1.2 := by
        rcases hp2_mem with h21 | h22
        · exact absurd (h1.trans h21.symm) hpne
        · exact h22
      exact Subtype.ext (Prod.ext h1 h2)
    have hmem : ∀ p, g p ∈ (Finset.univ : Finset (Fin N)).powersetCard 2 := fun p =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩
    have hle : Fintype.card {p : Fin N × Fin N // p.1 < p.2} ≤
        ((Finset.univ : Finset (Fin N)).powersetCard 2).card := by
      simpa using Fintype.card_le_of_injective (fun p => (⟨g p, hmem p⟩ :
        {s : Finset (Fin N) // s ∈ (Finset.univ : Finset (Fin N)).powersetCard 2}))
        (fun p q h => hginj (congrArg Subtype.val h))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] at hle
    exact hle
  have hrange : (Set.range f).ncard ≤ Fintype.card {p : Fin N × Fin N // p.1 < p.2} := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  calc
    (discontinuitySet N Z₀).ncard ≤ (Set.range f).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range f)
    _ ≤ Fintype.card {p : Fin N × Fin N // p.1 < p.2} := hrange
    _ ≤ N * (N - 1) / 2 := hcard_pairs

/-- The unextended Weyl sum $\widetilde{X}(t) := \sum_{g \in W} \mathds{1}_{g^{-1}c}(X_0 + t V_0)
g(X_0 + t V_0)$. -/
noncomputable def weylRawTrajectory (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) :
    ConfigSpace N :=
  ∑ g : weylGroupA N,
    Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
      (fun Y => weylAction N g Y) (Z₀.1 + t • Z₀.2)

theorem weylRawTrajectory_def (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) :
    weylRawTrajectory N Z₀ t =
      ∑ g : weylGroupA N,
        Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
          (fun Y => weylAction N g Y) (Z₀.1 + t • Z₀.2) := by
  rfl

theorem weylRawTrajectory_eq_of_mem_chamber {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    {t : ℝ} {g : weylGroupA N}
    (hg : Z₀.1 + t • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N) :
    weylRawTrajectory N Z₀ t = weylAction N g (Z₀.1 + t • Z₀.2) := by
  unfold weylRawTrajectory
  rw [Finset.sum_eq_single g]
  · simp [hg]
  · intro h _ hne
    have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
      Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
    simp [hnot]
  · intro hmem
    exact absurd (Finset.mem_univ g) hmem

theorem weylRawTrajectory_eq_zero_of_mem_discontinuitySet {N : ℕ}
    {Z₀ : ConfigSpace N × ConfigSpace N} {t : ℝ} (ht : t ∈ discontinuitySet N Z₀) :
    weylRawTrajectory N Z₀ t = 0 := by
  unfold weylRawTrajectory
  refine Finset.sum_eq_zero fun g _ => ?_
  have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N g).symm '' fundamentalChamber N := by
    intro hg
    obtain ⟨Y, hY, hEq⟩ := hg
    have hinj : Function.Injective (Z₀.1 + t • Z₀.2) := by
      rw [← hEq]
      intro a b hab
      obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
      have hst : StrictMono Y := mem_fundamentalChamber_iff.mp hY
      have hsym : (weylAction N (permMulEquivWeylGroupA N σ)).symm Y = permAction σ.symm Y := by
        rw [← weylAction_inv_eq_symm, ← map_inv, weylAction_perm]
        rfl
      rw [hsym] at hab
      simp only [permAction_apply, Equiv.symm_symm] at hab
      exact σ.injective (hst.injective hab)
    exact (mem_hyperplanePencil_iff_not_injective _).mp ht hinj
  simp [hnot]

/-- Nondecreasing sort of $Y \in \mathbb{R}^N$, giving the unique element of $\mathcal{Q}$ in the
Weyl orbit $W \cdot Y$. -/
noncomputable def sortConfig {N : ℕ} (Y : ConfigSpace N) : ConfigSpace N :=
  WithLp.toLp 2 (fun i : Fin N => Y (Tuple.sort (fun k => Y k) i))

@[simp]
theorem sortConfig_apply {N : ℕ} (Y : ConfigSpace N) (i : Fin N) :
    sortConfig Y i = Y (Tuple.sort (fun k => Y k) i) := by
  rfl

theorem sortConfig_mem_fundamentalTable {N : ℕ} (Y : ConfigSpace N) :
    sortConfig Y ∈ fundamentalTable N := by
  rw [mem_fundamentalTable_iff]
  intro i j hij
  exact Tuple.monotone_sort (fun k => Y k) hij

/-- Any element of $\mathcal{Q}$ in the $W$-orbit of $Y$ equals `sortConfig Y`. -/
theorem eq_sortConfig_of_mem_fundamentalTable {N : ℕ} {Y : ConfigSpace N} {g : weylGroupA N}
    (hmem : weylAction N g Y ∈ fundamentalTable N) :
    weylAction N g Y = sortConfig Y := by
  obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
  let τ : Equiv.Perm (Fin N) := Tuple.sort (fun k => Y k)
  let A : ConfigSpace N := weylAction N (permMulEquivWeylGroupA N σ) Y
  let B : ConfigSpace N := sortConfig Y
  have hA_mon : Monotone A := mem_fundamentalTable_iff.mp hmem
  have hB_mon : Monotone B := mem_fundamentalTable_iff.mp (sortConfig_mem_fundamentalTable Y)
  let ρ : Equiv.Perm (Fin N) := σ.symm.trans τ.symm
  have hAB : ∀ i : Fin N, A i = B (ρ i) := fun i => by
    simp [A, B, ρ, τ, weylAction_perm, permAction_apply, sortConfig, Equiv.trans_apply]
  have hle_count : ∀ {f₁ f₂ : Fin N → ℝ} (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
      (ψ : Equiv.Perm (Fin N)) (hfun : ∀ k, f₁ k = f₂ (ψ k)) (i : Fin N), f₂ i ≤ f₁ i := by
    intro f₁ f₂ hf₁ hf₂ ψ hfun i
    by_contra hlt
    push Not at hlt
    let S₁ : Finset (Fin N) := Finset.univ.filter fun k => f₁ k ≤ f₁ i
    let S₂ : Finset (Fin N) := Finset.univ.filter fun k => f₂ k ≤ f₁ i
    have hcard_eq : S₁.card = S₂.card := by
      refine Finset.card_bij (fun k _ => ψ k) ?_ ?_ ?_
      · intro k hk
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [← hfun k]
        exact hk
      · intro k₁ _ k₂ _ hk
        exact ψ.injective hk
      · intro k hk
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨ψ.symm k, ?_, by simp⟩
        rw [hfun, Equiv.apply_symm_apply]
        exact hk
    have hsub1 : (Finset.univ.filter fun k : Fin N => k ≤ i) ⊆ S₁ := fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hf₁ hk
    have hsub2 : S₂ ⊆ Finset.univ.filter fun k : Fin N => k < i := fun k hk => by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      push Not at hge
      exact absurd ((hf₂ hge).trans hk) (not_le_of_gt hlt)
    have hc1 : i.1 + 1 ≤ S₁.card := by
      have hcard_le : (Finset.univ.filter fun k : Fin N => k ≤ i).card = i.1 + 1 := by
        have : (Finset.univ.filter fun k : Fin N => k ≤ i) = Finset.Iic i := by
          ext k; simp
        rw [this, Fin.card_Iic]
      exact hcard_le ▸ Finset.card_le_card hsub1
    have hc2 : S₂.card ≤ i.1 := by
      have hcard_lt : (Finset.univ.filter fun k : Fin N => k < i).card = i.1 := by
        have : (Finset.univ.filter fun k : Fin N => k < i) = Finset.Iio i := by
          ext k; simp
        rw [this, Fin.card_Iio]
      exact (Finset.card_le_card hsub2).trans_eq hcard_lt
    omega
  ext i
  exact le_antisymm
    (hle_count hB_mon hA_mon ρ.symm (fun k => by rw [hAB, Equiv.apply_symm_apply]) i)
    (hle_count hA_mon hB_mon ρ hAB i)

theorem mem_fundamentalTable_of_mem_chamber {N : ℕ} {Y : ConfigSpace N} {g : weylGroupA N}
    (hg : Y ∈ (weylAction N g).symm '' fundamentalChamber N) :
    weylAction N g Y ∈ fundamentalTable N := by
  obtain ⟨W, hW, hEq⟩ := hg
  have h1 : weylAction N g Y = W := by
    rw [← hEq, LinearIsometryEquiv.apply_symm_apply]
  rw [h1]
  exact interior_subset (fundamentalChamber_eq_interior N ▸ hW)

theorem notMem_hyperplanePencil_of_mem_chamber {N : ℕ} {Y : ConfigSpace N}
    {g : weylGroupA N} (hg : Y ∈ (weylAction N g).symm '' fundamentalChamber N) :
    Y ∉ hyperplanePencil N := by
  obtain ⟨W, hW, hEq⟩ := hg
  obtain ⟨σ, rfl⟩ := (permMulEquivWeylGroupA N).surjective g
  have hsym : (weylAction N (permMulEquivWeylGroupA N σ)).symm W = permAction σ.symm W := by
    rw [← weylAction_inv_eq_symm, ← map_inv, weylAction_perm]
    rfl
  rw [← hEq, hsym, mem_hyperplanePencil_iff_not_injective]
  intro hinj
  exact hinj fun a b hab => by
    simp only [permAction_apply, Equiv.symm_symm] at hab
    exact σ.injective ((mem_fundamentalChamber_iff.mp hW).injective hab)

theorem weylRawTrajectory_eq_sortConfig {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N} {t : ℝ}
    (ht : t ∉ discontinuitySet N Z₀) :
    weylRawTrajectory N Z₀ t = sortConfig (Z₀.1 + t • Z₀.2) := by
  obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht
  rw [weylRawTrajectory_eq_of_mem_chamber hg]
  exact eq_sortConfig_of_mem_fundamentalTable (mem_fundamentalTable_of_mem_chamber hg)

private theorem chamber_constant_on_Ioo {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    {a b : ℝ} (hab : a < b) (hdisj : ∀ s ∈ Set.Ioo a b, s ∉ discontinuitySet N Z₀) :
    ∃ g : weylGroupA N, ∀ s ∈ Set.Ioo a b,
      Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N := by
  let t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber (hdisj t₀ ht₀)
  have hopen : ∀ h : weylGroupA N,
      IsOpen {s : ℝ | Z₀.1 + s • Z₀.2 ∈ (weylAction N h).symm '' fundamentalChamber N} := by
    intro h
    have heq : (weylAction N h).symm '' fundamentalChamber N =
        (weylAction N h) ⁻¹' fundamentalChamber N :=
      (weylAction N h).toEquiv.image_symm_eq_preimage (fundamentalChamber N)
    have hch : IsOpen ((weylAction N h).symm '' fundamentalChamber N) := by
      rw [heq, fundamentalChamber_eq_interior]
      exact isOpen_interior.preimage (weylAction N h).continuous
    exact hch.preimage (continuous_const.add (continuous_id.smul continuous_const))
  let A : Set ℝ := {s : ℝ | Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N}
  let B : Set ℝ := ⋃ (h : weylGroupA N) (_ : h ≠ g),
    {s : ℝ | Z₀.1 + s • Z₀.2 ∈ (weylAction N h).symm '' fundamentalChamber N}
  have hB_open : IsOpen B := isOpen_iUnion fun h => isOpen_iUnion fun _ => hopen h
  have hsub : Set.Ioo a b ⊆ A ∪ B := by
    intro s hs
    obtain ⟨h, hh, _⟩ := existsUnique_weyl_chamber (hdisj s hs)
    by_cases heq : h = g
    · subst heq
      exact Or.inl hh
    · exact Or.inr (Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨heq, hh⟩⟩)
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro s hsA hsB
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hsB
    rcases hsB with ⟨h, hne, hsB⟩
    exact Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hsA hsB
  rcases isPreconnected_Ioo.subset_or_subset (hopen g) hB_open hdisjAB hsub with hIA | hIB
  · exact ⟨g, hIA⟩
  · exfalso
    exact Set.disjoint_left.mp hdisjAB hg (hIB ht₀)

private theorem exists_gap_intervals {S : Set ℝ} (hS : S.Finite) (τ : ℝ) :
    ∃ η > 0, (∀ s ∈ Set.Ioo (τ - η) τ, s ∉ S) ∧ (∀ s ∈ Set.Ioo τ (τ + η), s ∉ S) := by
  let F := hS.toFinset.erase τ
  by_cases hF : F.Nonempty
  · have hpos : ∀ x ∈ F, 0 < |x - τ| := fun x hx =>
      abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hx))
    let η := F.inf' hF fun x => |x - τ|
    have hη : 0 < η := (Finset.lt_inf'_iff hF).2 hpos
    refine ⟨η, hη, ?_, ?_⟩
    · intro s hs hsS
      have hmem : s ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hS.mem_toFinset.mpr hsS⟩
      have hle : η ≤ |s - τ| := Finset.inf'_le _ hmem
      have hlt : |s - τ| < η := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2, hη]⟩
      linarith
    · intro s hs hsS
      have hmem : s ∈ F := Finset.mem_erase.mpr ⟨ne_of_gt hs.1, hS.mem_toFinset.mpr hsS⟩
      have hle : η ≤ |s - τ| := Finset.inf'_le _ hmem
      have hlt : |s - τ| < η := abs_lt.mpr ⟨by linarith [hs.1, hη], by linarith [hs.2]⟩
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨1, one_pos, ?_, ?_⟩
    · intro s hs hsS
      have hmem : s ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hS.mem_toFinset.mpr hsS⟩
      rw [hF] at hmem
      exact Finset.notMem_empty _ hmem
    · intro s hs hsS
      have hmem : s ∈ F := Finset.mem_erase.mpr ⟨ne_of_gt hs.1, hS.mem_toFinset.mpr hsS⟩
      rw [hF] at hmem
      exact Finset.notMem_empty _ hmem

/-- Continuous extension $X : \mathbb{R} \to \mathcal{Q}$ of $\widetilde{X}$ across
$\mathcal{D}(Z_0)$. -/
noncomputable def weylTrajectory (N : ℕ) (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) :
    ConfigSpace N := by
  classical
  exact if t ∈ discontinuitySet N Z₀ then
    Filter.limUnder (𝓝[≠] t) (weylRawTrajectory N Z₀)
  else
    weylRawTrajectory N Z₀ t

private theorem exists_local_chambers {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) (τ : ℝ) :
    ∃ η > 0, ∃ gL gR : weylGroupA N,
      (∀ s ∈ Set.Ioo (τ - η) τ,
        Z₀.1 + s • Z₀.2 ∈ (weylAction N gL).symm '' fundamentalChamber N ∧
          weylRawTrajectory N Z₀ s = weylAction N gL (Z₀.1 + s • Z₀.2)) ∧
      (∀ s ∈ Set.Ioo τ (τ + η),
        Z₀.1 + s • Z₀.2 ∈ (weylAction N gR).symm '' fundamentalChamber N ∧
          weylRawTrajectory N Z₀ s = weylAction N gR (Z₀.1 + s • Z₀.2)) ∧
      weylAction N gL (Z₀.1 + τ • Z₀.2) = sortConfig (Z₀.1 + τ • Z₀.2) ∧
      weylAction N gR (Z₀.1 + τ • Z₀.2) = sortConfig (Z₀.1 + τ • Z₀.2) := by
  obtain ⟨η, hη, hL, hR⟩ := exists_gap_intervals hfin τ
  obtain ⟨gL, hgL⟩ := chamber_constant_on_Ioo (by linarith : τ - η < τ) hL
  obtain ⟨gR, hgR⟩ := chamber_constant_on_Ioo (by linarith : τ < τ + η) hR
  have hclose_mem : ∀ g : weylGroupA N, ∀ {a b : ℝ}, a < b →
      (∀ s ∈ Set.Ioo a b, Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N) →
      τ ∈ Set.Icc a b → weylAction N g (Z₀.1 + τ • Z₀.2) ∈ fundamentalTable N := by
    intro g a b hab hs hτ
    have hcont : Continuous (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) :=
      (weylAction N g).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hsub : Set.Ioo a b ⊆
        {s : ℝ | weylAction N g (Z₀.1 + s • Z₀.2) ∈ fundamentalTable N} :=
      fun s hs' => mem_fundamentalTable_of_mem_chamber (hs s hs')
    have hclosed := (isClosed_fundamentalTable N).preimage hcont
    have hIcc : Set.Icc a b ⊆
        {s : ℝ | weylAction N g (Z₀.1 + s • Z₀.2) ∈ fundamentalTable N} := by
      rw [← closure_Ioo (ne_of_lt hab)]
      exact hclosed.closure_subset_iff.mpr hsub
    exact hIcc hτ
  refine ⟨η, hη, gL, gR,
    fun s hs => ⟨hgL s hs, weylRawTrajectory_eq_of_mem_chamber (hgL s hs)⟩,
    fun s hs => ⟨hgR s hs, weylRawTrajectory_eq_of_mem_chamber (hgR s hs)⟩,
    eq_sortConfig_of_mem_fundamentalTable
      (hclose_mem gL (by linarith) hgL ⟨by linarith, le_rfl⟩),
    eq_sortConfig_of_mem_fundamentalTable
      (hclose_mem gR (by linarith) hgR ⟨le_rfl, by linarith⟩)⟩

/-- For any initial datum with finite discontinuity set, the raw Weyl trajectory tends to
`sortConfig (X₀ + τ V₀)` at every time $\tau \in \mathbb{R}$. -/
theorem tendsto_weylRawTrajectory {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) (τ : ℝ) :
    Filter.Tendsto (weylRawTrajectory N Z₀) (𝓝[≠] τ)
      (𝓝 (sortConfig (Z₀.1 + τ • Z₀.2))) := by
  obtain ⟨η, hη, gL, gR, hsL, hsR, hvalL, hvalR⟩ := exists_local_chambers hfin τ
  have hcontL : Continuous fun s : ℝ => weylAction N gL (Z₀.1 + s • Z₀.2) :=
    (weylAction N gL).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hcontR : Continuous fun s : ℝ => weylAction N gR (Z₀.1 + s • Z₀.2) :=
    (weylAction N gR).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have htL : Filter.Tendsto (weylRawTrajectory N Z₀) (𝓝[<] τ)
      (𝓝 (sortConfig (Z₀.1 + τ • Z₀.2))) := by
    have h1 := (hcontL.continuousAt (x := τ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio τ))
    rw [hvalL] at h1
    refine h1.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Iio τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
      with s hs
    exact (hsL s ⟨hs.2, hs.1⟩).2.symm
  have htR : Filter.Tendsto (weylRawTrajectory N Z₀) (𝓝[>] τ)
      (𝓝 (sortConfig (Z₀.1 + τ • Z₀.2))) := by
    have h1 := (hcontR.continuousAt (x := τ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi τ))
    rw [hvalR] at h1
    refine h1.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi τ) (Iio_mem_nhds (by linarith : τ < τ + η))]
      with s hs
    exact (hsR s ⟨hs.1, hs.2⟩).2.symm
  rw [← nhdsLT_sup_nhdsGT τ, Filter.tendsto_sup]
  exact ⟨htL, htR⟩

/-- Whenever $\mathcal{D}(Z_0)$ is finite, `weylTrajectory N Z₀ t` agrees identically with the
nondecreasing sorting `sortConfig (Z₀.1 + t • Z₀.2)`. -/
theorem weylTrajectory_eq_sortConfig {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) (t : ℝ) :
    weylTrajectory N Z₀ t = sortConfig (Z₀.1 + t • Z₀.2) := by
  by_cases ht : t ∈ discontinuitySet N Z₀
  · simp only [weylTrajectory, ht, ↓reduceIte]
    exact (tendsto_weylRawTrajectory hfin t).limUnder_eq
  · simp only [weylTrajectory, ht, ↓reduceIte]
    exact weylRawTrajectory_eq_sortConfig ht

theorem weylTrajectory_eq_raw_of_notMem {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N} {t : ℝ}
    (ht : t ∉ discontinuitySet N Z₀) :
    weylTrajectory N Z₀ t = weylRawTrajectory N Z₀ t := by
  simp [weylTrajectory, ht]

private theorem eq_weylAction_on_Icc_of_chamber {N : ℕ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hfin : (discontinuitySet N Z₀).Finite)
    {a b : ℝ} (hab : a < b) {g : weylGroupA N}
    (hch : ∀ s ∈ Set.Ioo a b, Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N) :
    ∀ s ∈ Set.Icc a b, weylTrajectory N Z₀ s = weylAction N g (Z₀.1 + s • Z₀.2) := by
  have hcont : Continuous fun u : ℝ => weylAction N g (Z₀.1 + u • Z₀.2) :=
    (weylAction N g).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hsub : Set.Ioo a b ⊆
      {u : ℝ | weylAction N g (Z₀.1 + u • Z₀.2) ∈ fundamentalTable N} :=
    fun u hu => mem_fundamentalTable_of_mem_chamber (hch u hu)
  have hcl := ((isClosed_fundamentalTable N).preimage hcont).closure_subset_iff.mpr hsub
  rw [closure_Ioo (ne_of_lt hab)] at hcl
  intro s hs
  rw [weylTrajectory_eq_sortConfig hfin s]
  exact (eq_sortConfig_of_mem_fundamentalTable (hcl hs)).symm

/-- Local affine form and exact left/right velocities of `weylTrajectory N Z₀` at every time. -/
theorem weylTrajectory_local_affine {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) (τ : ℝ) :
    ∃ η > 0, ∃ gL gR : weylGroupA N,
      (∀ s ∈ Set.Icc (τ - η) τ,
        weylTrajectory N Z₀ s = weylAction N gL (Z₀.1 + s • Z₀.2)) ∧
      (∀ s ∈ Set.Icc τ (τ + η),
        weylTrajectory N Z₀ s = weylAction N gR (Z₀.1 + s • Z₀.2)) ∧
      velocityMap (weylTrajectory N Z₀) τ = weylAction N gL Z₀.2 ∧
      rightVelocityMap (weylTrajectory N Z₀) τ = weylAction N gR Z₀.2 := by
  obtain ⟨η, hη, gL, gR, hsL, hsR, _, _⟩ := exists_local_chambers hfin τ
  have hIccL := eq_weylAction_on_Icc_of_chamber hfin (by linarith : τ - η < τ)
    (fun s hs => (hsL s hs).1)
  have hIccR := eq_weylAction_on_Icc_of_chamber hfin (by linarith : τ < τ + η)
    (fun s hs => (hsR s hs).1)
  have hd_aff : ∀ g : weylGroupA N,
      HasDerivAt (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) (weylAction N g Z₀.2) τ := by
    intro g
    have heq : (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) =
        fun s : ℝ => weylAction N g Z₀.1 + s • weylAction N g Z₀.2 := by
      funext s
      simp [map_add, map_smul]
    rw [heq]
    let c := weylAction N g Z₀.1
    simpa [c] using
      (hasDerivAt_const τ c).fun_add ((hasDerivAt_id τ).smul_const (weylAction N g Z₀.2))
  have hdL : HasDerivWithinAt (weylTrajectory N Z₀) (weylAction N gL Z₀.2) (Set.Iic τ) τ := by
    refine (hd_aff gL).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
      (Set.mem_Iic.mpr le_rfl)
    filter_upwards [inter_mem_nhdsWithin (Set.Iic τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
      with s hs
    exact hIccL s ⟨le_of_lt hs.2, hs.1⟩
  have hdR : HasDerivWithinAt (weylTrajectory N Z₀) (weylAction N gR Z₀.2) (Set.Ici τ) τ := by
    refine (hd_aff gR).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
      (Set.mem_Ici.mpr le_rfl)
    filter_upwards [inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds (by linarith : τ < τ + η))]
      with s hs
    exact hIccR s ⟨hs.1, le_of_lt hs.2⟩
  exact ⟨η, hη, gL, gR, hIccL, hIccR,
    velocityMap_eq_of_hasDerivWithinAt hdL, rightVelocityMap_eq_of_hasDerivWithinAt hdR⟩

/-- Continuity of the extended Weyl trajectory $X$ everywhere on $\mathbb{R}$. -/
theorem continuous_weylTrajectory {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) :
    Continuous (weylTrajectory N Z₀) := by
  rw [continuous_iff_continuousAt]
  intro τ
  obtain ⟨η, hη, gL, gR, hIccL, hIccR, _, _⟩ := weylTrajectory_local_affine hfin τ
  have hL : Continuous fun s : ℝ => weylAction N gL (Z₀.1 + s • Z₀.2) :=
    (weylAction N gL).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hR : Continuous fun s : ℝ => weylAction N gR (Z₀.1 + s • Z₀.2) :=
    (weylAction N gR).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hclL : ContinuousWithinAt (weylTrajectory N Z₀) (Set.Iic τ) τ := by
    refine (hL.continuousWithinAt (s := Set.Iic τ)).congr_of_eventuallyEq ?_
      (hIccL τ ⟨by linarith, le_rfl⟩)
    filter_upwards [inter_mem_nhdsWithin (Set.Iic τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
      with s hs
    exact hIccL s ⟨le_of_lt hs.2, hs.1⟩
  have hclR : ContinuousWithinAt (weylTrajectory N Z₀) (Set.Ici τ) τ := by
    refine (hR.continuousWithinAt (s := Set.Ici τ)).congr_of_eventuallyEq ?_
      (hIccR τ ⟨le_rfl, by linarith⟩)
    filter_upwards [inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds (by linarith : τ < τ + η))]
      with s hs
    exact hIccR s ⟨hs.1, le_of_lt hs.2⟩
  exact continuousAt_iff_continuous_left_right.mpr ⟨hclL, hclR⟩

end

end Papers.arxiv_2311_00446
