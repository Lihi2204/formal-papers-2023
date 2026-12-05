module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2305_03163.AdditiveZ2Norms
public import Papers.arxiv_2305_03163.IsoscelesFreePolish

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order

/-!
# Binary Expansion Spaces and Shared Cantor Series Infrastructure

This module formalizes Example `\ref{ex:power-of-two}` from Section 4 of Christian Bargetz, Adam
Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 904–910), together with shared Cantor series and
binary-expansion lemmas used by the dyadic and ternary Cantor completions, under standard Lean
axioms.

## Main declarations

- `sum_two_pow_injective`, `sum_two_pow_surjective`: injectivity and surjectivity of finite
  binary-expansion sums `s ↦ ∑ n ∈ s, 2 ^ n`.
- `binExpNormOmega`, `BinExpOmega`, `BinExpOmega.toNatEquiv`, `BinExpOmega.norm_eq_toNatEquiv`,
  `BinExpOmega.countable`, `BinExpOmega.infinite`, `BinExpOmega.discreteTopology`,
  `BinExpOmega.isIsoscelesFree`, `BinExpOmega.isUltrahomogeneous`: the countable infinite discrete
  homogeneous isosceles-free space $X_\omega = (2^{(\omega)}, \sum_{n \in x} 2^n)$.
- `binExpNormFinite`, `BinExpFinite`, `BinExpFinite.equivFinset`, `BinExpFinite.card`,
  `BinExpFinite.isIsoscelesFree`, `BinExpFinite.isUltrahomogeneous`, `BinExpFinite.distSet_eq`,
  `BinExpFinite.distSet_ncard`: the finite spaces $X_m$ of cardinality $2^m$ and distance set
  `{0, ..., 2 ^ m - 1}`.
- `cantor_summable`, `cantor_add_le`, `cantor_eq_zero_of_tsum_eq_zero`, `cantor_tail_bound`,
  `exists_pow_div_lt`, `compactSpace_of_cantor_surj`, `cantor_incl_isometry`,
  `cantor_incl_denseRange`, `surjective_completion_extension`, `exists_first_diff`,
  `cantor_series_split_at`, `cantor_pow_tail_sum`: geometric series and completion helpers for
  Cantor spaces `2^ℕ`.

## Source correspondence

- `\label{ex:power-of-two}` (`main.tex` lines 904–910): `BinExpOmega`, `BinExpFinite`,
  `BinExpOmega.isIsoscelesFree`, `BinExpOmega.isUltrahomogeneous`, `BinExpFinite.distSet_eq`,
  `BinExpFinite.distSet_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Example: Binary expansion spaces -/

section PowerOfTwo

private lemma sum_two_pow_range_add_one (m : ℕ) :
    (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ', two_mul]

private lemma sum_two_pow_lt_of_subset_range {s : Finset ℕ} {m : ℕ}
    (hs : ∀ k ∈ s, k < m) : ∑ k ∈ s, 2 ^ k < 2 ^ m := by
  have hle : ∑ k ∈ s, 2 ^ k ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
    Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (hs k hk)
  linarith [sum_two_pow_range_add_one m]

private lemma sum_two_pow_diff_lt {a b : Finset ℕ}
    (hsum : ∑ n ∈ a, 2 ^ n = ∑ n ∈ b, 2 ^ n) (ha : a.Nonempty)
    (hmax : ∀ x ∈ b, x < a.max' ha) : False := by
  have hupper := sum_two_pow_lt_of_subset_range hmax
  have hlower : 2 ^ a.max' ha ≤ ∑ n ∈ a, 2 ^ n :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.max'_mem a ha)
  omega

/-- The binary-expansion map `s ↦ ∑ n ∈ s, 2 ^ n` on `Finset ℕ` is injective. -/
theorem sum_two_pow_injective :
    Function.Injective (fun s : Finset ℕ ↦ ∑ n ∈ s, 2 ^ n) := by
  intro s t hst; by_contra hne
  have hdiff : (s \ t ∪ t \ s).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  have heq_diff : ∑ n ∈ s \ t, 2 ^ n = ∑ n ∈ t \ s, 2 ^ n := by
    have hsp : ∀ a b : Finset ℕ, ∑ n ∈ a, 2 ^ n = ∑ n ∈ a ∩ b, 2 ^ n + ∑ n ∈ a \ b, 2 ^ n := by
      intro a b
      have hu : a ∩ b ∪ a \ b = a := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb ↦
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2), hu]
    have h1 := hsp s t; have h2 := hsp t s; rw [Finset.inter_comm] at h2; linarith
  let m := (s \ t ∪ t \ s).max' hdiff
  have haux : ∀ a b : Finset ℕ, ∑ n ∈ a \ b, 2 ^ n = ∑ n ∈ b \ a, 2 ^ n →
      m ∈ a \ b → (∀ k ∈ a \ b ∪ b \ a, k ≤ m) → False := fun a b hab hm hle ↦
    sum_two_pow_diff_lt hab ⟨m, hm⟩ fun k hk ↦ by
      have hm_eq : (a \ b).max' ⟨m, hm⟩ = m :=
        le_antisymm (hle _ (Finset.mem_union_left _ (Finset.max'_mem _ _))) (Finset.le_max' _ m hm)
      rw [hm_eq]; exact lt_of_le_of_ne (hle k (Finset.mem_union_right _ hk)) fun hkm ↦
        (Finset.mem_sdiff.mp hk).2 (hkm ▸ (Finset.mem_sdiff.mp hm).1)
  rcases Finset.mem_union.mp (Finset.max'_mem _ hdiff) with hm | hm
  · exact haux s t heq_diff hm fun k hk ↦ Finset.le_max' _ k hk
  · exact haux t s heq_diff.symm hm fun k hk ↦
      Finset.le_max' _ k (Finset.union_comm (t \ s) (s \ t) ▸ hk)

/-- Every natural number is a sum of distinct powers of `2`. -/
theorem sum_two_pow_surjective :
    Function.Surjective (fun s : Finset ℕ ↦ ∑ n ∈ s, 2 ^ n) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, by simp⟩
    · obtain ⟨s, hs⟩ := ih (n / 2) (Nat.div_lt_self hn (by omega))
      let s' : Finset ℕ := s.image (· + 1)
      have hs' : ∑ k ∈ s', 2 ^ k = 2 * (n / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), ← hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · exact ⟨s', by dsimp only; rw [hs']; omega⟩
      · exact ⟨insert 0 s',
          by dsimp only; rw [Finset.sum_insert (by simp [s']), pow_zero, hs']; omega⟩

/-- The additive norm on `FinsetVec ℕ` with weights `r n = 2 ^ n`. -/
noncomputable def binExpNormOmega : AddGroupNorm (FinsetVec ℕ) :=
  additiveNorm (fun n : ℕ ↦ (2 : ℝ) ^ n) fun _ ↦ by positivity

@[simp, grind =] theorem binExpNormOmega_apply (u : FinsetVec ℕ) :
    binExpNormOmega u = ∑ n ∈ u.supp, (2 : ℝ) ^ n := rfl

/-- The countable infinite discrete homogeneous isosceles-free space `X_ω` with weights `2 ^ n`. -/
abbrev BinExpOmega : Type := Z2NormedSpace ℕ binExpNormOmega

/-- Binary-expansion bijection `BinExpOmega ≃ ℕ` matching the norm. -/
noncomputable def BinExpOmega.toNatEquiv : BinExpOmega ≃ ℕ :=
  (Equiv.mk (fun u : BinExpOmega ↦ u.toFinsetVec.supp) (fun s ↦ ⟨⟨s⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    (Equiv.ofBijective (fun s : Finset ℕ ↦ ∑ n ∈ s, 2 ^ n)
      (by exact ⟨sum_two_pow_injective, sum_two_pow_surjective⟩))

@[simp, grind =] theorem BinExpOmega.toNatEquiv_apply (u : BinExpOmega) :
    BinExpOmega.toNatEquiv u = ∑ n ∈ u.toFinsetVec.supp, 2 ^ n := rfl

/-- The norm on `BinExpOmega` equals the natural-number binary expansion. -/
theorem BinExpOmega.norm_eq_toNatEquiv (u : BinExpOmega) :
    ‖u‖ = (BinExpOmega.toNatEquiv u : ℝ) := by
  rw [Z2NormedSpace.norm_eq, binExpNormOmega_apply, BinExpOmega.toNatEquiv_apply]; push_cast; rfl

/-- `BinExpOmega` is countable. -/
instance BinExpOmega.countable : Countable BinExpOmega :=
  Function.Injective.countable BinExpOmega.toNatEquiv.injective

/-- `BinExpOmega` is infinite. -/
instance BinExpOmega.infinite : Infinite BinExpOmega :=
  Infinite.of_surjective BinExpOmega.toNatEquiv BinExpOmega.toNatEquiv.surjective

/-- `BinExpOmega` has the discrete topology. -/
instance BinExpOmega.discreteTopology : DiscreteTopology BinExpOmega := by
  rw [discreteTopology_iff_isOpen_singleton]; intro u
  have hball : Metric.ball u 1 = {u} := by
    ext v; rw [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun huv ↦ ?_, fun h ↦ by subst h; simp⟩
    by_contra hne
    have hpos : 0 < BinExpOmega.toNatEquiv (v - u) := Nat.pos_of_ne_zero fun h0 ↦
      sub_ne_zero.mpr hne (BinExpOmega.toNatEquiv.injective
        (h0.trans (by simp [BinExpOmega.toNatEquiv_apply]; rfl)))
    have h1 : (1 : ℝ) ≤ dist v u := by
      rw [dist_eq_norm, BinExpOmega.norm_eq_toNatEquiv]; exact_mod_cast hpos
    linarith
  exact hball ▸ Metric.isOpen_ball

/-- `BinExpOmega` is isosceles-free. -/
instance BinExpOmega.isIsoscelesFree : IsIsoscelesFree BinExpOmega :=
  Z2NormedSpace.isIsoscelesFree_of_injective fun u v huv ↦ by
    have h : ∀ w : FinsetVec ℕ, binExpNormOmega w = ((∑ n ∈ w.supp, 2 ^ n : ℕ) : ℝ) := fun w ↦ by
      rw [binExpNormOmega_apply]; push_cast; rfl
    rw [h u, h v] at huv; exact FinsetVec.ext (sum_two_pow_injective (Nat.cast_injective huv))

/-- `BinExpOmega` is ultrahomogeneous. -/
theorem BinExpOmega.isUltrahomogeneous : IsUltrahomogeneous BinExpOmega :=
  IsIsoscelesFree.isUltrahomogeneous (Z2NormedSpace.isHomogeneousOfDegree_one binExpNormOmega)

/-- The additive norm on `FinsetVec (Fin m)` with weights `2 ^ i.1`. -/
noncomputable def binExpNormFinite (m : ℕ) : AddGroupNorm (FinsetVec (Fin m)) :=
  additiveNorm (fun i : Fin m ↦ (2 : ℝ) ^ i.1) fun _ ↦ by positivity

@[simp, grind =] theorem binExpNormFinite_apply (m : ℕ) (u : FinsetVec (Fin m)) :
    binExpNormFinite m u = ∑ i ∈ u.supp, (2 : ℝ) ^ i.1 := rfl

/-- The finite homogeneous isosceles-free space `X_m` of size `2 ^ m` with weights `2 ^ i.1`. -/
abbrev BinExpFinite (m : ℕ) : Type := Z2NormedSpace (Fin m) (binExpNormFinite m)

/-- Canonical equivalence between `BinExpFinite m` and `Finset (Fin m)`. -/
def BinExpFinite.equivFinset (m : ℕ) : BinExpFinite m ≃ Finset (Fin m) :=
  ⟨fun u ↦ u.toFinsetVec.supp, fun s ↦ ⟨⟨s⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem BinExpFinite.equivFinset_apply (m : ℕ) (u : BinExpFinite m) :
    BinExpFinite.equivFinset m u = u.toFinsetVec.supp := rfl

@[simp, grind =] theorem BinExpFinite.equivFinset_symm_apply (m : ℕ) (s : Finset (Fin m)) :
    (BinExpFinite.equivFinset m).symm s = ⟨⟨s⟩⟩ := rfl

/-- Finite-type instance on `BinExpFinite m`. -/
instance (m : ℕ) : Fintype (BinExpFinite m) :=
  Fintype.ofEquiv (Finset (Fin m)) (BinExpFinite.equivFinset m).symm

/-- `BinExpFinite m` has cardinality `2 ^ m`. -/
@[simp, grind =] theorem BinExpFinite.card (m : ℕ) : Fintype.card (BinExpFinite m) = 2 ^ m := by
  rw [Fintype.ofEquiv_card, Fintype.card_finset, Fintype.card_fin]

private lemma binExpNormFinite_injective (m : ℕ) : Function.Injective (binExpNormFinite m) := by
  intro u v huv
  have h : ∀ w : FinsetVec (Fin m),
      binExpNormFinite m w = ((∑ n ∈ w.supp.image Fin.val, 2 ^ n : ℕ) : ℝ) := fun w ↦ by
    rw [binExpNormFinite_apply, Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]; push_cast; rfl
  rw [h u, h v] at huv
  have himg := sum_two_pow_injective (Nat.cast_injective huv)
  refine FinsetVec.ext (Finset.ext fun i ↦ ?_)
  have hi : i.1 ∈ u.supp.image Fin.val ↔ i.1 ∈ v.supp.image Fin.val := by rw [himg]
  exact ⟨fun hm ↦ let ⟨_, ha, hai⟩ := Finset.mem_image.mp (hi.mp (Finset.mem_image_of_mem _ hm));
      Fin.ext hai ▸ ha,
    fun hm ↦ let ⟨_, ha, hai⟩ := Finset.mem_image.mp (hi.mpr (Finset.mem_image_of_mem _ hm));
      Fin.ext hai ▸ ha⟩

/-- `BinExpFinite m` is isosceles-free. -/
instance BinExpFinite.isIsoscelesFree (m : ℕ) : IsIsoscelesFree (BinExpFinite m) :=
  Z2NormedSpace.isIsoscelesFree_of_injective (binExpNormFinite_injective m)

/-- `BinExpFinite m` is ultrahomogeneous. -/
theorem BinExpFinite.isUltrahomogeneous (m : ℕ) : IsUltrahomogeneous (BinExpFinite m) :=
  Z2NormedSpace.isUltrahomogeneous_of_injective (binExpNormFinite_injective m)

/-- The distance set of `BinExpFinite m` is `{0, ..., 2 ^ m - 1}`. -/
theorem BinExpFinite.distSet_eq (m : ℕ) :
    distSet (BinExpFinite m) = Nat.cast '' (Finset.range (2 ^ m) : Set ℕ) := by
  ext r; simp only [mem_distSet, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨∑ i ∈ (u - v).toFinsetVec.supp, 2 ^ i.1, ?_, ?_⟩
    · rw [← Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
      exact sum_two_pow_lt_of_subset_range fun n hn ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn; exact i.isLt
    · rw [dist_eq_norm, Z2NormedSpace.norm_eq, binExpNormFinite_apply]; push_cast; rfl
  · rintro ⟨k, hk, rfl⟩; obtain ⟨s, hs⟩ := sum_two_pow_surjective k
    have hs_lt : ∀ n ∈ s, n < m := fun n hn ↦ by
      by_contra hnm
      have hge : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hnm)
      have hle : 2 ^ n ≤ k := hs ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hn
      omega
    let t : Finset (Fin m) := s.attach.image fun p ↦ ⟨p.1, hs_lt p.1 p.2⟩
    refine ⟨⟨⟨t⟩⟩, 0, ?_⟩
    rw [dist_zero_right, Z2NormedSpace.norm_eq, binExpNormFinite_apply]
    have ht_sum : ∑ i ∈ t, 2 ^ i.1 = k := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (congrArg Fin.val hab))]
      simpa [Finset.sum_attach] using hs
    rw [← ht_sum]; push_cast; rfl

/-- The distance set of `BinExpFinite m` has cardinality `2 ^ m`. -/
theorem BinExpFinite.distSet_ncard (m : ℕ) : (distSet (BinExpFinite m)).ncard = 2 ^ m := by
  rw [BinExpFinite.distSet_eq m, Set.ncard_image_of_injective _ Nat.cast_injective,
    Set.ncard_coe_finset, Finset.card_range]

end PowerOfTwo

/-! ### Shared Cantor series infrastructure -/

section CantorSeriesInfra

/-- Geometric Cantor series `∑' n, if f n = 0 then 0 else r ^ n` is summable for `0 ≤ r < 1`. -/
theorem cantor_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ℕ → ZMod 2) :
    Summable (fun n : ℕ ↦ if f n = 0 then (0 : ℝ) else r ^ n) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _])
    (fun _ ↦ by split_ifs <;> [exact pow_nonneg hr0 _; exact le_rfl])
    (summable_geometric_of_lt_one hr0 hr1)

/-- Subadditivity of the geometric Cantor weight `∑' n, if f n = 0 then 0 else r ^ n`. -/
theorem cantor_add_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f g : ℕ → ZMod 2) :
    (∑' n : ℕ, if f n + g n = 0 then (0 : ℝ) else r ^ n) ≤
      (∑' n : ℕ, if f n = 0 then (0 : ℝ) else r ^ n) +
        (∑' n : ℕ, if g n = 0 then (0 : ℝ) else r ^ n) := by
  have hf := cantor_summable hr0 hr1 f; have hg := cantor_summable hr0 hr1 g
  have hle : ∀ n : ℕ, (if f n + g n = 0 then (0 : ℝ) else r ^ n) ≤
      (if f n = 0 then (0 : ℝ) else r ^ n) + (if g n = 0 then (0 : ℝ) else r ^ n) := fun n ↦ by
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (f n) with hf0 | hf0 <;>
      rcases zmod2_eq_zero_or_one (g n) with hg0 | hg0 <;>
      simp [hf0, hg0, h01.symm, h11, pow_nonneg hr0 n]
  calc ∑' n : ℕ, (if f n + g n = 0 then (0 : ℝ) else r ^ n)
      ≤ ∑' n : ℕ, ((if f n = 0 then (0 : ℝ) else r ^ n) +
          (if g n = 0 then (0 : ℝ) else r ^ n)) :=
        (cantor_summable hr0 hr1 (f + g)).tsum_le_tsum hle (hf.add hg)
    _ = (∑' n : ℕ, if f n = 0 then (0 : ℝ) else r ^ n) +
          (∑' n : ℕ, if g n = 0 then (0 : ℝ) else r ^ n) := hf.tsum_add hg

/-- Vanishing of a geometric Cantor series implies every term is zero when `0 < r < 1`. -/
theorem cantor_eq_zero_of_tsum_eq_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℕ → ZMod 2} (hf : ∑' n : ℕ, (if f n = 0 then (0 : ℝ) else r ^ n) = 0) (n : ℕ) :
    f n = 0 := by
  have hle := (cantor_summable hr0.le hr1 f).le_tsum n fun _ _ ↦ by split_ifs <;> positivity
  rw [hf] at hle; split_ifs at hle with h0 <;>
    [exact h0; exact absurd hle (not_le_of_gt (by positivity))]

/-- Tail upper bound `r ^ N / (1 - r)` for geometric Cantor series agreeing with `0` below `N`. -/
theorem cantor_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ℕ → ZMod 2} {N : ℕ} (hf : ∀ n < N, f n = 0) :
    (∑' n : ℕ, if f n = 0 then (0 : ℝ) else r ^ n) ≤ r ^ N / (1 - r) := by
  have hsum := cantor_summable hr0 hr1 f
  rw [← hsum.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun n hn ↦ by
    simp [hf n (Finset.mem_range.mp hn)]), zero_add]
  have hgeom : Summable (fun k : ℕ ↦ r ^ (k + N)) := by
    simpa [pow_add] using (summable_geometric_of_lt_one hr0 hr1).mul_right (r ^ N)
  refine (((summable_nat_add_iff N).mpr hsum).tsum_le_tsum
    (fun _ ↦ by split_ifs <;> [exact pow_nonneg hr0 _; exact le_rfl]) hgeom).trans_eq ?_
  simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv, mul_comm]

/-- For `r < 1` and `ε > 0`, there exists `N` with `r ^ N / (1 - r) < ε`. -/
theorem exists_pow_div_lt {r : ℝ} (hr1 : r < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, r ^ N / (1 - r) < ε := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hε h1r) hr1
  exact ⟨N, (div_lt_iff₀ h1r).mpr hN⟩

/-- Any metric space admitting a continuous surjection from `ℕ → Bool` controlled by geometric
prefix agreement is compact. -/
theorem compactSpace_of_cantor_surj {X : Type*} [MetricSpace X] {r : ℝ}
    (hr1 : r < 1) (toFun : (ℕ → Bool) → X) (hsurj : Function.Surjective toFun)
    (hdist : ∀ b₁ b₂ : ℕ → Bool, ∀ N : ℕ,
      (∀ n < N, b₁ n = b₂ n) → dist (toFun b₁) (toFun b₂) ≤ r ^ N / (1 - r)) :
    CompactSpace X := by
  have hcont : Continuous toFun := by
    rw [continuous_iff_continuousAt]; intro b₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_div_lt hr1 hε
    let U : Set (ℕ → Bool) := ⋂ n ∈ Finset.range N, (fun b : ℕ → Bool ↦ b n) ⁻¹' {b₀ n}
    have hU_open : IsOpen U := isOpen_biInter_finset fun n _ ↦
      (isOpen_discrete ({b₀ n} : Set Bool)).preimage (continuous_apply n)
    exact Filter.eventually_of_mem (hU_open.mem_nhds (by simp [U])) fun b hb ↦ by
      simp only [U, Set.mem_iInter, Finset.mem_range, Set.mem_preimage,
        Set.mem_singleton_iff] at hb
      exact lt_of_le_of_lt (hdist b b₀ N hb) hN
  rw [← isCompact_univ_iff, ← hsurj.range_eq]
  exact isCompact_range hcont

/-- Characteristic inclusion from `Z2NormedSpace ℕ (additiveNorm (r ^ ·))` into a geometric
Cantor normed group is an isometry. -/
theorem cantor_incl_isometry {X : Type*} [NormedAddCommGroup X]
    (val : X → ℕ → ZMod 2) (r : ℝ) (hr : ∀ n, 0 < r ^ n)
    (hnorm : ∀ x : X, ‖x‖ = ∑' n : ℕ, if val x n = 0 then (0 : ℝ) else r ^ n)
    (hsub : ∀ x y : X, ∀ n : ℕ, val (x - y) n = val x n - val y n)
    (incl : Z2NormedSpace ℕ (additiveNorm (fun n ↦ r ^ n) hr) → X)
    (hincl : ∀ u n, val (incl u) n = if n ∈ u.toFinsetVec.supp then 1 else 0) :
    Isometry incl := Isometry.of_dist_eq fun u v ↦ by
  rw [dist_eq_norm, hnorm, Z2NormedSpace.dist_eq, additiveNorm_apply, FinsetVec.supp_add]
  have hterm : (fun n : ℕ ↦ if val (incl u - incl v) n = 0 then (0 : ℝ) else r ^ n) =
      fun n : ℕ ↦ if (if n ∈ u.toFinsetVec.supp then (1 : ZMod 2) else 0) -
          (if n ∈ v.toFinsetVec.supp then (1 : ZMod 2) else 0) = 0 then (0 : ℝ) else r ^ n := by
    ext n; rw [hsub, hincl, hincl]
  rw [hterm, tsum_eq_sum (s := symmDiff u.toFinsetVec.supp v.toFinsetVec.supp)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_symmDiff] at hn; rcases hn with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;> simp [hu, hv]
  · intro n hn; rw [Finset.mem_symmDiff] at hn
    by_cases hu : n ∈ u.toFinsetVec.supp <;> by_cases hv : n ∈ v.toFinsetVec.supp <;> simp_all

/-- Characteristic inclusion from `Z2NormedSpace ℕ (additiveNorm (r ^ ·))` into a geometric
Cantor normed group has dense range. -/
theorem cantor_incl_denseRange {X : Type*} [NormedAddCommGroup X]
    (val : X → ℕ → ZMod 2) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hnorm : ∀ x : X, ‖x‖ = ∑' n : ℕ, if val x n = 0 then (0 : ℝ) else r ^ n)
    (hsub : ∀ x y : X, ∀ n : ℕ, val (x - y) n = val x n - val y n)
    (incl : Z2NormedSpace ℕ (additiveNorm (fun n ↦ r ^ n) fun _ ↦ pow_pos hr0 _) → X)
    (hincl : ∀ u n, val (incl u) n = if n ∈ u.toFinsetVec.supp then 1 else 0) :
    DenseRange incl := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := exists_pow_div_lt hr1 hε
  let s : Finset ℕ := (Finset.range N).filter fun n ↦ val x n ≠ 0
  refine ⟨⟨⟨s⟩⟩, ?_⟩; rw [dist_comm, dist_eq_norm, hnorm]
  refine lt_of_le_of_lt (cantor_tail_bound hr0.le hr1 fun n hn ↦ ?_) hN
  rw [hsub, hincl]; simp only [Finset.mem_filter, Finset.mem_range, s]
  rcases zmod2_eq_zero_or_one (val x n) with h0 | h1 <;> [simp [h0]; simp [h1, hn]]

/-- Dense isometric embeddings into complete spaces induce surjective completion extensions. -/
theorem surjective_completion_extension {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] (ι : IsometryEmbedding X Y) (hdense : DenseRange ι) :
    Function.Surjective (UniformSpace.Completion.extension ι) := by
  let φ := UniformSpace.Completion.extension ι
  have hclosed : IsClosed (Set.range φ) :=
    ι.isometry.completion_extension.isUniformInducing.isComplete_range.isClosed
  have hsub : Set.range ι ⊆ Set.range φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, UniformSpace.Completion.extension_coe ι.isometry.uniformContinuous x⟩
  rw [← Set.range_eq_univ]
  exact Set.univ_subset_iff.mp (hdense.closure_range ▸ hclosed.closure_subset_iff.mpr hsub)

/-- Distinct sequences `f ≠ g : ℕ → ZMod 2` admit a first index where they differ. -/
theorem exists_first_diff {f g : ℕ → ZMod 2} (hne : f ≠ g) :
    ∃ n₀ : ℕ, (∀ n < n₀, f n = g n) ∧ f n₀ ≠ g n₀ := by
  classical
  have hex : ∃ n : ℕ, f n ≠ g n := by by_contra hall; push Not at hall; exact hne (funext hall)
  exact ⟨Nat.find hex, fun n hn ↦ by by_contra h; exact Nat.find_min hex hn h, Nat.find_spec hex⟩

/-- Splitting a geometric Cantor series at index `n₀` into prefix, term `n₀`, and tail. -/
theorem cantor_series_split_at {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ℕ → ZMod 2) (n₀ : ℕ) :
    (∑' n : ℕ, if f n = 0 then (0 : ℝ) else r ^ n) =
      (∑ n ∈ Finset.range n₀, if f n = 0 then (0 : ℝ) else r ^ n) +
        (if f n₀ = 0 then (0 : ℝ) else r ^ n₀) +
        ∑' k : ℕ, if f (k + (n₀ + 1)) = 0 then (0 : ℝ) else r ^ (k + (n₀ + 1)) := by
  have hs := cantor_summable hr0 hr1 f
  have h1 := hs.sum_add_tsum_nat_add n₀
  have h2 := ((summable_nat_add_iff n₀).mpr hs).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add, add_assoc] at h2; rw [add_comm 1 n₀] at h2; linarith

/-- Closed form for the shifted geometric tail `∑' k, r ^ (k + (m + 1))`. -/
theorem cantor_pow_tail_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑' k : ℕ, r ^ (k + (m + 1)) = r ^ (m + 1) / (1 - r) := by
  simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv, mul_comm]

end CantorSeriesInfra

end Papers.arxiv_2305_03163
