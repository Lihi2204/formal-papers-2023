module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.NormK
public import Papers.arxiv_2306_10895.UltimateCompleteness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Single

/-!
# Dynamical Limit, Fixed-Point Partition, and Ultimate Completeness of $\mathcal{F}_k(A_\infty)$

This module formalizes the dynamical limit $A_\infty = \lim_{n \to \infty} \mathcal{G}_k^n(A)$,
fixed-point partitions, and sharp ultimate completeness criteria for $\mathcal{F}_k(A_\infty)$
from Subsection 5.3 (`lines 922–1032`) of Shoichi Kamada, *On the construction of a family of sets
of positive integers closed under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.normKGSet`, `Papers.arxiv_2306_10895.normKGSet_def`,
  `Papers.arxiv_2306_10895.mem_normKGSet_iff`,
  `Papers.arxiv_2306_10895.continuous_normKGSet`: the subset-valued dynamical operator
  $\mathcal{G}_k : 2^{\mathbb{N}_+} \to 2^{\mathbb{N}_+}$.
- `Papers.arxiv_2306_10895.normKLimit`, `Papers.arxiv_2306_10895.normKLimit_def`,
  `Papers.arxiv_2306_10895.mem_normKLimit_iff`,
  `Papers.arxiv_2306_10895.tendsto_normKGSet_iterate`,
  `Papers.arxiv_2306_10895.infinite_normKLimit`,
  `Papers.arxiv_2306_10895.fixed_normKGSet_normKLimit`,
  `Papers.arxiv_2306_10895.exists_partition_fixed_normKLimit`: convergence of iterates of
  $\mathcal{G}_k$ on infinite sets to `normKLimit k A` and fixed-point partition.
- `Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_of_limit_witness`,
  `Papers.arxiv_2306_10895.one_notMem_of_mem_normKFamily_not_insert`,
  `Papers.arxiv_2306_10895.one_notMem_normKLimit_of_notMem`: sharp repaired ultimate
  completeness criterion for $\mathcal{F}_k(A_{\infty})$ and invariant `1 ∉ A` propagation.

## Source correspondence

- `Construction2025.tex` (Subsection `5.3`,
  lines 922–1032):
  - Limit & Fixed-Point Partition Prop (lines 922–967):
    `Papers.arxiv_2306_10895.tendsto_normKGSet_iterate`,
    `Papers.arxiv_2306_10895.infinite_normKLimit`,
    `Papers.arxiv_2306_10895.fixed_normKGSet_normKLimit`,
    `Papers.arxiv_2306_10895.exists_partition_fixed_normKLimit`.
  - Ultimate Completeness Prop (lines 969–1032) and Eq. `(5.4)`:
    `Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_of_limit_witness`,
    `Papers.arxiv_2306_10895.one_notMem_of_mem_normKFamily_not_insert`,
    `Papers.arxiv_2306_10895.one_notMem_normKLimit_of_notMem`.

## Formalization notes

- In the proof of the limit/partition proposition (lines 942–952), the displayed formulas for
  `{a, 2a + 1, ...}` with `|𝒥_1^{(k)}| = 1` and `A_fixed = {a, 2a}` can fail for `k ≥ 14`, whereas
  the proposition itself holds for all `k` with `A_fixed = {a₁}` (counterexamples are formalized in
  `Papers.arxiv_2306_10895.NormKCounterexamples`).
- The ultimate completeness proposition (lines 969–1032) holds sharply when the witness support
  `y.support` lies in `normKLimit k A` (counterexamples and joint witnesses are formalized in
  `Papers.arxiv_2306_10895.NormKCounterexamples` and
  `Papers.arxiv_2306_10895.NormKWitnesses`; see `Papers/arxiv_2306_10895/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set Topology

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem finite_Iio_pnat (n : ℕ+) : (Set.Iio n).Finite :=
  (Set.finite_Iio (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem one_le_pnat (a : ℕ+) : (1 : ℕ+) ≤ a :=
  Nat.succ_le_of_lt a.2

private theorem pnat_lt_two_mul (a : ℕ+) : a < 2 * a := by
  change (a : ℕ) < ((2 * a : ℕ+) : ℕ)
  rw [PNat.mul_coe]
  exact lt_mul_of_one_lt_left a.2 Nat.one_lt_two

private lemma strictMono_sub_le {f : ℕ+ → ℕ+} (hf : StrictMono f) :
    ∀ (d : ℕ) (u v : ℕ+), (u : ℕ) + d = (v : ℕ) →
      (f u : ℕ) + d ≤ (f v : ℕ) := by
  intro d
  induction d with
  | zero =>
    intro u v huv
    have heq : u = v := PNat.coe_injective (by simpa using huv)
    subst heq; simp
  | succ d ih =>
    intro u v huv
    let w : ℕ+ := ⟨(u : ℕ) + d, Nat.add_pos_left u.2 d⟩
    have hwv : w < v := by
      change (u : ℕ) + d < (v : ℕ)
      exact huv ▸ Nat.lt_succ_self ((u : ℕ) + d)
    have h1 := ih u w rfl
    have h2 : (f w : ℕ) < (f v : ℕ) := hf hwv
    omega

private lemma eq_of_strictMono_id_le_of_le {f : ℕ+ → ℕ+} (hf : StrictMono f)
    (hle : ∀ n : ℕ+, n ≤ f n) {u v : ℕ+} (huv : u ≤ v) (hv : f v = v) : f u = u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  have hsub : (f u : ℕ) + d ≤ (u : ℕ) + d := hd ▸ hv ▸ strictMono_sub_le hf d u v hd.symm
  exact PNat.coe_injective (le_antisymm (Nat.add_le_add_iff_right.mp hsub) (hle u))

/-! ### 1. Dynamical Limit and Fixed-Point Partition -/

/-- The subset-valued dynamical operator $\mathcal{G}_k : 2^{\mathbb{N}_+} \to 2^{\mathbb{N}_+}$. -/
noncomputable def normKGSet (k : ℕ) (A : Set ℕ+) : Set ℕ+ :=
  charEquiv.symm (greedyG (normKOp k) A)

/-- Definitional equality for `Papers.arxiv_2306_10895.normKGSet`. -/
theorem normKGSet_def (k : ℕ) (A : Set ℕ+) :
    normKGSet k A = charEquiv.symm (greedyG (normKOp k) A) :=
  rfl

@[simp]
theorem mem_normKGSet_iff {k : ℕ} {A : Set ℕ+} {n : ℕ+} :
    n ∈ normKGSet k A ↔ nthPos (nonStarSet (normKOp k) A) n ∈ A := by
  rw [normKGSet_def, mem_charEquiv_symm_iff, greedyG_eq_one_iff]

/-- Continuity of `Papers.arxiv_2306_10895.normKGSet k` in `(Set ℕ+, ρ)`. -/
theorem continuous_normKGSet (k : ℕ) : Continuous (normKGSet k) :=
  isometry_charEquiv_symm.continuous.comp (continuous_greedyG (coInfiniteOnFinset_normKOp k))

/-- Eventual membership limit $A_{\infty} = \lim_{n \to \infty} \mathcal{G}_k^n(A)$. -/
noncomputable def normKLimit (k : ℕ) (A : Set ℕ+) : Set ℕ+ :=
  {x : ℕ+ | ∀ᶠ n in atTop, x ∈ (normKGSet k)^[n] A}

/-- Definitional equality for `Papers.arxiv_2306_10895.normKLimit`. -/
theorem normKLimit_def (k : ℕ) (A : Set ℕ+) :
    normKLimit k A = {x : ℕ+ | ∀ᶠ n in atTop, x ∈ (normKGSet k)^[n] A} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2306_10895.normKLimit`. -/
theorem mem_normKLimit_iff {k : ℕ} {A : Set ℕ+} {x : ℕ+} :
    x ∈ normKLimit k A ↔ ∀ᶠ n in atTop, x ∈ (normKGSet k)^[n] A :=
  Iff.rfl

private lemma nthPos_eq_of_strictMono_range {f : ℕ+ → ℕ+} {A : Set ℕ+}
    (hf : StrictMono f) (hfr : Set.range f = A) (r : ℕ+) : nthPos A r = f r := by
  have hA : A.Infinite := hfr ▸ Set.infinite_range_of_injective hf.injective
  have hnat : ∀ m : ℕ, nthPos A m.succPNat = f m.succPNat := fun m ↦ by
    induction m with
    | zero =>
      have h0 : (0 : ℕ).succPNat = 1 := rfl
      rw [h0]
      apply le_antisymm
      · have hf1 : f 1 ∈ A := hfr ▸ ⟨1, rfl⟩
        obtain ⟨j, hj⟩ := (mem_iff_exists_nthPos hA).mp hf1
        rw [← hj]; exact (nthPos_le_nthPos_iff hA).mpr (one_le_pnat j)
      · obtain ⟨k, hk⟩ : ∃ k : ℕ+, f k = nthPos A 1 := hfr.symm ▸ nthPos_mem hA 1
        rw [← hk]; exact hf.monotone (one_le_pnat k)
    | succ m ih =>
      apply le_antisymm
      · have hfm : f (m + 1).succPNat ∈ A := hfr ▸ ⟨(m + 1).succPNat, rfl⟩
        obtain ⟨i, hi⟩ := (mem_iff_exists_nthPos hA).mp hfm
        have hlt_m : m.succPNat < i := (nthPos_lt_nthPos_iff hA).mp
          (by rw [ih, hi]; exact hf (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self m)))
        rw [← hi]; exact (nthPos_le_nthPos_iff hA).mpr (by
          change m + 1 < (i : ℕ) at hlt_m; change m + 1 + 1 ≤ (i : ℕ); omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ+, f j = nthPos A (m + 1).succPNat :=
          hfr.symm ▸ nthPos_mem hA (m + 1).succPNat
        have hlt_m : m.succPNat < j := hf.lt_iff_lt.mp (by
          rw [← ih, hj]
          exact strictMono_nthPos hA (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self m)))
        rw [← hj]; exact hf.monotone (by
          change m + 1 < (j : ℕ) at hlt_m; change m + 1 + 1 ≤ (j : ℕ); omega)
  simpa [PNat.succPNat_natPred] using hnat r.natPred

private lemma infinite_normKGSet {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) :
    (normKGSet k A).Infinite := by
  let S : Set ℕ+ := nonStarSet (normKOp k) A
  have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp k) A
  have himg : nthPos S '' normKGSet k A = A := by
    ext y
    simp only [Set.mem_image, mem_normKGSet_iff]
    refine ⟨fun ⟨_, hn, hny⟩ ↦ hny ▸ hn, fun hyA ↦ ?_⟩
    obtain ⟨n, hsn⟩ := (mem_iff_exists_nthPos hSinf).mp ((mem_nonStarSet_iff).mpr (Or.inl hyA))
    exact ⟨n, hsn.symm ▸ hyA, hsn⟩
  by_contra hfin
  exact hA (himg ▸ (Set.not_infinite.mp hfin).image (nthPos S))

private lemma nthPos_nonStarSet_nthPos_normKGSet {k : ℕ} {A : Set ℕ+} (hA : A.Infinite)
    (r : ℕ+) :
    nthPos (nonStarSet (normKOp k) A) (nthPos (normKGSet k A) r) = nthPos A r := by
  let S : Set ℕ+ := nonStarSet (normKOp k) A
  let B : Set ℕ+ := normKGSet k A
  have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp k) A
  have hBinf : B.Infinite := infinite_normKGSet hA
  let f : ℕ+ → ℕ+ := fun n ↦ nthPos S (nthPos B n)
  have hf : StrictMono f := (strictMono_nthPos hSinf).comp (strictMono_nthPos hBinf)
  have hfr : Set.range f = A := by
    ext y; simp only [Set.mem_range, f]
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ mem_normKGSet_iff.mp (nthPos_mem hBinf n), fun hyA ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp ((mem_nonStarSet_iff).mpr (Or.inl hyA))
    obtain ⟨n, rfl⟩ := (mem_iff_exists_nthPos hBinf).mp (mem_normKGSet_iff.mpr hyA)
    exact ⟨n, rfl⟩
  exact (nthPos_eq_of_strictMono_range hf hfr r).symm

private lemma infinite_iterate_normKGSet {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) (n : ℕ) :
    ((normKGSet k)^[n] A).Infinite := by
  induction n with
  | zero => simpa using hA
  | succ n ih => rw [Function.iterate_succ_apply']; exact infinite_normKGSet ih

private lemma eventually_nthPos_iterate_const {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) (r : ℕ+) :
    ∃ N : ℕ, ∃ m : ℕ+, ∀ n ≥ N, nthPos ((normKGSet k)^[n] A) r = m := by
  classical
  let g : ℕ → ℕ := fun n ↦ (nthPos ((normKGSet k)^[n] A) r : ℕ)
  have hg : Antitone g := antitone_nat_of_succ_le fun n ↦ by
    have hinf := infinite_iterate_normKGSet (k := k) hA n
    have h1 := le_nthPos (nonStarSet_infinite (coInfiniteOnFinset_normKOp k) ((normKGSet k)^[n] A))
      (nthPos (normKGSet k ((normKGSet k)^[n] A)) r)
    have h2 := nthPos_nonStarSet_nthPos_normKGSet (k := k) hinf r
    have hle : nthPos (normKGSet k ((normKGSet k)^[n] A)) r ≤ nthPos ((normKGSet k)^[n] A) r :=
      h1.trans_eq h2
    dsimp only [g]; rw [Function.iterate_succ_apply']; exact hle
  have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
  let m : ℕ := WellFounded.min Nat.lt_wfRel.wf (Set.range g) hne
  obtain ⟨N, hN⟩ := WellFounded.min_mem Nat.lt_wfRel.wf (Set.range g) hne
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [← hN]; exact (nthPos ((normKGSet k)^[N] A) r).2
  let m' : ℕ+ := ⟨m, hm_pos⟩
  refine ⟨N, m', fun n hn ↦ PNat.coe_injective ?_⟩
  change g n = m
  refine le_antisymm ?_ ?_
  · dsimp only [m]; rw [← hN]; exact hg hn
  · exact not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf (Set.range g) ⟨n, rfl⟩)

private noncomputable def limElem (k : ℕ) (A : Set ℕ+) (r : ℕ+) : ℕ+ := by
  classical
  exact if h : A.Infinite then Classical.choose (Classical.choose_spec
    (eventually_nthPos_iterate_const (k := k) h r)) else 1

private lemma eventually_nthPos_iterate_eq {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) (r : ℕ+) :
    ∃ N : ℕ, ∀ n ≥ N, nthPos ((normKGSet k)^[n] A) r = limElem k A r := by
  classical
  have hspec := Classical.choose_spec (eventually_nthPos_iterate_const (k := k) hA r)
  have hlim : limElem k A r = Classical.choose hspec := by simp [limElem, hA]
  rw [hlim]
  exact ⟨Classical.choose (eventually_nthPos_iterate_const (k := k) hA r),
    Classical.choose_spec hspec⟩

/-- Iterates `(normKGSet k)^[n] A` converge in `(Set ℕ+, ρ)` to `normKLimit k A` for any infinite
set `A : Set ℕ+`. -/
theorem tendsto_normKGSet_iterate {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) :
    Tendsto (fun n ↦ (normKGSet k)^[n] A) atTop (𝓝 (normKLimit k A)) := by
  classical
  rw [tendsto_iff_eventually_inter_Iic]
  intro M
  let N_of : ℕ+ → ℕ := fun r ↦ Classical.choose (eventually_nthPos_iterate_eq (k := k) hA r)
  let N : ℕ := (Finset.range (M : ℕ)).sup fun m ↦ N_of m.succPNat
  have hN : ∀ n ≥ N, ((normKGSet k)^[n] A) ∩ Set.Iic M = ((normKGSet k)^[N] A) ∩ Set.Iic M := by
    intro n hn
    have hnr : ∀ r ≤ M, nthPos ((normKGSet k)^[n] A) r = nthPos ((normKGSet k)^[N] A) r := by
      intro r hrM
      have hNr : N_of r ≤ N := by
        have hr_lt : r.natPred < (M : ℕ) :=
          Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt r.2)) hrM
        simpa only [PNat.succPNat_natPred] using
          Finset.le_sup (f := fun m ↦ N_of m.succPNat) (Finset.mem_range.mpr hr_lt)
      have hspec := Classical.choose_spec (eventually_nthPos_iterate_eq (k := k) hA r)
      rw [hspec n (hNr.trans hn), hspec N hNr]
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    refine and_congr_left fun hxM ↦ ?_
    have hiff : ∀ t : ℕ,
        x ∈ (normKGSet k)^[t] A ↔ ∃ r ≤ M, nthPos ((normKGSet k)^[t] A) r = x := fun t ↦ by
      have htinf := infinite_iterate_normKGSet (k := k) hA t
      rw [mem_iff_exists_nthPos htinf]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, (le_nthPos htinf r).trans (hr ▸ hxM), hr⟩,
        fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
    rw [hiff n, hiff N]
    exact exists_congr fun r ↦ and_congr_right fun hrM ↦ by rw [hnr r hrM]
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
  refine and_congr_left fun hxM ↦ ?_
  have heq_m : ∀ m ≥ N, x ∈ (normKGSet k)^[m] A ↔ x ∈ (normKGSet k)^[N] A := fun m hm ↦ by
    simpa only [Set.mem_inter_iff, Set.mem_Iic, hxM, and_true] using Set.ext_iff.mp (hN m hm) x
  have hlim_N : x ∈ normKLimit k A ↔ x ∈ (normKGSet k)^[N] A := by
    rw [mem_normKLimit_iff, eventually_atTop]
    exact ⟨fun ⟨K, hK⟩ ↦ (heq_m (max N K) (le_max_left _ _)).mp (hK _ (le_max_right _ _)),
      fun hxN ↦ ⟨N, fun m hm ↦ (heq_m m hm).mpr hxN⟩⟩
  exact (heq_m n hn).trans hlim_N.symm

/-- Infiniteness of `normKLimit k A` whenever `A` is infinite. -/
theorem infinite_normKLimit {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) : (normKLimit k A).Infinite := by
  have hstrict : StrictMono (limElem k A) := by
    intro r₁ r₂ hr
    obtain ⟨N₁, hN₁⟩ := eventually_nthPos_iterate_eq (k := k) hA r₁
    obtain ⟨N₂, hN₂⟩ := eventually_nthPos_iterate_eq (k := k) hA r₂
    rw [← hN₁ (max N₁ N₂) (le_max_left _ _), ← hN₂ (max N₁ N₂) (le_max_right _ _)]
    exact strictMono_nthPos (infinite_iterate_normKGSet hA (max N₁ N₂)) hr
  have hsub : Set.range (limElem k A) ⊆ normKLimit k A := by
    rintro x ⟨r, rfl⟩
    obtain ⟨N, hN⟩ := eventually_nthPos_iterate_eq (k := k) hA r
    rw [mem_normKLimit_iff, eventually_atTop]
    exact ⟨N, fun n hn ↦ hN n hn ▸ nthPos_mem (infinite_iterate_normKGSet hA n) r⟩
  exact (Set.infinite_range_of_injective hstrict.injective).mono hsub

/-- `normKLimit k A` is a fixed point of `normKGSet k` whenever `A` is infinite. -/
theorem fixed_normKGSet_normKLimit {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) :
    normKGSet k (normKLimit k A) = normKLimit k A := by
  have ht := tendsto_normKGSet_iterate (k := k) hA
  have ht1 : Tendsto (fun n ↦ normKGSet k ((normKGSet k)^[n] A)) atTop (𝓝 (normKLimit k A)) := by
    simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr ht
  have ht2 : Tendsto (fun n ↦ normKGSet k ((normKGSet k)^[n] A)) atTop
      (𝓝 (normKGSet k (normKLimit k A))) :=
    (continuous_normKGSet k).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique ht2 ht1

private lemma nthPos_nonStarSet_le_isLeast {k : ℕ} {B : Set ℕ+} {a₁ : ℕ+}
    (hB : IsLeast B a₁) : ∀ m ≤ a₁, nthPos (nonStarSet (normKOp k) B) m = m := by
  intro m hm
  have hSinf : (nonStarSet (normKOp k) B).Infinite :=
    nonStarSet_infinite (coInfiniteOnFinset_normKOp k) B
  have hnth_univ : ∀ r : ℕ+, nthPos (Set.univ : Set ℕ+) r = r :=
    fun r ↦ nthPos_eq_of_strictMono_range strictMono_id Set.range_id r
  have hagree : (Set.univ : Set ℕ+) ∩ Set.Iic (nthPos (Set.univ : Set ℕ+) a₁) =
      nonStarSet (normKOp k) B ∩ Set.Iic (nthPos (Set.univ : Set ℕ+) a₁) := by
    rw [hnth_univ, Set.univ_inter]; ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, mem_nonStarSet_iff,
      mem_iUnion_prefixOp_iff_of_empty (normKOp_empty k)]
    refine (and_iff_right_of_imp fun hx ↦ ?_).symm
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · right; rintro ⟨_, hxJ⟩
      have hIio : B ∩ Set.Iio x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyB, hyx⟩ ↦
        (not_lt_of_ge (hB.2 hyB)) (lt_of_lt_of_le hyx hx)
      rw [hIio, normKOp_empty] at hxJ; exact hxJ
  exact (nthPos_prefix_eq Set.infinite_univ hSinf a₁ hagree m hm).symm.trans (hnth_univ m)

private lemma isLeast_normKGSet {k : ℕ} {B : Set ℕ+} {a₁ : ℕ+} (hB : IsLeast B a₁) :
    IsLeast (normKGSet k B) a₁ := by
  have hnth := nthPos_nonStarSet_le_isLeast (k := k) hB
  refine ⟨by rw [mem_normKGSet_iff, hnth a₁ le_rfl]; exact hB.1, fun m hm ↦ ?_⟩
  by_contra! hlt; rw [mem_normKGSet_iff, hnth m hlt.le] at hm
  exact (not_lt_of_ge (hB.2 hm)) hlt

private lemma normKGSet_singleton (k : ℕ) (a₁ : ℕ+) : normKGSet k ({a₁} : Set ℕ+) = {a₁} := by
  have hSinf : (nonStarSet (normKOp k) ({a₁} : Set ℕ+)).Infinite :=
    nonStarSet_infinite (coInfiniteOnFinset_normKOp k) {a₁}
  have hisl : IsLeast ({a₁} : Set ℕ+) a₁ :=
    ⟨Set.mem_singleton a₁, fun x hx ↦ le_of_eq (Set.mem_singleton_iff.mp hx).symm⟩
  have hleast := isLeast_normKGSet (k := k) hisl
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ (hleast.2 hx).eq_or_lt.elim (fun h ↦ h.symm) (fun hgt ↦ ?_),
    fun h ↦ h ▸ hleast.1⟩
  rw [mem_normKGSet_iff, Set.mem_singleton_iff] at hx
  have hlt := (nthPos_lt_nthPos_iff hSinf).mpr hgt
  rw [nthPos_nonStarSet_le_isLeast hisl a₁ le_rfl, hx] at hlt; exact absurd hlt (lt_irrefl _)

/-- Existence of a fixed-point partition `A_fixed ∪ A_residual = normKLimit k A` with
`normKGSet k A_fixed = A_fixed` and `greedyF (normKOp k) (charEquiv (A_fixed ∩ Set.Iio (2 * a₁)))
= A_fixed ∩ Set.Iio (2 * a₁)`. -/
theorem exists_partition_fixed_normKLimit {k : ℕ} {A : Set ℕ+} (hA : A.Infinite) {a₁ : ℕ+}
    (ha₁ : IsLeast A a₁) :
    ∃ A_fixed A_residual : Set ℕ+,
      A_fixed ∪ A_residual = normKLimit k A ∧ A_fixed.Nonempty ∧ A_residual.Nonempty ∧
      Disjoint A_fixed A_residual ∧ normKGSet k A_fixed = A_fixed ∧
      greedyF (normKOp k) (charEquiv (A_fixed ∩ Set.Iio (2 * a₁))) =
        A_fixed ∩ Set.Iio (2 * a₁) := by
  have hleast_iter : ∀ n : ℕ, IsLeast ((normKGSet k)^[n] A) a₁ := fun n ↦ by
    induction n with
    | zero => simpa using ha₁
    | succ n ih => rw [Function.iterate_succ_apply']; exact isLeast_normKGSet ih
  have ha1_lim : a₁ ∈ normKLimit k A := by
    rw [mem_normKLimit_iff]; exact Eventually.of_forall fun n ↦ (hleast_iter n).1
  refine ⟨{a₁}, normKLimit k A \ {a₁}, ?_, Set.singleton_nonempty a₁, ?_,
    disjoint_sdiff_self_right, normKGSet_singleton k a₁, ?_⟩
  · rw [Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha1_lim]
  · exact ((infinite_normKLimit hA).sdiff (Set.finite_singleton a₁)).nonempty
  · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (pnat_lt_two_mul a₁))]
    exact greedyF_normKOp_singleton k a₁

/-! ### 2. Ultimate Completeness of $\mathcal{F}_k(A_{\infty})$ -/

private lemma normKOp_subset_of_fixed_normKGSet {k : ℕ} {L : Set ℕ+} (hL_inf : L.Infinite)
    (hL_fix : normKGSet k L = L) {x : ℕ+} :
    x ∈ normKOp k (L ∩ Set.Iio x) → x ∈ L := by
  let S : Set ℕ+ := nonStarSet (normKOp k) L
  have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp k) L
  have hnth_L : ∀ b ∈ L, nthPos S b = b := fun b hb ↦ by
    obtain ⟨r, rfl⟩ := (mem_iff_exists_nthPos hL_inf).mp hb
    have h1 := nthPos_nonStarSet_nthPos_normKGSet (k := k) hL_inf r
    rwa [hL_fix] at h1
  have hbx : ∃ b ∈ L, x ≤ b := by
    by_contra! hnot; exact hL_inf ((finite_Iio_pnat x).subset hnot)
  obtain ⟨b, hbL, hxb⟩ := hbx
  have hxS : nthPos S x = x :=
    eq_of_strictMono_id_le_of_le (strictMono_nthPos hSinf) (le_nthPos hSinf) hxb (hnth_L b hbL)
  have hx_mem : x ∈ S := hxS ▸ nthPos_mem hSinf x
  rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty (normKOp_empty k)] at hx_mem
  intro hxJ; by_contra hxL
  exact hx_mem.elim hxL (fun hnot ↦ hnot ⟨hxL, hxJ⟩)

/-- Sharp repaired ultimate completeness criterion: if `A.Infinite` and `(y, w₁)` with `w₁ = 1`
witnesses a small-norm linear relation supported in `normKLimit k A`, then
`greedyF (normKOp k) (charEquiv (normKLimit k A))` is ultimately complete w.r.t. `normKOp k`. -/
theorem ultimatelyComplete_greedyF_normKLimit_of_limit_witness {k : ℕ} {A : Set ℕ+}
    (hA : A.Infinite) {y : ℕ+ →₀ ℤ}
    (hsupp : (y.support : Set ℕ+) ⊆ normKLimit k A) {w₁ : ℤ}
    (hnorm : (∑ b ∈ y.support, (y b) ^ 2) + w₁ ^ 2 ≤ (k : ℤ) - 2)
    (hsum : (∑ b ∈ y.support, y b * (b : ℤ)) + w₁ = 0)
    (hw1 : w₁ = 1) :
    IsUltimatelyComplete (normKOp k) (greedyF (normKOp k) (charEquiv (normKLimit k A))) := by
  let L : Set ℕ+ := normKLimit k A
  have hL_inf : L.Infinite := infinite_normKLimit hA
  have hL_fix : normKGSet k L = L := fixed_normKGSet_normKLimit hA
  let T : Finset ℕ+ := y.support
  have hT_lin : ∑ b ∈ T, y b * (b : ℤ) = -1 := by
    rw [hw1] at hsum
    change (∑ b ∈ T, y b * (b : ℤ)) + 1 = 0 at hsum
    linarith
  have hT_sq : ∑ b ∈ T, (y b) ^ 2 ≤ (k : ℤ) - 3 := by
    rw [hw1] at hnorm
    change (∑ b ∈ T, (y b) ^ 2) + 1 ^ 2 ≤ (k : ℤ) - 2 at hnorm
    linarith
  let M : ℕ := T.sup (fun b ↦ (b : ℕ))
  have hstep : ∀ a ∈ L, M < (a : ℕ) → a + 1 ∈ L := by
    intro a haL haM
    have haT : a ∉ T := fun hm ↦
      not_le_of_gt haM (Finset.le_sup (f := fun b : ℕ+ ↦ (b : ℕ)) hm)
    have ha_supp : a ∉ y.support := haT
    let y' : ℕ+ →₀ ℤ := -y + Finsupp.single a 1
    have hy'_supp : y'.support ⊆ insert a T := fun b hb ↦ by
      rw [Finsupp.mem_support_iff] at hb
      simp only [y', Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
        Finsupp.single_apply, Finset.mem_insert] at hb ⊢
      by_cases hba : a = b
      · exact Or.inl hba.symm
      · simp only [hba, ite_false, add_zero, neg_ne_zero] at hb
        exact Or.inr (Finsupp.mem_support_iff.mpr hb)
    have hy'a : y' a = 1 := by
      simp [y', Finsupp.notMem_support_iff.mp ha_supp]
    have hy'b : ∀ b ∈ T, y' b = -y b := fun b hb ↦ by
      have hba : a ≠ b := fun heq ↦ haT (heq ▸ hb)
      simp [y', hba]
    have hsum_ins : ∀ (f : ℕ+ → ℤ → ℤ), (∀ b, f b 0 = 0) →
        (∑ b ∈ y'.support, f b (y' b)) =
          f a (y' a) + ∑ b ∈ T, f b (y' b) := fun f hf0 ↦ by
      rw [Finset.sum_subset hy'_supp (fun b _ hbn ↦ by rw [Finsupp.notMem_support_iff.mp hbn, hf0])]
      rw [Finset.sum_insert haT]
    refine normKOp_subset_of_fixed_normKGSet hL_inf hL_fix
      (mem_normKOp_iff.mpr ⟨y', -1, fun b hb ↦ ?_, ?_, ?_, by norm_num⟩)
    · rcases Finset.mem_insert.mp (hy'_supp (Finset.mem_coe.mp hb)) with hba | hbT
      · exact ⟨hba ▸ haL, hba ▸ PNat.lt_add_right a 1⟩
      · have hbM := Finset.le_sup (s := T) (f := fun c : ℕ+ ↦ (c : ℕ)) hbT
        have hM_eq : T.sup (fun c : ℕ+ ↦ (c : ℕ)) = M := rfl
        rw [hM_eq] at hbM
        exact ⟨hsupp (Finset.mem_coe.mpr hbT), by change (b : ℕ) < (a : ℕ) + 1; omega⟩
    · rw [hsum_ins (fun _ v ↦ v ^ 2) (fun _ ↦ by norm_num), hy'a,
        Finset.sum_congr rfl fun b hb ↦ by rw [hy'b b hb, neg_sq]]
      linarith
    · rw [hsum_ins (fun b v ↦ v * (b : ℤ)) (fun _ ↦ zero_mul _), hy'a]
      have hT_eq : ∑ b ∈ T, y' b * (b : ℤ) = - ∑ b ∈ T, y b * (b : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b hb ↦ by rw [hy'b b hb, neg_mul]
      rw [hT_eq, hT_lin]; push_cast; ring
  have hex_a0 : ∃ a₀ ∈ L, M < (a₀ : ℕ) := by
    by_contra! hnot
    exact hL_inf ((finite_Iic_pnat ⟨M + 1, Nat.succ_pos M⟩).subset
      fun a ha ↦ (hnot a ha).trans (Nat.le_succ M))
  obtain ⟨a₀, ha0L, ha0M⟩ := hex_a0
  have hge_mem : ∀ m : ℕ, (⟨(a₀ : ℕ) + m, Nat.add_pos_left a₀.2 m⟩ : ℕ+) ∈ L := fun m ↦ by
    induction m with
    | zero => exact ha0L
    | succ m ih =>
      let cur : ℕ+ := ⟨(a₀ : ℕ) + m, Nat.add_pos_left a₀.2 m⟩
      have hnext := hstep cur ih (lt_of_lt_of_le ha0M (Nat.le_add_right _ _))
      exact (PNat.coe_injective rfl :
        (⟨(a₀ : ℕ) + (m + 1), Nat.add_pos_left a₀.2 (m + 1)⟩ : ℕ+) = cur + (1 : ℕ+)) ▸ hnext
  have hLc_fin : Lᶜ.Finite := by
    refine (finite_Iio_pnat a₀).subset fun x hxL ↦ ?_
    by_contra hx_ge; rw [Set.mem_Iio, not_lt] at hx_ge
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hx_ge
    exact hxL ((PNat.coe_injective hm : x = ⟨(a₀ : ℕ) + m, Nat.add_pos_left a₀.2 m⟩) ▸
      hge_mem m)
  rw [isUltimatelyComplete_iff_zeros_finite (coInfiniteOnFinset_normKOp k),
    greedyG_greedyF (normKOp_empty k) (normKOp_mono k) (coInfiniteOnFinset_normKOp k)]
  simpa [Set.compl_def, charEquiv_eq_zero_iff] using hLc_fin

private lemma one_mem_normKGSet_iff (k : ℕ) (B : Set ℕ+) : 1 ∈ normKGSet k B ↔ 1 ∈ B := by
  let S : Set ℕ+ := nonStarSet (normKOp k) B
  have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp k) B
  have h1S : 1 ∈ S := by
    rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty (normKOp_empty k)]
    by_cases h1B : 1 ∈ B
    · exact Or.inl h1B
    · right; rintro ⟨_, h1J⟩
      have hIio : B ∩ Set.Iio 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨_, hy1⟩ ↦
        absurd (Set.mem_Iio.mp hy1) (not_lt_of_ge (one_le_pnat y))
      rw [hIio, normKOp_empty] at h1J; exact h1J
  have hnth1 : nthPos S 1 = 1 := le_antisymm (by
    obtain ⟨r, hr⟩ := (mem_iff_exists_nthPos hSinf).mp h1S
    exact ((nthPos_le_nthPos_iff hSinf).mpr (one_le_pnat r)).trans_eq hr) (one_le_pnat _)
  rw [mem_normKGSet_iff, hnth1]

/-- Conditions `(1)` and `(2)` (`A ∈ normKFamily k` and `insert 1 A ∉ normKFamily (k - 1)`)
imply `1 ∉ A` (`Construction2025.tex`, line 1000). -/
theorem one_notMem_of_mem_normKFamily_not_insert {k : ℕ} {A : Set ℕ+}
    (hAk : A ∈ normKFamily k) (hnot : insert 1 A ∉ normKFamily (k - 1)) : (1 : ℕ+) ∉ A := by
  intro h1
  rw [Set.insert_eq_of_mem h1] at hnot
  exact hnot (normKFamily_antitone (Nat.sub_le k 1) hAk)

/-- If `1 ∉ A`, then `1` never enters the dynamical limit `normKLimit k A`. -/
theorem one_notMem_normKLimit_of_notMem {k : ℕ} {A : Set ℕ+} (h1 : (1 : ℕ+) ∉ A) :
    (1 : ℕ+) ∉ normKLimit k A := by
  have h1_iter : ∀ n : ℕ, 1 ∉ (normKGSet k)^[n] A := fun n ↦ by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [Function.iterate_succ_apply', one_mem_normKGSet_iff]; exact ih
  rw [mem_normKLimit_iff]
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact h1_iter N (hN N le_rfl)

end Papers.arxiv_2306_10895
