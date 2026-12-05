module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Hatami, Kaave Hosseini, Shachar
   Lovett, Anthony Ostuni, "Refuting approaches to the log-rank conjecture for XOR functions",
   arXiv:2312.09400, https://arxiv.org/abs/2312.09400. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09400.FourierSubspace
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic construction of disjoint affine subspaces (Lemma 3.4)

This module formalizes **Lemma 3.4 (`lemma:random-f`)** of `arXiv:2312.09400`: choosing
`2^k` independent random affine subspaces `A_i = V_i + a_i ⊆ 𝔽₂^m` where each `V_i` is spanned
by `2k` independent uniform vectors `v_i^1, …, v_i^{2k} ∈ 𝔽₂^m` and `a_i ∈ 𝔽₂^m` is uniform,
the four structural properties
* (a) `∀ i, dim(V_i) = 2k`,
* (b) `∀ i ≠ j, A_i ∩ A_j = ∅`,
* (c) `∀ i ≠ j, V_i ∩ V_j = {0}`,
* (d) `∀ v ≠ 0, |{i : v ∈ V_i^⊥}| ≤ t`

hold with high probability. For `m = 7k` and `t = 7`, the probability is at least `1 - 2^(-k+2)`
(`prob_goodSubspaceFamily_ge`), yielding existence of a good family for every `k ≥ 3`
(`exists_goodSubspaceFamily`). The parametric probability bound
`prob_goodSubspaceFamily_param_ge` also supports the general ambient dimension in Remark 3.8.

## Main definitions

* `Papers.arxiv_2312_09400.SubspaceSample`: the finite uniform sample space of shifts and
  generators `(a_i, v_i^1, …, v_i^{2k})` for `i : Fin (2 ^ k)`.
* `Papers.arxiv_2312_09400.sampleLin`, `sampleAff`: the subspaces `V_i` and affine subspaces
  `A_i = V_i + a_i`.
* `Papers.arxiv_2312_09400.GoodSubspaceFamily`: the four properties (a)–(d) of Lemma 3.4.

## Main results

* `Papers.arxiv_2312_09400.prob_goodSubspaceFamily_param_ge`: parametric failure-probability
  bound for general `(k, m, t)`.
* `Papers.arxiv_2312_09400.prob_goodSubspaceFamily_ge`: **Lemma 3.4 (`lemma:random-f`)**
  with probability at least `1 - 2 ^ (2 - k)` for `m = 7k, t = 7`.
* `Papers.arxiv_2312_09400.exists_goodSubspaceFamily`: unconditional existence of a good
  subspace family for every `k ≥ 3`.
-/

public section

namespace Papers.arxiv_2312_09400

open Finset Module Cslib.BitString
open scoped BigOperators

/-- Sample space of `2^k` independent tuples `(a_i, (v_i^1, …, v_i^{2k}))` in `𝔽₂^m`. -/
abbrev SubspaceSample (k m : ℕ) :=
  Fin (2 ^ k) → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)

/-- Shift vector `a_i` of the `i`-th random affine subspace. -/
def sampleShift {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k)) : Fin m → ZMod 2 :=
  (ω i).1

/-- Generator family `v_i^1, …, v_i^{2k}` of the `i`-th random linear subspace. -/
def sampleGens {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k)) :
    Fin (2 * k) → Fin m → ZMod 2 :=
  (ω i).2

/-- Linear subspace `V_i = span(v_i^1, …, v_i^{2k}) ⊆ 𝔽₂^m`. -/
def sampleLin {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k)) :
    Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (sampleGens ω i))

/-- Affine subspace `A_i = V_i + a_i ⊆ 𝔽₂^m`. -/
def sampleAff {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k)) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  AffineSubspace.mk' (sampleShift ω i) (sampleLin ω i)

/-- Fourier coefficient of the indicator of `sampleAff ω i` (via Fact 2.1). -/
theorem fourierCoeff_indicator_sampleAff {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k))
    (α : Fin m → ZMod 2) :
    fourierCoeff ((sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ))) α =
      (orthogonal (sampleLin ω i) : Set (Fin m → ZMod 2)).indicator
        (fun β => ((2 : ℝ) ^ (Fintype.card (Fin m) - finrank (ZMod 2) (sampleLin ω i)))⁻¹ *
          chi β (sampleShift ω i)) α := by
  exact fourierCoeff_indicator_affineSubspace (sampleLin ω i) (sampleShift ω i) α

/-- The four properties (a)–(d) of Lemma 3.4 (`lemma:random-f`) with orthogonality threshold `t`. -/
structure GoodSubspaceFamily (k m t : ℕ) (ω : SubspaceSample k m) : Prop where
  /-- (a) Every `V_i` has dimension `2k`. -/
  finrank_eq : ∀ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) = 2 * k
  /-- (b) Distinct affine subspaces `A_i, A_j` are disjoint. -/
  aff_disjoint : ∀ i j : Fin (2 ^ k), i ≠ j →
    Disjoint (sampleAff ω i : Set (Fin m → ZMod 2)) (sampleAff ω j : Set (Fin m → ZMod 2))
  /-- (c) Distinct linear subspaces `V_i, V_j` intersect trivially. -/
  lin_disjoint : ∀ i j : Fin (2 ^ k), i ≠ j → sampleLin ω i ⊓ sampleLin ω j = ⊥
  /-- (d) Every nonzero vector lies in at most `t` orthogonal complements `V_i^⊥`. -/
  ortho_card_le : ∀ v : Fin m → ZMod 2, v ≠ 0 →
    (@Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
      (Classical.decPred _) Finset.univ).card ≤ t

/-! ### Helper equivalences and cardinality bounds -/

private def splitPi {ι α : Type*} [DecidableEq ι] (i : ι) :
    (ι → α) ≃ ({j : ι // j ≠ i} → α) × α where
  toFun f := (fun j => f j.1, f i)
  invFun p j := if h : j = i then p.2 else p.1 ⟨j, h⟩
  left_inv f := funext fun j => by by_cases h : j = i <;> simp [h]
  right_inv p := Prod.ext (funext fun j => by simp [j.2]) (by simp)

private def splitShift {k m : ℕ} (i : Fin (2 ^ k)) :
    SubspaceSample k m ≃
      (({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
        (Fin (2 * k) → Fin m → ZMod 2)) × (Fin m → ZMod 2) where
  toFun ω := ((fun j => ω j.1, (ω i).2), (ω i).1)
  invFun p j := if h : j = i then (p.2, p.1.2) else p.1.1 ⟨j, h⟩
  left_inv ω := funext fun j => by by_cases h : j = i <;> simp [h]
  right_inv p := Prod.ext (Prod.ext (funext fun j => by simp [j.2]) (by simp)) (by simp)

private theorem sampleShift_splitShift_symm_self {k m : ℕ} (i : Fin (2 ^ k))
    (a : ({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin (2 * k) → Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    sampleShift ((splitShift i).symm (a, b)) i = b := by
  simp [sampleShift, splitShift]

private theorem sampleShift_splitShift_symm_ne {k m : ℕ} {i j : Fin (2 ^ k)} (hji : j ≠ i)
    (a : ({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin (2 * k) → Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    sampleShift ((splitShift i).symm (a, b)) j = (a.1 ⟨j, hji⟩).1 := by
  simp [sampleShift, splitShift, hji]

private theorem sampleGens_splitShift_symm_self {k m : ℕ} (i : Fin (2 ^ k))
    (a : ({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin (2 * k) → Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    sampleGens ((splitShift i).symm (a, b)) i = a.2 := by
  simp [sampleGens, splitShift]

private theorem sampleGens_splitShift_symm_ne {k m : ℕ} {i j : Fin (2 ^ k)} (hji : j ≠ i)
    (a : ({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin (2 * k) → Fin m → ZMod 2)) (b : Fin m → ZMod 2) :
    sampleGens ((splitShift i).symm (a, b)) j = (a.1 ⟨j, hji⟩).2 := by
  simp [sampleGens, splitShift, hji]

private def splitGen {k m : ℕ} (i : Fin (2 ^ k)) (r : Fin (2 * k)) :
    SubspaceSample k m ≃
      ((({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
        (Fin m → ZMod 2)) × ({s : Fin (2 * k) // s ≠ r} → Fin m → ZMod 2)) ×
      (Fin m → ZMod 2) :=
  ((splitPi i).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (splitPi r)))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodAssoc _ _ _).symm)

private theorem sampleGens_splitGen_symm_self_self {k m : ℕ} (i : Fin (2 ^ k)) (r : Fin (2 * k))
    (a : (({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin m → ZMod 2)) × ({s : Fin (2 * k) // s ≠ r} → Fin m → ZMod 2))
    (b : Fin m → ZMod 2) :
    sampleGens ((splitGen i r).symm (a, b)) i r = b := by
  simp [sampleGens, splitGen, splitPi]

private theorem sampleGens_splitGen_symm_self_ne {k m : ℕ} (i : Fin (2 ^ k))
    {r s : Fin (2 * k)} (hsr : s ≠ r)
    (a : (({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin m → ZMod 2)) × ({s : Fin (2 * k) // s ≠ r} → Fin m → ZMod 2))
    (b : Fin m → ZMod 2) :
    sampleGens ((splitGen i r).symm (a, b)) i s = a.2 ⟨s, hsr⟩ := by
  simp [sampleGens, splitGen, splitPi, hsr]

private theorem sampleGens_splitGen_symm_ne {k m : ℕ} {i j : Fin (2 ^ k)} (hji : j ≠ i)
    (r : Fin (2 * k))
    (a : (({j : Fin (2 ^ k) // j ≠ i} → (Fin m → ZMod 2) × (Fin (2 * k) → Fin m → ZMod 2)) ×
      (Fin m → ZMod 2)) × ({s : Fin (2 * k) // s ≠ r} → Fin m → ZMod 2))
    (b : Fin m → ZMod 2) :
    sampleGens ((splitGen i r).symm (a, b)) j = (a.1.1 ⟨j, hji⟩).2 := by
  simp [sampleGens, splitGen, splitPi, hji]

private theorem finrank_span_image_finset_le {m : ℕ} {α : Type*} (s : Finset α)
    (g : α → Fin m → ZMod 2) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (s : Set α))) ≤ s.card := by
  classical
  have h1 := finrank_span_le_card (R := ZMod 2) (s := g '' (s : Set α))
  have h2 : (g '' (s : Set α)).toFinset = s.image g := by
    ext x
    simp
  rw [h2] at h1
  exact h1.trans Finset.card_image_le

private theorem finrank_sampleLin_le {k m : ℕ} (ω : SubspaceSample k m) (i : Fin (2 ^ k)) :
    finrank (ZMod 2) (sampleLin ω i) ≤ 2 * k := by
  have hrange : Set.range (sampleGens ω i) =
      (sampleGens ω i) '' ((Finset.univ : Finset (Fin (2 * k))) : Set (Fin (2 * k))) := by
    ext x
    simp
  rw [sampleLin, hrange]
  simpa using finrank_span_image_finset_le Finset.univ (sampleGens ω i)

private theorem uniformProb_mem_translate_submodule {m : ℕ}
    (U : Submodule (ZMod 2) (Fin m → ZMod 2)) (c : Fin m → ZMod 2) :
    uniformProb (Finset.univ : Finset (Fin m → ZMod 2)) (fun x => x + c ∈ U) =
      (2 : ℝ) ^ finrank (ZMod 2) U / (2 : ℝ) ^ m := by
  classical
  rw [uniformProb_eq_div, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard : (Finset.univ.filter fun x : Fin m → ZMod 2 => x + c ∈ U).card =
      (submoduleFinset U).card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact mem_submoduleFinset.mpr hx
    · intro x₁ _ x₂ _ h
      have h' := congrArg (· + c) h
      simpa only [add_add_cancel_right_zmod2] using h'
    · intro y hy
      rw [mem_submoduleFinset] at hy
      refine ⟨y + c, ?_, add_add_cancel_right_zmod2 y c⟩
      simp [hy]
  rw [hcard, card_submoduleFinset]
  norm_cast

private theorem uniformProb_mem_translate_submodule_le {m : ℕ}
    (U : Submodule (ZMod 2) (Fin m → ZMod 2)) (c : Fin m → ZMod 2) {d : ℕ}
    (hd : finrank (ZMod 2) U ≤ d) :
    uniformProb (Finset.univ : Finset (Fin m → ZMod 2)) (fun x => x + c ∈ U) ≤
      (2 : ℝ) ^ d / (2 : ℝ) ^ m := by
  rw [uniformProb_mem_translate_submodule]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hd

/-! ### Part (a): Linear independence of generators -/

private theorem not_linearIndependent_imp_exists_mem_span_lt {m d : ℕ}
    {g : Fin d → Fin m → ZMod 2} (h : ¬ LinearIndependent (ZMod 2) g) :
    ∃ r : Fin d, g r ∈ Submodule.span (ZMod 2) (g '' {j : Fin d | j < r}) := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c, hsum, i₀, hi₀⟩ := h
  let S : Finset (Fin d) := Finset.univ.filter fun j => c j ≠ 0
  have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let r : Fin d := S.max' hSne
  have hrS : r ∈ S := Finset.max'_mem S hSne
  have hcr_ne : c r ≠ 0 := (Finset.mem_filter.mp hrS).2
  have hcr : c r = 1 := by
    rcases zmod2_eq_zero_or_one (c r) with h0 | h1
    · exact absurd h0 hcr_ne
    · exact h1
  have hzero_gt : ∀ j : Fin d, r < j → c j = 0 := by
    intro j hj
    by_contra hcj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
    exact (not_le.mpr hj) (Finset.le_max' S j hjS)
  have hsum_split : g r + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j = 0 := by
    rw [← hsum]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j => c j • g j) (Finset.mem_univ r)).symm
    rw [hsplit, hcr, one_smul]
    congr 1
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hjnot => ?_)
    · rw [Finset.mem_filter] at hj
      exact Finset.mem_erase.mpr ⟨ne_of_lt hj.2, Finset.mem_univ _⟩
    · rw [Finset.mem_erase] at hj
      rw [Finset.mem_filter] at hjnot
      have hgt : r < j := lt_of_le_of_ne (not_lt.mp fun hlt => hjnot ⟨Finset.mem_univ _, hlt⟩)
        hj.1.symm
      rw [hzero_gt j hgt, zero_smul]
  have hgr_eq : g r = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j := by
    calc g r = g r + (∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j :=
          (add_add_cancel_right_zmod2 _ _).symm
      _ = 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j := by
          rw [hsum_split]
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < r), c j • g j := zero_add _
  refine ⟨r, ?_⟩
  rw [hgr_eq]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ (c j) ?_
  rw [Finset.mem_filter] at hj
  exact Submodule.subset_span ⟨j, hj.2, rfl⟩

/-- Part (a) of Lemma 3.4: probability that some `V_i` has dimension `≠ 2k` is at most
`2^(3k) / 2^m`. -/
theorem prob_bad_dim_le (k m : ℕ) :
    uniformProb (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => ∃ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) ≠ 2 * k) ≤
      (2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ m := by
  classical
  have hmono :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) ≠ 2 * k) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin (2 ^ k))),
          ∃ r ∈ (Finset.univ : Finset (Fin (2 * k))),
            sampleGens ω i r ∈
              Submodule.span (ZMod 2) (sampleGens ω i '' {j : Fin (2 * k) | j < r})) := by
    refine uniformProb_mono fun ω _ ⟨i, hi⟩ => ?_
    have hnotli : ¬ LinearIndependent (ZMod 2) (sampleGens ω i) := fun hli => by
      apply hi
      rw [sampleLin, finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨r, hr⟩ := not_linearIndependent_imp_exists_mem_span_lt hnotli
    exact ⟨i, Finset.mem_univ _, r, Finset.mem_univ _, hr⟩
  have hsingle (i : Fin (2 ^ k)) (r : Fin (2 * k)) :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => sampleGens ω i r ∈
          Submodule.span (ZMod 2) (sampleGens ω i '' {j : Fin (2 * k) | j < r})) ≤
        (2 : ℝ) ^ (r : ℕ) / (2 : ℝ) ^ m := by
    refine uniformProb_le_of_equiv_prod (splitGen i r) _ (by positivity) fun a => ?_
    let sLT : Finset (Fin (2 * k)) := Finset.univ.filter fun j => j < r
    let fixedG : Fin (2 * k) → Fin m → ZMod 2 := fun j =>
      if h : j = r then 0 else a.2 ⟨j, h⟩
    let U : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      Submodule.span (ZMod 2) (fixedG '' (sLT : Set (Fin (2 * k))))
    have hdimU : finrank (ZMod 2) U ≤ (r : ℕ) := by
      have hcard_lt : sLT.card = (r : ℕ) := by
        have hbij : sLT.card = (Finset.range (r : ℕ)).card := by
          refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact Finset.mem_range.mpr hj.2
          · intro j₁ _ j₂ _ h
            exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, lt_trans hn r.isLt⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        simpa using hbij
      exact (finrank_span_image_finset_le sLT fixedG).trans_eq hcard_lt
    have hpred : (fun b : Fin m → ZMod 2 =>
        sampleGens ((splitGen i r).symm (a, b)) i r ∈
          Submodule.span (ZMod 2)
            (sampleGens ((splitGen i r).symm (a, b)) i '' {j : Fin (2 * k) | j < r})) =
        fun b => b + 0 ∈ U := by
      funext b
      rw [sampleGens_splitGen_symm_self_self, add_zero]
      congr 2
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, sLT, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hjr, rfl⟩
        refine ⟨j, hjr, ?_⟩
        rw [sampleGens_splitGen_symm_self_ne i (ne_of_lt hjr)]
        simp [fixedG, ne_of_lt hjr]
      · rintro ⟨j, hjr, rfl⟩
        refine ⟨j, hjr, ?_⟩
        rw [sampleGens_splitGen_symm_self_ne i (ne_of_lt hjr)]
        simp [fixedG, ne_of_lt hjr]
    rw [hpred]
    exact uniformProb_mem_translate_submodule_le U 0 hdimU
  have hsum_r (i : Fin (2 ^ k)) :
      (∑ r : Fin (2 * k), (2 : ℝ) ^ (r : ℕ) / (2 : ℝ) ^ m) ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hgeom : ∀ n : ℕ, (∑ r ∈ Finset.range n, (2 : ℝ) ^ r) = (2 : ℝ) ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hfin : (∑ r : Fin (2 * k), (2 : ℝ) ^ (r : ℕ)) =
        ∑ r ∈ Finset.range (2 * k), (2 : ℝ) ^ r := Fin.sum_univ_eq_sum_range _ _
    rw [hfin, hgeom]
    linarith
  calc uniformProb Finset.univ
        (fun ω => ∃ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) ≠ 2 * k)
      ≤ ∑ i : Fin (2 ^ k),
          uniformProb Finset.univ (fun ω => ∃ r ∈ (Finset.univ : Finset (Fin (2 * k))),
            sampleGens ω i r ∈
              Submodule.span (ZMod 2) (sampleGens ω i '' {j : Fin (2 * k) | j < r})) :=
        hmono.trans (uniformProb_exists_le_sum _ _ _)
    _ ≤ ∑ i : Fin (2 ^ k), ∑ r : Fin (2 * k),
          uniformProb Finset.univ (fun ω => sampleGens ω i r ∈
            Submodule.span (ZMod 2) (sampleGens ω i '' {j : Fin (2 * k) | j < r})) :=
        Finset.sum_le_sum fun i _ => uniformProb_exists_le_sum _ _ _
    _ ≤ ∑ i : Fin (2 ^ k), ∑ r : Fin (2 * k), (2 : ℝ) ^ (r : ℕ) / (2 : ℝ) ^ m :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => hsingle i r
    _ ≤ ∑ _i : Fin (2 ^ k), (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m :=
        Finset.sum_le_sum fun i _ => hsum_r i
    _ = (2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_div_assoc', ← pow_add, show k + 2 * k = 3 * k by omega]

/-! ### Part (b): Disjointness of affine subspaces -/

/-- Part (b) of Lemma 3.4: probability that some distinct `A_i, A_j` intersect is at most
`2^(6k) / 2^m`. -/
theorem prob_bad_aff_le (k m : ℕ) :
    uniformProb (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧
        ¬ Disjoint (sampleAff ω i : Set (Fin m → ZMod 2))
            (sampleAff ω j : Set (Fin m → ZMod 2))) ≤
      (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m := by
  classical
  let pairs : Finset (Fin (2 ^ k) × Fin (2 ^ k)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  have hmono :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧
          ¬ Disjoint (sampleAff ω i : Set (Fin m → ZMod 2))
              (sampleAff ω j : Set (Fin m → ZMod 2))) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ p ∈ pairs,
          ¬ Disjoint (sampleAff ω p.1 : Set (Fin m → ZMod 2))
              (sampleAff ω p.2 : Set (Fin m → ZMod 2))) := by
    refine uniformProb_mono fun ω _ ⟨i, j, hij, hnd⟩ => ?_
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hnd⟩
  have hpair (i j : Fin (2 ^ k)) (hij : i ≠ j) :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ¬ Disjoint (sampleAff ω i : Set (Fin m → ZMod 2))
            (sampleAff ω j : Set (Fin m → ZMod 2))) ≤
        (2 : ℝ) ^ (4 * k) / (2 : ℝ) ^ m := by
    refine uniformProb_le_of_equiv_prod (splitShift i) _ (by positivity) fun a => ?_
    let Vi : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range a.2)
    let Vj : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (a.1 ⟨j, hij.symm⟩).2)
    let aj : Fin m → ZMod 2 := (a.1 ⟨j, hij.symm⟩).1
    have hdim_sup : finrank (ZMod 2) ↥(Vi ⊔ Vj) ≤ 4 * k := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq Vi Vj
      have hVi : finrank (ZMod 2) Vi ≤ 2 * k := by
        have hrange : Set.range a.2 =
            a.2 '' ((Finset.univ : Finset (Fin (2 * k))) : Set (Fin (2 * k))) := by
          ext x; simp
        rw [show Vi = Submodule.span (ZMod 2) (Set.range a.2) from rfl, hrange]
        simpa using finrank_span_image_finset_le Finset.univ a.2
      have hVj : finrank (ZMod 2) Vj ≤ 2 * k := by
        have hrange : Set.range (a.1 ⟨j, hij.symm⟩).2 =
            (a.1 ⟨j, hij.symm⟩).2 ''
              ((Finset.univ : Finset (Fin (2 * k))) : Set (Fin (2 * k))) := by
          ext x; simp
        rw [show Vj = Submodule.span (ZMod 2) (Set.range (a.1 ⟨j, hij.symm⟩).2) from rfl, hrange]
        simpa using finrank_span_image_finset_le Finset.univ (a.1 ⟨j, hij.symm⟩).2
      omega
    have hsub : ∀ b : Fin m → ZMod 2,
        ¬ Disjoint (sampleAff ((splitShift i).symm (a, b)) i : Set (Fin m → ZMod 2))
            (sampleAff ((splitShift i).symm (a, b)) j : Set (Fin m → ZMod 2)) →
          b + aj ∈ Vi ⊔ Vj := by
      intro b hnd
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨x, hxi, hxj⟩ := hnd
      change x ∈ AffineSubspace.mk' _ _ at hxi hxj
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2, sampleShift_splitShift_symm_self,
        sampleLin, sampleGens_splitShift_symm_self] at hxi
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2,
        sampleShift_splitShift_symm_ne hij.symm,
        sampleLin, sampleGens_splitShift_symm_ne hij.symm] at hxj
      have hrew : b + aj = (x + b) + (x + aj) := by
        calc b + aj = (x + x) + (b + aj) := by rw [add_self_zmod2, zero_add]
          _ = (x + b) + (x + aj) := by abel
      rw [hrew]
      exact Submodule.add_mem_sup hxi hxj
    exact (uniformProb_mono fun b _ hb => hsub b hb).trans
      (uniformProb_mem_translate_submodule_le (Vi ⊔ Vj) aj hdim_sup)
  have hpairs_card : (pairs.card : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    have hle : pairs.card ≤ Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) = 2 ^ (2 * k) := by
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]
    exact_mod_cast hle.trans_eq hcard
  calc uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧
          ¬ Disjoint (sampleAff ω i : Set (Fin m → ZMod 2))
              (sampleAff ω j : Set (Fin m → ZMod 2)))
      ≤ ∑ p ∈ pairs,
          uniformProb (Finset.univ : Finset (SubspaceSample k m)) (fun ω =>
            ¬ Disjoint (sampleAff ω p.1 : Set (Fin m → ZMod 2))
                (sampleAff ω p.2 : Set (Fin m → ZMod 2))) :=
        hmono.trans (uniformProb_exists_le_sum _ _ _)
    _ ≤ ∑ _p ∈ pairs, (2 : ℝ) ^ (4 * k) / (2 : ℝ) ^ m :=
        Finset.sum_le_sum fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = (pairs.card : ℝ) * ((2 : ℝ) ^ (4 * k) / (2 : ℝ) ^ m) := by simp
    _ ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (4 * k) / (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hpairs_card (by positivity)
    _ = (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m := by
        rw [mul_div_assoc', ← pow_add, show 2 * k + 4 * k = 6 * k by omega]

/-! ### Part (c): Trivial intersection of linear subspaces -/

/-- Part (c) of Lemma 3.4: probability that some distinct `V_i, V_j` have nonzero intersection is
at most `2^(6k) / 2^m`. -/
theorem prob_bad_lin_le (k m : ℕ) :
    uniformProb (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧ sampleLin ω i ⊓ sampleLin ω j ≠ ⊥) ≤
      (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m := by
  classical
  let pairs : Finset (Fin (2 ^ k) × Fin (2 ^ k)) :=
    Finset.univ.filter fun p => p.1 ≠ p.2
  let nonzeros : Finset (Fin (2 * k) → ZMod 2) :=
    Finset.univ.filter fun c => c ≠ 0
  have hmono :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧ sampleLin ω i ⊓ sampleLin ω j ≠ ⊥) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ p ∈ pairs, ∃ c ∈ nonzeros,
          (∑ r : Fin (2 * k), c r • sampleGens ω p.2 r) ∈ sampleLin ω p.1) := by
    refine uniformProb_mono fun ω _ ⟨i, j, hij, hne⟩ => ?_
    have hex : ∃ w ∈ sampleLin ω i ⊓ sampleLin ω j, w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      rw [eq_bot_iff]
      intro w hw
      exact (Submodule.mem_bot (ZMod 2)).mpr (hall w hw)
    obtain ⟨w, ⟨hwi, hwj⟩, hw0⟩ := hex
    change w ∈ sampleLin ω i at hwi
    change w ∈ sampleLin ω j at hwj
    rw [sampleLin, Submodule.mem_span_range_iff_exists_fun] at hwj
    obtain ⟨c, hc⟩ := hwj
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hw0
      simpa using hc.symm
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, hc ▸ hwi⟩
  have hterm (i j : Fin (2 ^ k)) (hij : i ≠ j) (c : Fin (2 * k) → ZMod 2) (hc : c ≠ 0) :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => (∑ r : Fin (2 * k), c r • sampleGens ω j r) ∈ sampleLin ω i) ≤
        (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m := by
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (2 * k), c r₀ ≠ 0 := Function.ne_iff.mp hc
    have hcr₀ : c r₀ = 1 := by
      rcases zmod2_eq_zero_or_one (c r₀) with h0 | h1
      · exact absurd h0 hr₀
      · exact h1
    refine uniformProb_le_of_equiv_prod (splitGen j r₀) _ (by positivity) fun a => ?_
    let Vi : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (a.1.1 ⟨i, hij⟩).2)
    have hdimVi : finrank (ZMod 2) Vi ≤ 2 * k := by
      have hrange : Set.range (a.1.1 ⟨i, hij⟩).2 =
          (a.1.1 ⟨i, hij⟩).2 ''
            ((Finset.univ : Finset (Fin (2 * k))) : Set (Fin (2 * k))) := by
        ext x; simp
      rw [show Vi = Submodule.span (ZMod 2) (Set.range (a.1.1 ⟨i, hij⟩).2) from rfl, hrange]
      simpa using finrank_span_image_finset_le Finset.univ (a.1.1 ⟨i, hij⟩).2
    let rest : Fin m → ZMod 2 :=
      ∑ r ∈ Finset.univ.erase r₀, c r • (if h : r = r₀ then 0 else a.2 ⟨r, h⟩)
    have hpred : (fun b : Fin m → ZMod 2 =>
        (∑ r : Fin (2 * k), c r • sampleGens ((splitGen j r₀).symm (a, b)) j r) ∈
          sampleLin ((splitGen j r₀).symm (a, b)) i) =
        fun b => b + rest ∈ Vi := by
      funext b
      have hlin : sampleLin ((splitGen j r₀).symm (a, b)) i = Vi := by
        rw [sampleLin, sampleGens_splitGen_symm_ne hij r₀]
      rw [hlin]
      have hsum : (∑ r : Fin (2 * k), c r • sampleGens ((splitGen j r₀).symm (a, b)) j r) =
          b + rest := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
          sampleGens_splitGen_symm_self_self, hcr₀, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrr₀ : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        rw [sampleGens_splitGen_symm_self_ne j hrr₀]
        simp [hrr₀]
      rw [hsum]
    rw [hpred]
    exact uniformProb_mem_translate_submodule_le Vi rest hdimVi
  have hpairs_card : (pairs.card : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    have hle : pairs.card ≤ Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) = 2 ^ (2 * k) := by
      rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, two_mul]
    exact_mod_cast hle.trans_eq hcard
  have hnonzeros_card : (nonzeros.card : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    have hle : nonzeros.card ≤ Fintype.card (Fin (2 * k) → ZMod 2) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast hle.trans_eq hcard
  calc uniformProb Finset.univ
        (fun ω => ∃ i j : Fin (2 ^ k), i ≠ j ∧ sampleLin ω i ⊓ sampleLin ω j ≠ ⊥)
      ≤ ∑ p ∈ pairs, uniformProb Finset.univ (fun ω => ∃ c ∈ nonzeros,
          (∑ r : Fin (2 * k), c r • sampleGens ω p.2 r) ∈ sampleLin ω p.1) :=
        hmono.trans (uniformProb_exists_le_sum _ _ _)
    _ ≤ ∑ p ∈ pairs, ∑ c ∈ nonzeros,
          uniformProb Finset.univ (fun ω =>
            (∑ r : Fin (2 * k), c r • sampleGens ω p.2 r) ∈ sampleLin ω p.1) :=
        Finset.sum_le_sum fun p _ => uniformProb_exists_le_sum _ _ _
    _ ≤ ∑ _p ∈ pairs, ∑ _c ∈ nonzeros, (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun c hc =>
          hterm p.1 p.2 (Finset.mem_filter.mp hp).2 c (Finset.mem_filter.mp hc).2
    _ = (pairs.card : ℝ) * ((nonzeros.card : ℝ) * ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ m)) := by
        refine mul_le_mul hpairs_card ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hnonzeros_card (by positivity)
    _ = (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m := by
        rw [mul_div_assoc', mul_div_assoc', ← pow_add, ← pow_add,
          show 2 * k + (2 * k + 2 * k) = 6 * k by omega]

/-! ### Part (d): Orthogonality multiplicity bound -/

private theorem card_dotProduct_eq_zero_zmod2 {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    (Finset.univ.filter fun u : Fin m → ZMod 2 => u ⬝ᵥ v = 0).card * 2 = 2 ^ m := by
  classical
  let w : Fin m → Bool := (toZModSpace (Fin m)).symm v
  have hw : w ≠ 0 := by
    intro h
    apply hv
    exact ((LinearEquiv.apply_symm_apply (toZModSpace (Fin m)) v).symm.trans
      (congrArg (toZModSpace (Fin m)) h)).trans (map_zero (toZModSpace (Fin m)))
  have hbool := card_dotProduct_eq_false hw
  have hcard_eq : (Finset.univ.filter fun u : Fin m → ZMod 2 => u ⬝ᵥ v = 0).card =
      (Finset.univ.filter fun x : Fin m → Bool => x ⬝ᵥ w = false).card := by
    refine Finset.card_bij (fun u _ => (toZModSpace (Fin m)).symm u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hdot := toZModSpace_dotProduct ((toZModSpace (Fin m)).symm u) w
      simp only [w, LinearEquiv.apply_symm_apply, hu] at hdot
      exact bitEquiv.symm.injective (by rw [← hdot, bitEquiv_symm_false])
    · intro u₁ _ u₂ _ h
      exact (toZModSpace (Fin m)).symm.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨toZModSpace (Fin m) x, ?_, LinearEquiv.symm_apply_apply _ x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdot := toZModSpace_dotProduct x w
      simp only [w, LinearEquiv.apply_symm_apply, hx, bitEquiv_symm_false] at hdot
      exact hdot
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact hv (Subsingleton.elim _ _)
  rw [hcard_eq, hbool, ← pow_succ, Nat.sub_add_cancel hm]

private theorem choose_le_pow_self (n s : ℕ) : n.choose s ≤ n ^ s := by
  have h1 : n.descFactorial s = s.factorial * n.choose s :=
    Nat.descFactorial_eq_factorial_mul_choose n s
  have h2 : n.descFactorial s ≤ n ^ s := Nat.descFactorial_le_pow n s
  have h3 : 1 ≤ s.factorial := Nat.factorial_pos s
  calc n.choose s = 1 * n.choose s := (one_mul _).symm
    _ ≤ s.factorial * n.choose s := Nat.mul_le_mul_right _ h3
    _ = n.descFactorial s := h1.symm
    _ ≤ n ^ s := h2

private def splitSubsetGens {k m : ℕ} (T : Finset (Fin (2 ^ k))) :
    SubspaceSample k m ≃
      ((Fin (2 ^ k) → Fin m → ZMod 2) ×
        ({i : Fin (2 ^ k) // i ∉ T} → Fin (2 * k) → Fin m → ZMod 2)) ×
      ({i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k) → Fin m → ZMod 2) where
  toFun ω :=
    ((fun i => (ω i).1, fun i => (ω i.1).2), fun p => (ω p.1.1).2 p.2)
  invFun q i :=
    (q.1.1 i, fun r => if h : i ∈ T then q.2 (⟨i, h⟩, r) else q.1.2 ⟨i, h⟩ r)
  left_inv ω := funext fun i => Prod.ext rfl (funext fun r => by by_cases h : i ∈ T <;> simp [h])
  right_inv q := by
    refine Prod.ext (Prod.ext rfl (funext fun i => funext fun r => by simp [i.2]))
      (funext fun p => by simp [p.1.2])

/-- Part (d) of Lemma 3.4: probability that some nonzero `v ∈ 𝔽₂^m` lies in at least `s`
orthogonal complements `V_i^⊥` is at most `2^m / 2^(s*k)`. -/
theorem prob_bad_ortho_le (k m s : ℕ) :
    uniformProb (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => ∃ v : Fin m → ZMod 2, v ≠ 0 ∧
        s ≤ (@Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
          (Classical.decPred _) Finset.univ).card) ≤
      (2 : ℝ) ^ m / (2 : ℝ) ^ (s * k) := by
  classical
  let nonzeros : Finset (Fin m → ZMod 2) := Finset.univ.filter fun v => v ≠ 0
  let subsets : Finset (Finset (Fin (2 ^ k))) := Finset.univ.powersetCard s
  have hmono :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ v : Fin m → ZMod 2, v ≠ 0 ∧
          s ≤ (@Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
            (Classical.decPred _) Finset.univ).card) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∃ v ∈ nonzeros, ∃ T ∈ subsets,
          ∀ i ∈ T, v ∈ orthogonal (sampleLin ω i)) := by
    refine uniformProb_mono fun ω _ ⟨v, hv, hcard⟩ => ?_
    let S := @Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
      (Classical.decPred _) Finset.univ
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, fun i hiT => ?_⟩
    have hiS := hTS hiT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    exact hiS
  have hterm (v : Fin m → ZMod 2) (hv : v ≠ 0) (T : Finset (Fin (2 ^ k))) (hT : T.card = s) :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ∀ i ∈ T, v ∈ orthogonal (sampleLin ω i)) ≤
        ((2 : ℝ) ^ (2 * s * k))⁻¹ := by
    refine uniformProb_le_of_equiv_prod (splitSubsetGens T) _ (by positivity) fun a => ?_
    have hpred : (fun b : {i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k) → Fin m → ZMod 2 =>
        ∀ i ∈ T, v ∈ orthogonal (sampleLin ((splitSubsetGens T).symm (a, b)) i)) =
        fun b => ∀ p : {i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k), b p ⬝ᵥ v = 0 := by
      funext b
      apply propext
      constructor
      · intro h ⟨⟨i, hiT⟩, r⟩
        have hvi := h i hiT
        rw [mem_orthogonal] at hvi
        have hmem : b (⟨i, hiT⟩, r) ∈ sampleLin ((splitSubsetGens T).symm (a, b)) i := by
          rw [sampleLin]
          refine Submodule.subset_span ⟨r, ?_⟩
          simp [sampleGens, splitSubsetGens, hiT]
        exact hvi _ hmem
      · intro h i hiT
        rw [mem_orthogonal]
        intro x hx
        rw [sampleLin] at hx
        refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz => by
          rw [add_dotProduct, hy, hz, add_zero]) (fun c y _ hy => by
          rw [smul_dotProduct, hy, smul_zero]) hx
        rintro _ ⟨r, rfl⟩
        have hgen : sampleGens ((splitSubsetGens T).symm (a, b)) i r = b (⟨i, hiT⟩, r) := by
          simp [sampleGens, splitSubsetGens, hiT]
        rw [hgen]
        exact h (⟨i, hiT⟩, r)
    rw [hpred, uniformProb_eq_div, Finset.card_univ]
    let H : Finset (Fin m → ZMod 2) := Finset.univ.filter fun u => u ⬝ᵥ v = 0
    have hfilt : (Finset.univ.filter fun b :
          {i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k) → Fin m → ZMod 2 =>
          ∀ p, b p ⬝ᵥ v = 0) = Fintype.piFinset (fun _ => H) := by
      ext b
      simp [Fintype.mem_piFinset, H]
    have hpi : (Fintype.piFinset (fun _ : {i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k) => H)).card =
        H.card ^ Fintype.card ({i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k)) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
    rw [hfilt, hpi, Fintype.card_fun]
    have hidx : Fintype.card ({i : Fin (2 ^ k) // i ∈ T} × Fin (2 * k)) = 2 * s * k := by
      rw [Fintype.card_prod, Fintype.card_coe, hT, Fintype.card_fin]
      ring
    rw [hidx]
    have hH : (H.card : ℝ) = (2 : ℝ) ^ m / 2 := by
      have h2 := card_dotProduct_eq_zero_zmod2 hv
      have h2r : (H.card : ℝ) * 2 = (2 : ℝ) ^ m := by exact_mod_cast h2
      linarith
    have hden : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      norm_cast
    rw [Nat.cast_pow, Nat.cast_pow, hH, hden, ← div_pow]
    have hdiv : (2 : ℝ) ^ m / 2 / (2 : ℝ) ^ m = (2 : ℝ)⁻¹ := by
      field_simp
    rw [hdiv, inv_pow]
  have hsub_card : (subsets.card : ℝ) ≤ (2 : ℝ) ^ (s * k) := by
    have h1 : subsets.card = (2 ^ k).choose s := by
      simp [subsets]
    have h2 : (2 ^ k).choose s ≤ (2 ^ k) ^ s := choose_le_pow_self (2 ^ k) s
    rw [← pow_mul, mul_comm] at h2
    exact_mod_cast h1 ▸ h2
  have hnz_card : (nonzeros.card : ℝ) ≤ (2 : ℝ) ^ m := by
    have h1 : nonzeros.card ≤ Fintype.card (Fin m → ZMod 2) := Finset.card_le_univ _
    have h2 : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact_mod_cast h1.trans_eq h2
  calc uniformProb Finset.univ
        (fun ω => ∃ v : Fin m → ZMod 2, v ≠ 0 ∧
          s ≤ (@Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
            (Classical.decPred _) Finset.univ).card)
      ≤ ∑ v ∈ nonzeros, uniformProb Finset.univ (fun ω => ∃ T ∈ subsets,
          ∀ i ∈ T, v ∈ orthogonal (sampleLin ω i)) :=
        hmono.trans (uniformProb_exists_le_sum _ _ _)
    _ ≤ ∑ v ∈ nonzeros, ∑ T ∈ subsets,
          uniformProb Finset.univ (fun ω => ∀ i ∈ T, v ∈ orthogonal (sampleLin ω i)) :=
        Finset.sum_le_sum fun v _ => uniformProb_exists_le_sum _ _ _
    _ ≤ ∑ _v ∈ nonzeros, ∑ _T ∈ subsets, ((2 : ℝ) ^ (2 * s * k))⁻¹ :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun T hT =>
          hterm v (Finset.mem_filter.mp hv).2 T (Finset.mem_powersetCard.mp hT).2
    _ = (nonzeros.card : ℝ) * ((subsets.card : ℝ) * ((2 : ℝ) ^ (2 * s * k))⁻¹) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ (s * k) * ((2 : ℝ) ^ (2 * s * k))⁻¹) := by
        refine mul_le_mul hnz_card ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hsub_card (by positivity)
    _ = (2 : ℝ) ^ m / (2 : ℝ) ^ (s * k) := by
        have h2sk : (2 : ℝ) ^ (2 * s * k) = (2 : ℝ) ^ (s * k) * (2 : ℝ) ^ (s * k) := by
          rw [← pow_add, show s * k + s * k = 2 * s * k by ring]
        rw [h2sk]
        field_simp

/-! ### Combining (a)–(d): Lemma 3.4 and existence for `k ≥ 3` -/

/-- Parametric union bound for `GoodSubspaceFamily k m t`. -/
theorem prob_goodSubspaceFamily_param_ge (k m t : ℕ) :
    1 - ((2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ m + (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m + (2 : ℝ) ^ m / (2 : ℝ) ^ ((t + 1) * k)) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k m)) (GoodSubspaceFamily k m t) := by
  have hne : (Finset.univ : Finset (SubspaceSample k m)).Nonempty :=
    ⟨fun _ => (0, fun _ => 0), Finset.mem_univ _⟩
  have hcomp := uniformProb_not hne (GoodSubspaceFamily k m t)
  have hbad :
      uniformProb (Finset.univ : Finset (SubspaceSample k m))
        (fun ω => ¬ GoodSubspaceFamily k m t ω) ≤
      (2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ m + (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m +
        (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m + (2 : ℝ) ^ m / (2 : ℝ) ^ ((t + 1) * k) := by
    let Ea (ω : SubspaceSample k m) : Prop :=
      ∃ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) ≠ 2 * k
    let Eb (ω : SubspaceSample k m) : Prop :=
      ∃ i j : Fin (2 ^ k), i ≠ j ∧
        ¬ Disjoint (sampleAff ω i : Set (Fin m → ZMod 2))
            (sampleAff ω j : Set (Fin m → ZMod 2))
    let Ec (ω : SubspaceSample k m) : Prop :=
      ∃ i j : Fin (2 ^ k), i ≠ j ∧ sampleLin ω i ⊓ sampleLin ω j ≠ ⊥
    let Ed (ω : SubspaceSample k m) : Prop :=
      ∃ v : Fin m → ZMod 2, v ≠ 0 ∧
        t + 1 ≤ (@Finset.filter _ (fun i : Fin (2 ^ k) => v ∈ orthogonal (sampleLin ω i))
          (Classical.decPred _) Finset.univ).card
    have himp : ∀ ω ∈ (Finset.univ : Finset (SubspaceSample k m)),
        ¬ GoodSubspaceFamily k m t ω → ((Ea ω ∨ Eb ω) ∨ Ec ω) ∨ Ed ω := by
      intro ω _ hng
      by_contra hnone
      push Not at hnone
      obtain ⟨⟨⟨hna, hnb⟩, hnc⟩, hnd⟩ := hnone
      apply hng
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; by_contra h; exact hna ⟨i, h⟩
      · intro i j hij; by_contra h; exact hnb ⟨i, j, hij, h⟩
      · intro i j hij; by_contra h; exact hnc ⟨i, j, hij, h⟩
      · intro v hv
        by_contra h
        exact hnd ⟨v, hv, by omega⟩
    have h1 := uniformProb_mono himp
    have h2 := uniformProb_or_le (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => (Ea ω ∨ Eb ω) ∨ Ec ω) Ed
    have h3 := uniformProb_or_le (Finset.univ : Finset (SubspaceSample k m))
      (fun ω => Ea ω ∨ Eb ω) Ec
    have h4 := uniformProb_or_le (Finset.univ : Finset (SubspaceSample k m)) Ea Eb
    have ha := prob_bad_dim_le k m
    have hb := prob_bad_aff_le k m
    have hc := prob_bad_lin_le k m
    have hd := prob_bad_ortho_le k m (t + 1)
    linarith
  linarith

/-- **Lemma 3.4 (`lemma:random-f`)**: choosing `2^k` independent uniform affine subspaces
`A_i = V_i + a_i ⊆ 𝔽₂^{7k}` via `2k` uniform generators each, all four properties (a)–(d)
with orthogonality bound `7` hold with probability at least `1 - 2^(-k+2)`. -/
theorem prob_goodSubspaceFamily_ge (k : ℕ) :
    1 - (2 : ℝ) ^ (-(k : ℤ) + 2) ≤
      uniformProb (Finset.univ : Finset (SubspaceSample k (7 * k)))
        (GoodSubspaceFamily k (7 * k) 7) := by
  have hparam := prob_goodSubspaceFamily_param_ge k (7 * k) 7
  have h3k : (2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ (7 * k) ≤ ((2 : ℝ) ^ k)⁻¹ := by
    have h7 : (2 : ℝ) ^ (7 * k) = (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ (4 * k) := by
      rw [← pow_add, show 3 * k + 4 * k = 7 * k by omega]
    rw [h7, div_mul_eq_div_div, div_self (by positivity), one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h6k : (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ (7 * k) = ((2 : ℝ) ^ k)⁻¹ := by
    have h7 : (2 : ℝ) ^ (7 * k) = (2 : ℝ) ^ (6 * k) * (2 : ℝ) ^ k := by
      rw [← pow_add, show 6 * k + k = 7 * k by omega]
    rw [h7, div_mul_eq_div_div, div_self (by positivity), one_div]
  have h8k : (2 : ℝ) ^ (7 * k) / (2 : ℝ) ^ ((7 + 1) * k) = ((2 : ℝ) ^ k)⁻¹ := by
    have h8 : (2 : ℝ) ^ ((7 + 1) * k) = (2 : ℝ) ^ (7 * k) * (2 : ℝ) ^ k := by
      rw [← pow_add, show 7 * k + k = (7 + 1) * k by omega]
    rw [h8, div_mul_eq_div_div, div_self (by positivity), one_div]
  have hzpow : (2 : ℝ) ^ (-(k : ℤ) + 2) = 4 * ((2 : ℝ) ^ k)⁻¹ := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_ofNat]
    ring
  rw [hzpow]
  linarith

/-- Unconditional existence of a good family of `2^k` affine subspaces in `𝔽₂^{7k}` for all
`k ≥ 3`. -/
theorem exists_goodSubspaceFamily {k : ℕ} (hk : 3 ≤ k) :
    ∃ ω : SubspaceSample k (7 * k), GoodSubspaceFamily k (7 * k) 7 ω := by
  classical
  have hprob := prob_goodSubspaceFamily_ge k
  have hpos : 0 < uniformProb (Finset.univ : Finset (SubspaceSample k (7 * k)))
      (GoodSubspaceFamily k (7 * k) 7) := by
    have hzpow : (2 : ℝ) ^ (-(k : ℤ) + 2) = 4 / (2 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_ofNat,
        div_eq_mul_inv, mul_comm]
      norm_num
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hlt : (2 : ℝ) ^ (-(k : ℤ) + 2) ≤ 1 / 2 := by
      rw [hzpow, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  rw [uniformProb_eq_div] at hpos
  have hcard_pos : 0 < (Finset.univ.filter (GoodSubspaceFamily k (7 * k) 7)).card := by
    by_contra h0
    have heq : (Finset.univ.filter (GoodSubspaceFamily k (7 * k) 7)).card = 0 := by omega
    rw [heq, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

/-- Parametric existence of a good family of `2 ^ (q * r)` affine subspaces in
`𝔽₂^((6 * q + 1) * r)` (supporting Remark 3.8 with `m = (6 + 1/q) k`) for all `q ≥ 1, r ≥ 3`. -/
theorem exists_goodSubspaceFamily_param {q r : ℕ} (hq : 1 ≤ q) (hr : 3 ≤ r) :
    ∃ ω : SubspaceSample (q * r) ((6 * q + 1) * r),
      GoodSubspaceFamily (q * r) ((6 * q + 1) * r) 7 ω := by
  classical
  let k := q * r
  let m := (6 * q + 1) * r
  have hparam := prob_goodSubspaceFamily_param_ge k m 7
  have hdiv_le : ∀ a b : ℕ, r ≤ b - a → a ≤ b →
      (2 : ℝ) ^ a / (2 : ℝ) ^ b ≤ ((2 : ℝ) ^ r)⁻¹ := by
    intro a b hsub hab
    have hsplit : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hsplit, div_mul_eq_div_div, div_self (by positivity), one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hsub)
  have h1 : (2 : ℝ) ^ (3 * k) / (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ r)⁻¹ := by
    refine hdiv_le (3 * k) m ?_ ?_
    · have : 3 * k + r ≤ m := by
        simp only [k, m]
        nlinarith
      omega
    · simp only [k, m]; nlinarith
  have h2 : (2 : ℝ) ^ (6 * k) / (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ r)⁻¹ := by
    refine hdiv_le (6 * k) m ?_ ?_
    · have : 6 * k + r = m := by simp only [k, m]; ring
      omega
    · have : 6 * k + r = m := by simp only [k, m]; ring
      omega
  have h4 : (2 : ℝ) ^ m / (2 : ℝ) ^ ((7 + 1) * k) ≤ ((2 : ℝ) ^ r)⁻¹ := by
    refine hdiv_le m ((7 + 1) * k) ?_ ?_
    · have : m + r ≤ (7 + 1) * k := by
        simp only [k, m]
        nlinarith
      omega
    · simp only [k, m]; nlinarith
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hinv : ((2 : ℝ) ^ r)⁻¹ ≤ 1 / 8 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h8
  have hpos : 0 < uniformProb (Finset.univ : Finset (SubspaceSample k m))
      (GoodSubspaceFamily k m 7) := by
    linarith
  rw [uniformProb_eq_div] at hpos
  have hcard_pos : 0 < (Finset.univ.filter (GoodSubspaceFamily k m 7)).card := by
    by_contra h0
    have heq : (Finset.univ.filter (GoodSubspaceFamily k m 7)).card = 0 := by omega
    rw [heq, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨ω, (Finset.mem_filter.mp hω).2⟩

end Papers.arxiv_2312_09400
