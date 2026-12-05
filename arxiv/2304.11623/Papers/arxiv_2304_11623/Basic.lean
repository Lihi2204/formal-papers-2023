module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior: A Universal
   Solution", arXiv:2304.11623 (v1), https://arxiv.org/abs/2304.11623. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

import PaperLib.Algebra.Order.FloorDiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Shared-Cache Dynamic MISO Foundations and Combinatorics

Foundational definitions, combinatorial identities, zero-forcing precoder construction on
`EuclideanSpace ℂ (Fin L)`, network parameter necessity bounds, and greedy unicast scheduling
analysis for dynamic shared-cache MISO networks.

## Main declarations

- `Papers.arxiv_2304_11623.User`, `delta`, `totalUsers`, `ccCount`, `ucCount`, `cacheRatio`,
  `miniFiles`, `cacheSet`, `ccUser`, `ccUserSet`: system model, profile partition, and placement
  caches.
- `Papers.arxiv_2304_11623.sum_choose_sub_succ_eq`, `sum_fin_choose_sub_eq`,
  `powersetCard_eq_biUnion_min`: binomial hockey-stick sum identity and minimum-element partition
  of fixed-cardinality subsets.
- `Papers.arxiv_2304_11623.zfPrecoder`, `inner_zfPrecoder_self`, `inner_zfPrecoder_ne`:
  existence and biorthogonality of zero-forcing precoding vectors on `EuclideanSpace ℂ (Fin L)`
  for linearly independent user channels.
- `Papers.arxiv_2304_11623.rem_conditions_beta_le`, `rem_conditions_full_Q_le`,
  `rem_conditions_partial_Q_le_iff`: parameter constraints for serving `Q` profiles with up to
  `β` users per profile.
- `Papers.arxiv_2304_11623.ucStep`, `ucRounds_eq_ceil`: greedy unicast round count
  for uniform initial missing subpacket counts.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.11623v1`):
- System model and cache placement (Section 2): `User`, `miniFiles`, `cacheSet`, `cacheRatio`,
  `card_uncachedMiniFiles`.
- Resource allocation split (Section 3): `delta`, `ccCount`, `ucCount`, `ccCount_add_ucCount`.
- Remark 1 and Appendix A: `rem_conditions_beta_le`, `rem_conditions_full_Q_le`,
  `rem_conditions_partial_Q_le_iff`.
- Unicast greedy delivery (Section 3.C): `ucStep`, `ucRounds_eq_ceil`.
- Lemma 1 (Appendix D): `sum_choose_sub_succ_eq`, `sum_fin_choose_sub_eq`,
  `powersetCard_eq_biUnion_min`.
-/

namespace Papers.arxiv_2304_11623

public section

section Combinatorics

/-- Hockey-stick binomial sum identity over `1 ≤ r ≤ P - Q + 1`:
`∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1) = P.choose Q` for `1 ≤ P` and
`1 ≤ Q`. -/
theorem sum_choose_sub_succ_eq {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    ∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1) = P.choose Q := by
  by_cases hQP : Q ≤ P
  · have hQ1 : Q - 1 + 1 = Q := Nat.sub_add_cancel hQ
    have hPQ : P - Q + (Q - 1) + 1 = P := by omega
    have hshift :
        ∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1) =
          ∑ i ∈ Finset.range (P - Q + 1), (i + (Q - 1)).choose (Q - 1) := by
      refine Finset.sum_bij (fun r _ ↦ P - r - (Q - 1)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_Icc] at hr₁ hr₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨P - (Q - 1) - i, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        have hEq : P - r = P - r - (Q - 1) + (Q - 1) := by omega
        rw [← hEq]
    have hsum := Nat.sum_range_add_choose (P - Q) (Q - 1)
    rw [hPQ, hQ1] at hsum
    exact hshift.trans hsum
  · have hltP : P < Q := lt_of_not_ge hQP
    have hP0 : P - Q = 0 := Nat.sub_eq_zero_of_le (le_of_lt hltP)
    rw [hP0, zero_add, Finset.Icc_self, Finset.sum_singleton]
    have hlt : P - 1 < Q - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt hltP]

/-- Zero-based `Fin` form of the hockey-stick binomial sum identity:
`∑ r : Fin (P - Q + 1), (P - r.1 - 1).choose (Q - 1) = P.choose Q` for `1 ≤ Q ≤ P`. -/
theorem sum_fin_choose_sub_eq {P Q : ℕ} (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    ∑ r : Fin (P - Q + 1), (P - r.1 - 1).choose (Q - 1) = P.choose Q := by
  have hP : 1 ≤ P := le_trans hQ hQP
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (P - r - 1).choose (Q - 1))]
  have hshift :
      ∑ r ∈ Finset.range (P - Q + 1), (P - r - 1).choose (Q - 1) =
        ∑ r ∈ Finset.Icc 1 (P - Q + 1), (P - r).choose (Q - 1) := by
    refine Finset.sum_bij (fun r _ ↦ r + 1) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc]
      omega
    · intro r₁ _ r₂ _ h
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      refine ⟨r - 1, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro r _
      have hEq : P - r - 1 = P - (r + 1) := by omega
      rw [hEq]
  exact hshift.trans (sum_choose_sub_succ_eq hP hQ)

/-- Tail index set of elements strictly greater than `r` in `Fin P`. -/
def tailProfiles {P : ℕ} (r : Fin P) : Finset (Fin P) :=
  Finset.univ.filter (fun p : Fin P ↦ r < p)

theorem tailProfiles_def {P : ℕ} (r : Fin P) :
    tailProfiles r = Finset.univ.filter (fun p : Fin P ↦ r < p) := by rfl

@[simp]
theorem mem_tailProfiles_iff {P : ℕ} (r p : Fin P) : p ∈ tailProfiles r ↔ r < p := by
  simp [tailProfiles_def]

theorem card_tailProfiles {P : ℕ} (r : Fin P) : (tailProfiles r).card = P - r.1 - 1 := by
  rw [tailProfiles_def]
  have hmap :
      Finset.univ.filter (fun p : Fin P ↦ r < p) =
        (Finset.Ioo r.1 P).attach.map
          ⟨fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩, fun a b h ↦ by
            ext
            simpa using Fin.mk.inj h⟩ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists]
    constructor
    · intro hp
      exact ⟨p.1, Finset.mem_Ioo.mpr ⟨hp, p.2⟩, by ext; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_Ioo.mp hx).1
  rw [hmap, Finset.card_map, Finset.card_attach, Nat.card_Ioo]

/-- Minimum-element decomposition of `Q`-subsets of `Fin P`: every `Q`-subset is uniquely
expressed as `insert r S` where `r.1 ≤ P - Q` is its minimum element and `S` is a `(Q - 1)`-subset
of `tailProfiles r`. -/
theorem powersetCard_eq_biUnion_min {P Q : ℕ} (hQ : 1 ≤ Q) (hQP : Q ≤ P) :
    (Finset.univ : Finset (Fin P)).powersetCard Q =
      (Finset.univ.filter (fun r : Fin P ↦ r.1 ≤ P - Q)).biUnion
        (fun r ↦ ((tailProfiles r).powersetCard (Q - 1)).image (insert r)) := by
  ext A
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, Finset.mem_image, tailProfiles_def]
  constructor
  · intro hcard
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let r := A.min' hAne
    have hrA : r ∈ A := Finset.min'_mem A hAne
    refine ⟨r, ?_, A.erase r, ⟨?_, ?_⟩, Finset.insert_erase hrA⟩
    · have htail : A.erase r ⊆ Finset.univ.filter (fun p : Fin P ↦ r < p) := by
        intro p hp
        rw [Finset.mem_erase] at hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne (Finset.min'_le A p hp.2) (Ne.symm hp.1)
      have hcard_tail : Q - 1 ≤ (Finset.univ.filter (fun p : Fin P ↦ r < p)).card := by
        calc Q - 1 = (A.erase r).card := by rw [Finset.card_erase_of_mem hrA, hcard]
          _ ≤ (Finset.univ.filter (fun p : Fin P ↦ r < p)).card := Finset.card_le_card htail
      rw [← tailProfiles_def, card_tailProfiles] at hcard_tail
      omega
    · intro p hp
      rw [Finset.mem_erase] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_ne (Finset.min'_le A p hp.2) (Ne.symm hp.1)
    · rw [Finset.card_erase_of_mem hrA, hcard]
  · rintro ⟨r, _, S, ⟨hSsub, hScard⟩, rfl⟩
    have hrS : r ∉ S := fun h ↦ by
      have := hSsub h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact (lt_irrefl r) this
    rw [Finset.card_insert_of_notMem hrS, hScard]
    exact Nat.sub_add_cancel hQ

/-- Disjointness of the minimum-element decomposition across distinct `r₁ ≠ r₂`. -/
theorem pairwiseDisjoint_insert_tailPowerset {P Q : ℕ} :
    ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint
      (fun r ↦ ((tailProfiles r).powersetCard (Q - 1)).image (insert r)) := by
  intro r₁ _ r₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro A hA₁ hA₂
  simp only [Finset.mem_image, Finset.mem_powersetCard] at hA₁ hA₂
  rcases hA₁ with ⟨S₁, ⟨hS₁, _⟩, rfl⟩
  rcases hA₂ with ⟨S₂, ⟨hS₂, _⟩, hEq⟩
  have hr₁_mem : r₁ ∈ insert r₂ S₂ := by
    rw [hEq]
    exact Finset.mem_insert_self r₁ S₁
  have hr₂_mem : r₂ ∈ insert r₁ S₁ := by
    rw [← hEq]
    exact Finset.mem_insert_self r₂ S₂
  rw [Finset.mem_insert] at hr₁_mem hr₂_mem
  rcases hr₁_mem with rfl | hr₁S₂
  · exact hne rfl
  · rcases hr₂_mem with rfl | hr₂S₁
    · exact hne rfl
    · have hlt₁ : r₂ < r₁ := (mem_tailProfiles_iff r₂ r₁).mp (hS₂ hr₁S₂)
      have hlt₂ : r₁ < r₂ := (mem_tailProfiles_iff r₁ r₂).mp (hS₁ hr₂S₁)
      exact lt_asymm hlt₁ hlt₂

private theorem choose_sub_add_sum_choose_nat {P Q : ℕ} (hQ : 2 ≤ Q) :
    ∀ k : ℕ, k < P →
      (P - k - 1).choose (Q - 1) + ∑ r ∈ Finset.range k, (P - r - 2).choose (Q - 2) =
        (P - 1).choose (Q - 1) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < P := Nat.lt_of_succ_lt hk
    rw [Finset.sum_range_succ]
    have hpascal :
        (P - (k + 1) - 1).choose (Q - 1) + (P - k - 2).choose (Q - 2) =
          (P - k - 1).choose (Q - 1) := by
      have h1 : P - k - 1 = (P - (k + 1) - 1) + 1 := by omega
      have h2 : Q - 1 = (Q - 2) + 1 := by omega
      have h3 : P - k - 2 = P - (k + 1) - 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ', add_comm]
    calc (P - (k + 1) - 1).choose (Q - 1) +
          (∑ r ∈ Finset.range k, (P - r - 2).choose (Q - 2) +
            (P - k - 2).choose (Q - 2))
        = ((P - (k + 1) - 1).choose (Q - 1) + (P - k - 2).choose (Q - 2)) +
            ∑ r ∈ Finset.range k, (P - r - 2).choose (Q - 2) := by ring
      _ = (P - k - 1).choose (Q - 1) +
            ∑ r ∈ Finset.range k, (P - r - 2).choose (Q - 2) := by rw [hpascal]
      _ = (P - 1).choose (Q - 1) := ih hk'

/-- Pascal-telescoping identity used for per-user service multiplicity in Strategy A:
`(P - p.1 - 1).choose (Q - 1) + ∑ r ∈ Finset.range p.1, (P - r - 2).choose (Q - 2) =
(P - 1).choose (Q - 1)` for `2 ≤ Q`. -/
theorem choose_sub_add_sum_choose {P Q : ℕ} (hQ : 2 ≤ Q) (p : Fin P) :
    (P - p.1 - 1).choose (Q - 1) +
      ∑ r ∈ Finset.range p.1, (P - r - 2).choose (Q - 2) = (P - 1).choose (Q - 1) :=
  choose_sub_add_sum_choose_nat hQ p.1 p.2

/-- Subset-of-subset binomial product identity:
`(P - 1).choose (Q - 1) * (Q - 1).choose t = (P - 1).choose t * (P - t - 1).choose (Q - t - 1)`
for `t + 1 ≤ Q`. -/
theorem choose_mul_choose_complement {P Q t : ℕ} (htQ : t + 1 ≤ Q) :
    (P - 1).choose (Q - 1) * (Q - 1).choose t =
      (P - 1).choose t * (P - t - 1).choose (Q - t - 1) := by
  have hle : t ≤ Q - 1 := by omega
  have hmul := Nat.choose_mul (n := P - 1) hle
  have h1 : P - 1 - t = P - t - 1 := by omega
  have h2 : Q - 1 - t = Q - t - 1 := by omega
  rw [h1, h2] at hmul
  exact hmul

/-- Absorption identity `(P - 1) * (P - 2).choose (Q - 2) = (Q - 1) * (P - 1).choose (Q - 1)`. -/
theorem mul_choose_pred {P Q : ℕ} (hQ : 2 ≤ Q) (hP : 1 ≤ P) :
    (P - 1) * (P - 2).choose (Q - 2) = (Q - 1) * (P - 1).choose (Q - 1) := by
  have hQ2 : Q - 2 + 1 = Q - 1 := by omega
  rcases eq_or_lt_of_le hP with rfl | hPgt
  · have hQ1 : 0 < Q - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hQ1]
  · have hP2 : P - 2 + 1 = P - 1 := by omega
    have h := Nat.choose_succ_right_eq (P - 1) (Q - 2)
    have h' := Nat.choose_mul_succ_eq (P - 2) (Q - 2)
    have hsucc : (P - 2).choose (Q - 2) * (P - 1) =
        (P - 1).choose (Q - 2) * (P - 1 - (Q - 2)) := by
      simpa [hP2] using h'
    have hstep : (P - 1).choose (Q - 1) * (Q - 1) =
        (P - 1).choose (Q - 2) * (P - 1 - (Q - 2)) := by
      simpa [hQ2] using h
    calc (P - 1) * (P - 2).choose (Q - 2)
        = (P - 2).choose (Q - 2) * (P - 1) := Nat.mul_comm _ _
      _ = (P - 1).choose (Q - 2) * (P - 1 - (Q - 2)) := hsucc
      _ = (P - 1).choose (Q - 1) * (Q - 1) := hstep.symm
      _ = (Q - 1) * (P - 1).choose (Q - 1) := Nat.mul_comm _ _

/-- Absorption identity `P * (P - 1).choose (Q - 1) = Q * P.choose Q` for `1 ≤ Q` and `1 ≤ P`. -/
theorem mul_choose_eq {P Q : ℕ} (hQ : 1 ≤ Q) (hP : 1 ≤ P) :
    P * (P - 1).choose (Q - 1) = Q * P.choose Q := by
  have hP1 : P - 1 + 1 = P := by omega
  have hQ1 : Q - 1 + 1 = Q := by omega
  have h1 := Nat.choose_mul_succ_eq (P - 1) (Q - 1)
  have h2 := Nat.choose_succ_right_eq P (Q - 1)
  rw [hP1] at h1
  rw [hQ1] at h2
  calc P * (P - 1).choose (Q - 1)
      = (P - 1).choose (Q - 1) * P := Nat.mul_comm _ _
    _ = P.choose (Q - 1) * (P - (Q - 1)) := h1
    _ = P.choose Q * Q := h2.symm
    _ = Q * P.choose Q := Nat.mul_comm _ _

/-- Identity `(P - t) * P.choose t = P * (P - 1).choose t` for `1 ≤ P`. -/
theorem uncached_choose_mul_P {P t : ℕ} (hP : 1 ≤ P) :
    (P - t) * P.choose t = P * (P - 1).choose t := by
  have hP1 : P - 1 + 1 = P := by omega
  have h := Nat.choose_mul_succ_eq (P - 1) t
  rw [hP1] at h
  calc (P - t) * P.choose t
      = P.choose t * (P - t) := Nat.mul_comm _ _
    _ = (P - 1).choose t * P := h.symm
    _ = P * (P - 1).choose t := Nat.mul_comm _ _

end Combinatorics

section SystemModel

/-- Active users partitioned by caching profile `p : Fin P`, with `eta p` users assigned to
profile `p`. -/
abbrev User {P : ℕ} (eta : Fin P → ℕ) : Type := (p : Fin P) × Fin (eta p)

/-- Number of users in profile `p` served during the coded caching (CC) delivery step:
`δ_p = min etaHat (eta p)`. -/
def delta {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) : ℕ :=
  min etaHat (eta p)

theorem delta_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    delta etaHat eta = fun p ↦ min etaHat (eta p) := by rfl

@[simp]
theorem delta_apply {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    delta etaHat eta p = min etaHat (eta p) := by rfl

theorem delta_le_etaHat {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    delta etaHat eta p ≤ etaHat := by
  rw [delta_apply]
  exact min_le_left _ _

theorem delta_le_eta {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    delta etaHat eta p ≤ eta p := by
  rw [delta_apply]
  exact min_le_right _ _

theorem antitone_delta {P : ℕ} (etaHat : ℕ) {eta : Fin P → ℕ} (h : Antitone eta) :
    Antitone (delta etaHat eta) :=
  fun _ _ hab ↦ by
    simp only [delta_apply]
    exact min_le_min_left etaHat (h hab)

/-- Total number of active users `K = ∑ p, eta p`. -/
def totalUsers {P : ℕ} (eta : Fin P → ℕ) : ℕ := ∑ p : Fin P, eta p

theorem totalUsers_def {P : ℕ} (eta : Fin P → ℕ) : totalUsers eta = ∑ p : Fin P, eta p := by rfl

theorem card_user_eq_totalUsers {P : ℕ} (eta : Fin P → ℕ) :
    Fintype.card (User eta) = totalUsers eta := by
  simp [totalUsers_def]

/-- Total number of users served in the coded caching (CC) step `K_M = ∑ p, δ_p`. -/
def ccCount {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) : ℕ :=
  ∑ p : Fin P, delta etaHat eta p

theorem ccCount_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    ccCount etaHat eta = ∑ p : Fin P, delta etaHat eta p := by rfl

/-- Total number of excluded users served in the unicast (UC) step `K_U = ∑ p, (eta p - δ_p)`. -/
def ucCount {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) : ℕ :=
  ∑ p : Fin P, (eta p - delta etaHat eta p)

theorem ucCount_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    ucCount etaHat eta = ∑ p : Fin P, (eta p - delta etaHat eta p) := by rfl

theorem ccCount_add_ucCount {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    ccCount etaHat eta + ucCount etaHat eta = totalUsers eta := by
  rw [ccCount_def, ucCount_def, totalUsers_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hle : delta etaHat eta p ≤ eta p := delta_le_eta etaHat eta p
  omega

theorem ucCount_eq_sum_max {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    (ucCount etaHat eta : ℤ) = ∑ p : Fin P, max (0 : ℤ) ((eta p : ℤ) - (etaHat : ℤ)) := by
  rw [ucCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [delta_apply]
  omega

/-- Embedding of CC users of profile `p` into `User eta`. -/
def ccUser {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (i : Fin (delta etaHat eta p)) : User eta :=
  ⟨p, Fin.castLE (delta_le_eta etaHat eta p) i⟩

@[simp]
theorem ccUser_fst {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (i : Fin (delta etaHat eta p)) : (ccUser etaHat eta p i).1 = p := by rfl

@[simp]
theorem ccUser_snd_val {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (i : Fin (delta etaHat eta p)) : (ccUser etaHat eta p i).2.1 = i.1 := by rfl

theorem ccUser_injective {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    Function.Injective (ccUser etaHat eta p) := by
  intro i j hij
  ext
  have := congrArg (fun u : User eta ↦ u.2.1) hij
  simpa using this

/-- Finset of all CC users belonging to profile `p`. -/
def ccProfileUsers {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) : Finset (User eta) :=
  Finset.univ.image (ccUser etaHat eta p)

theorem ccProfileUsers_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    ccProfileUsers etaHat eta p = Finset.univ.image (ccUser etaHat eta p) := by rfl

@[simp]
theorem mem_ccProfileUsers_iff {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P)
    (u : User eta) :
    u ∈ ccProfileUsers etaHat eta p ↔ u.1 = p ∧ u.2.1 < delta etaHat eta p := by
  simp only [ccProfileUsers_def, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨rfl, i.2⟩
  · rintro ⟨hp, hi⟩
    refine ⟨⟨u.2.1, hi⟩, ?_⟩
    cases u with
    | mk p' j =>
      subst hp
      ext <;> rfl

theorem card_ccProfileUsers {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (p : Fin P) :
    (ccProfileUsers etaHat eta p).card = delta etaHat eta p := by
  rw [ccProfileUsers_def, Finset.card_image_of_injective _ (ccUser_injective etaHat eta p),
    Finset.card_fin]

/-- Finset of all CC users across all profiles. -/
def ccUserSet {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) : Finset (User eta) :=
  (Finset.univ : Finset (Fin P)).biUnion (ccProfileUsers etaHat eta)

theorem ccUserSet_def {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    ccUserSet etaHat eta = (Finset.univ : Finset (Fin P)).biUnion (ccProfileUsers etaHat eta) := by
  rfl

@[simp]
theorem mem_ccUserSet_iff {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) (u : User eta) :
    u ∈ ccUserSet etaHat eta ↔ u.2.1 < delta etaHat eta u.1 := by
  simp only [ccUserSet_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_ccProfileUsers_iff]
  constructor
  · rintro ⟨p, rfl, hp⟩
    exact hp
  · intro h
    exact ⟨u.1, rfl, h⟩

theorem pairwiseDisjoint_ccProfileUsers {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    ((Finset.univ : Finset (Fin P)) : Set (Fin P)).PairwiseDisjoint
      (ccProfileUsers etaHat eta) := by
  intro p₁ _ p₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_ccProfileUsers_iff] at hu₁ hu₂
  exact hne (hu₁.1.symm.trans hu₂.1)

theorem card_ccUserSet {P : ℕ} (etaHat : ℕ) (eta : Fin P → ℕ) :
    (ccUserSet etaHat eta).card = ccCount etaHat eta := by
  rw [ccUserSet_def, Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ ↦
    pairwiseDisjoint_ccProfileUsers etaHat eta hp₁ hp₂), ccCount_def]
  exact Finset.sum_congr rfl fun p _ ↦ card_ccProfileUsers etaHat eta p

/-- Normalized user cache ratio `γ = t / P`. -/
noncomputable def cacheRatio (t P : ℕ) : ℝ := (t : ℝ) / (P : ℝ)

theorem cacheRatio_def (t P : ℕ) : cacheRatio t P = (t : ℝ) / (P : ℝ) := by rfl

/-- Collection of all `t`-element subsets of `[P]`, indexing the `choose P t` mini-files. -/
def miniFiles (P t : ℕ) : Finset (Finset (Fin P)) :=
  (Finset.univ : Finset (Fin P)).powersetCard t

theorem miniFiles_def (P t : ℕ) :
    miniFiles P t = (Finset.univ : Finset (Fin P)).powersetCard t := by rfl

@[simp]
theorem mem_miniFiles_iff {P t : ℕ} (Λ : Finset (Fin P)) :
    Λ ∈ miniFiles P t ↔ Λ.card = t := by
  simp [miniFiles_def]

theorem card_miniFiles (P t : ℕ) : (miniFiles P t).card = P.choose t := by
  simp [miniFiles_def]

/-- Cache content `𝒵_p` of profile `p`: all mini-file indices `Λ` of size `t` containing `p`. -/
def cacheSet {P : ℕ} (t : ℕ) (p : Fin P) : Finset (Finset (Fin P)) :=
  (miniFiles P t).filter (p ∈ ·)

theorem cacheSet_def {P : ℕ} (t : ℕ) (p : Fin P) :
    cacheSet t p = (miniFiles P t).filter (p ∈ ·) := by rfl

@[simp]
theorem mem_cacheSet_iff {P : ℕ} (t : ℕ) (p : Fin P) (Λ : Finset (Fin P)) :
    Λ ∈ cacheSet t p ↔ Λ.card = t ∧ p ∈ Λ := by
  simp [cacheSet_def]

/-- Bijection between mini-files uncached at `p` and `t`-subsets of `Finset.univ.erase p`. -/
theorem uncachedMiniFiles_eq {P : ℕ} (t : ℕ) (p : Fin P) :
    miniFiles P t \ cacheSet t p = (Finset.univ.erase p).powersetCard t := by
  ext Λ
  simp only [Finset.mem_sdiff, mem_miniFiles_iff, mem_cacheSet_iff, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun ⟨hcard, hnot⟩ ↦ ⟨fun q hq hqp ↦ hnot ⟨hcard, hqp ▸ hq⟩, hcard⟩,
    fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun ⟨_, hp⟩ ↦ hsub hp rfl⟩⟩

theorem card_uncachedMiniFiles {P : ℕ} (t : ℕ) (p : Fin P) :
    (miniFiles P t \ cacheSet t p).card = (P - 1).choose t := by
  rw [uncachedMiniFiles_eq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_fin]

theorem card_uncachedMiniFiles_real {P t : ℕ} (hP : 1 ≤ P) (htP : t ≤ P) (p : Fin P) :
    ((miniFiles P t \ cacheSet t p).card : ℝ) =
      (1 - cacheRatio t P) * (P.choose t : ℝ) := by
  rw [card_uncachedMiniFiles, cacheRatio_def]
  have hPpos : (P : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP
  have hid := uncached_choose_mul_P (t := t) hP
  have hidR : ((P - t : ℕ) : ℝ) * (P.choose t : ℝ) = (P : ℝ) * ((P - 1).choose t : ℝ) := by
    exact_mod_cast hid
  rw [Nat.cast_sub htP] at hidR
  field_simp [hPpos]
  linarith

theorem card_cacheSet {P t : ℕ} (ht : 1 ≤ t) (p : Fin P) :
    (cacheSet t p).card = (P - 1).choose (t - 1) := by
  have hsub : cacheSet t p ⊆ miniFiles P t := by
    intro Λ hΛ
    rw [cacheSet_def] at hΛ
    exact (Finset.mem_filter.mp hΛ).1
  have hcard : (miniFiles P t \ cacheSet t p).card =
      (miniFiles P t).card - (cacheSet t p).card := Finset.card_sdiff_of_subset hsub
  have hle : (cacheSet t p).card ≤ (miniFiles P t).card := Finset.card_le_card hsub
  rw [card_uncachedMiniFiles, card_miniFiles] at hcard
  rcases P with _ | P
  · exact Fin.elim0 p
  · have hpas : (P + 1).choose t = P.choose (t - 1) + P.choose t := by
      have ht1 : t = (t - 1) + 1 := by omega
      rw [ht1, Nat.choose_succ_succ', Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel] at hcard ⊢
    rw [card_miniFiles] at hle
    omega

end SystemModel

section ZeroForcing

/-- Zero-forcing (ZF) precoding vector in `EuclideanSpace ℂ (Fin L)` for target user `k` against
the finite interference set `S`, constructed via orthogonal projection onto `span ℂ (h '' S)` and
Riesz duality whenever `h` is linearly independent on `S`. -/
noncomputable def zfPrecoder {L : ℕ} {ι : Type*} [DecidableEq ι]
    (h : ι → EuclideanSpace ℂ (Fin L)) (S : Finset ι) (k : ι) :
    EuclideanSpace ℂ (Fin L) := by
  classical
  exact if hlin : LinearIndepOn ℂ h (S : Set ι) then
    if hk : k ∈ S then
      let V : Submodule ℂ (EuclideanSpace ℂ (Fin L)) :=
        Submodule.span ℂ (Set.range fun x : S ↦ h x.1)
      let bV : Module.Basis S ℂ V := Module.Basis.span hlin.linearIndependent
      let φ : V →L[ℂ] ℂ := (bV.coord ⟨k, hk⟩).toContinuousLinearMap
      let ψ : StrongDual ℂ (EuclideanSpace ℂ (Fin L)) := φ.comp V.orthogonalProjectionOnto
      (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin L))).symm ψ
    else 0
  else 0

private theorem inner_zfPrecoder_eq_ite {L : ℕ} {ι : Type*} [DecidableEq ι]
    {h : ι → EuclideanSpace ℂ (Fin L)} {S : Finset ι}
    (hlin : LinearIndepOn ℂ h (S : Set ι)) {k j : ι} (hk : k ∈ S) (hj : j ∈ S) :
    inner ℂ (h j) (zfPrecoder h S k) = if j = k then 1 else 0 := by
  have hdef :
      zfPrecoder h S k =
        let V : Submodule ℂ (EuclideanSpace ℂ (Fin L)) :=
          Submodule.span ℂ (Set.range fun x : S ↦ h x.1)
        let bV : Module.Basis S ℂ V := Module.Basis.span hlin.linearIndependent
        let φ : V →L[ℂ] ℂ := (bV.coord ⟨k, hk⟩).toContinuousLinearMap
        let ψ : StrongDual ℂ (EuclideanSpace ℂ (Fin L)) := φ.comp V.orthogonalProjectionOnto
        (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin L))).symm ψ := by
    classical
    simp [zfPrecoder, hlin, hk]
  rw [hdef]
  dsimp only
  set V : Submodule ℂ (EuclideanSpace ℂ (Fin L)) :=
    Submodule.span ℂ (Set.range fun x : S ↦ h x.1)
  set bV : Module.Basis S ℂ V := Module.Basis.span hlin.linearIndependent
  set φ : V →L[ℂ] ℂ := (bV.coord ⟨k, hk⟩).toContinuousLinearMap
  set ψ : StrongDual ℂ (EuclideanSpace ℂ (Fin L)) := φ.comp V.orthogonalProjectionOnto
  have hmem : h j ∈ V := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hproj : V.orthogonalProjectionOnto (h j) = ⟨h j, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨h j, hmem⟩
  have hbV : (⟨h j, hmem⟩ : V) = bV ⟨j, hj⟩ :=
    (Module.Basis.span_apply hlin.linearIndependent ⟨j, hj⟩).symm
  have hinner :
      inner ℂ ((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin L))).symm ψ) (h j) = ψ (h j) :=
    InnerProductSpace.toDual_symm_apply
  have hψ : ψ (h j) = if j = k then 1 else 0 := by
    simp only [ψ, ContinuousLinearMap.comp_apply, hproj, hbV, φ,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hsub : (⟨j, hj⟩ : S) ≠ ⟨k, hk⟩ := fun hs ↦ hjk (congrArg Subtype.val hs)
      simp [hjk, hsub]
  have hconj :
      inner ℂ (h j) ((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin L))).symm ψ) =
        starRingEnd ℂ
          (inner ℂ ((InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin L))).symm ψ) (h j)) :=
    (inner_conj_symm _ _).symm
  rw [hconj, hinner, hψ]
  split_ifs <;> simp

theorem inner_zfPrecoder_self {L : ℕ} {ι : Type*} [DecidableEq ι]
    {h : ι → EuclideanSpace ℂ (Fin L)} {S : Finset ι}
    (hlin : LinearIndepOn ℂ h (S : Set ι)) {k : ι} (hk : k ∈ S) :
    inner ℂ (h k) (zfPrecoder h S k) = 1 := by
  simpa using inner_zfPrecoder_eq_ite hlin hk hk

theorem inner_zfPrecoder_ne {L : ℕ} {ι : Type*} [DecidableEq ι]
    {h : ι → EuclideanSpace ℂ (Fin L)} {S : Finset ι}
    (hlin : LinearIndepOn ℂ h (S : Set ι)) {k j : ι} (hk : k ∈ S) (hj : j ∈ S) (hne : j ≠ k) :
    inner ℂ (h j) (zfPrecoder h S k) = 0 := by
  simpa [hne] using inner_zfPrecoder_eq_ite hlin hk hj

/-- Any finite subset of users with linearly independent channels in `ℂ^L` has size `≤ L`. -/
theorem card_le_of_linearIndepOn {L : ℕ} {ι : Type*}
    {h : ι → EuclideanSpace ℂ (Fin L)} {S : Finset ι}
    (hlin : LinearIndepOn ℂ h (S : Set ι)) : S.card ≤ L := by
  have hcard : Fintype.card S ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) :=
    hlin.linearIndependent.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at hcard
  exact hcard

/-- Intended-domain inhabitation: `EuclideanSpace.basisFun` yields linearly independent channels
on any user subset of size `≤ L`. -/
theorem linearIndepOn_standardBasis {L : ℕ} (S : Finset (Fin L)) :
    LinearIndepOn ℂ (fun i : Fin L ↦ EuclideanSpace.basisFun (Fin L) ℂ i) (S : Set (Fin L)) :=
  (EuclideanSpace.basisFun (Fin L) ℂ).toBasis.linearIndependent.linearIndepOn _

end ZeroForcing

section RemarkConditions

/-- Within-profile interference cancellation forces `β ≤ min α etaHat` when profile `0`
attains `δ_0 = etaHat` (Remark 1). -/
theorem rem_conditions_beta_le {P : ℕ} (hP : 1 ≤ P) (alpha etaHat beta : ℕ)
    (eta : Fin P → ℕ) (heta : etaHat ≤ eta ⟨0, hP⟩) (hbeta_eta : beta ≤ etaHat)
    (hwithin : ∀ p : Fin P, min beta (delta etaHat eta p) ≤ alpha) :
    beta ≤ min alpha etaHat := by
  have h0 := hwithin ⟨0, hP⟩
  have hdelta0 : delta etaHat eta ⟨0, hP⟩ = etaHat := min_eq_left heta
  rw [hdelta0, min_eq_left hbeta_eta] at h0
  exact le_min h0 hbeta_eta

/-- When all `Q` served profiles supply `β` users, cancelling `Qβ - 1 - tβ` uncached
interfering streams requires `Q ≤ t + ⌊α / β⌋` (and hence `Q ≤ t + ⌈α / β⌉₊`). -/
theorem rem_conditions_full_Q_le {alpha beta t Q : ℕ} (hbeta : 1 ≤ beta)
    (hinterf : (Q - t) * beta ≤ alpha) :
    Q ≤ t + alpha / beta ∧ Q ≤ t + ⌈(alpha : ℝ) / (beta : ℝ)⌉₊ := by
  have hdiv : Q - t ≤ alpha / beta := (Nat.le_div_iff_mul_le hbeta).mpr hinterf
  have hQ_floor : Q ≤ t + alpha / beta := by omega
  have hceil : alpha / beta ≤ ⌈(alpha : ℝ) / (beta : ℝ)⌉₊ := by
    rw [Nat.ceil_div_eq_add_sub_one_div]
    exact Nat.div_le_div_right (by omega)
  exact ⟨hQ_floor, le_trans hQ_floor (Nat.add_le_add_left hceil t)⟩

/-- Sharp characterization of the ceiling upper bound `Q ≤ t + ⌈α / β⌉₊`: it is equivalent to
`(Q - 1 - t) * β + 1 ≤ α`, i.e., serving `β` users in `Q - 1` profiles and at least `1` user
in the `Q`-th profile leaves at most `α` uncached streams. -/
theorem rem_conditions_partial_Q_le_iff {alpha beta t Q : ℕ}
    (hbeta : 1 ≤ beta) (htQ : t + 1 ≤ Q) (halpha : 1 ≤ alpha) :
    (Q - 1 - t) * beta + 1 ≤ alpha ↔ Q ≤ t + ⌈(alpha : ℝ) / (beta : ℝ)⌉₊ := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  have hlt : (Q - 1 - t) * beta ≤ alpha - 1 ↔ Q - 1 - t ≤ (alpha - 1) / beta :=
    (Nat.le_div_iff_mul_le hbeta).symm
  have hdiv : (alpha - 1) / beta + 1 = (alpha + beta - 1) / beta := by
    calc (alpha - 1) / beta + 1
        = (alpha - 1 + beta) / beta := (Nat.add_div_right (alpha - 1) hbeta).symm
      _ = (alpha + beta - 1) / beta := by
          congr 1
          omega
  omega

end RemarkConditions

section GreedyUnicast

/-- Canonical balanced descending list of `K_U` counts summing to `total`, having `total % K_U`
entries equal to `total / K_U + 1` and `K_U - total % K_U` entries equal to `total / K_U`. -/
def balancedList (K_U total : ℕ) : List ℕ :=
  List.replicate (total % K_U) (total / K_U + 1) ++
    List.replicate (K_U - total % K_U) (total / K_U)

theorem balancedList_zero (K_U : ℕ) : balancedList K_U 0 = List.replicate K_U 0 := by
  simp [balancedList]

theorem balancedList_mul (K_U M : ℕ) (hK : 0 < K_U) :
    balancedList K_U (K_U * M) = List.replicate K_U M := by
  simp [balancedList, Nat.mul_div_right _ hK]

/-- Decrement the first `n` elements of a list by `1` (clamped at `0`). -/
def decFirst (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    match n with
    | 0 => x :: xs
    | k + 1 => (x - 1) :: decFirst k xs

private theorem decFirst_append_ge {n : ℕ} {l₁ l₂ : List ℕ} (hn : l₁.length ≤ n) :
    decFirst n (l₁ ++ l₂) = l₁.map (· - 1) ++ decFirst (n - l₁.length) l₂ := by
  induction l₁ generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [List.cons_append, decFirst, List.map_cons]
      rw [ih hn]
      have hk : k + 1 - (xs.length + 1) = k - xs.length := Nat.succ_sub_succ_eq_sub k xs.length
      simp only [List.length_cons, hk]

private theorem decFirst_append_le {n : ℕ} {l₁ l₂ : List ℕ} (hn : n ≤ l₁.length) :
    decFirst n (l₁ ++ l₂) = decFirst n l₁ ++ l₂ := by
  induction l₁ generalizing n with
  | nil =>
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    cases l₂ <;> simp [decFirst]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hn
      simp only [List.cons_append, decFirst]
      rw [ih hn]

private theorem decFirst_replicate {k m v : ℕ} (hkm : k ≤ m) :
    decFirst k (List.replicate m v) =
      List.replicate k (v - 1) ++ List.replicate (m - k) v := by
  induction k generalizing m with
  | zero => cases m <;> rfl
  | succ k ih =>
    cases m with
    | zero => simp at hkm
    | succ m =>
      simp only [Nat.succ_le_succ_iff] at hkm
      simp only [List.replicate_succ, decFirst, Nat.add_sub_add_right]
      rw [ih hkm]
      rfl

/-- One round of greedy unicast delivery: sort remaining counts descending and deliver one
missing subpacket to each of the first `min alpha (#positive)` users (equivalently decrementing the
top `alpha` entries clamped at `0`, then sorting descending). -/
def ucStep (alpha : ℕ) (xs : List ℕ) : List ℕ :=
  (decFirst alpha (xs.mergeSort (· ≥ ·))).mergeSort (· ≥ ·)

theorem ucStep_def (alpha : ℕ) (xs : List ℕ) :
    ucStep alpha xs = (decFirst alpha (xs.mergeSort (· ≥ ·))).mergeSort (· ≥ ·) := by rfl

private theorem balancedList_sorted {K_U total : ℕ} :
    (balancedList K_U total).Pairwise (· ≥ ·) := by
  rw [balancedList, List.pairwise_append]
  refine ⟨List.pairwise_replicate_of_refl, List.pairwise_replicate_of_refl, ?_⟩
  intro a ha b hb
  rw [List.mem_replicate] at ha hb
  rw [ha.2, hb.2]
  omega

private theorem balancedList_mergeSort {K_U total : ℕ} :
    (balancedList K_U total).mergeSort (· ≥ ·) = balancedList K_U total :=
  List.mergeSort_eq_self (r := fun a b : ℕ ↦ a ≥ b) (by simpa using balancedList_sorted)

private theorem pairwise_ge_eq_of_perm {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)) (hp : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil (hp.mem_iff.mp List.mem_cons_self))
    | cons b t₂ =>
      have ha2 : a ∈ b :: t₂ := hp.mem_iff.mp List.mem_cons_self
      have hb1 : b ∈ a :: t₁ := hp.symm.mem_iff.mp List.mem_cons_self
      have hpw₁ := List.pairwise_cons.mp h₁
      have hpw₂ := List.pairwise_cons.mp h₂
      have hab : b ≥ a := by
        rcases List.mem_cons.mp ha2 with rfl | ha_t2
        · exact le_rfl
        · exact hpw₂.1 a ha_t2
      have hba : a ≥ b := by
        rcases List.mem_cons.mp hb1 with rfl | hb_t1
        · exact le_rfl
        · exact hpw₁.1 b hb_t1
      have heq : a = b := le_antisymm hab hba
      subst heq
      congr 1
      exact ih hpw₁.2 hpw₂.2 ((List.perm_cons a).mp hp)

private theorem mergeSort_ge_eq_of_perm_sorted {l₁ l₂ : List ℕ}
    (h₂ : l₂.Pairwise (· ≥ ·)) (hp : l₁.Perm l₂) :
    l₁.mergeSort (· ≥ ·) = l₂ := by
  have hsort : (l₁.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
    simpa using List.pairwise_mergeSort' (r := fun a b : ℕ ↦ a ≥ b) l₁
  have hperm : (l₁.mergeSort (· ≥ ·)).Perm l₂ := (List.mergeSort_perm l₁ _).trans hp
  exact pairwise_ge_eq_of_perm hsort h₂ hperm

private theorem perm_replicate_append_replicate {a b c v : ℕ} (h : a + b = c) :
    List.replicate a v ++ List.replicate b v = List.replicate c v := by
  subst h
  exact (List.replicate_add a b v).symm

private theorem ucStep_balancedList {alpha K_U total : ℕ} (hK : 0 < K_U) :
    ucStep alpha (balancedList K_U total) =
      balancedList K_U (total - min total (min K_U alpha)) := by
  rw [ucStep_def, balancedList_mergeSort]
  set q := total / K_U
  set r := total % K_U
  have hrlt : r < K_U := Nat.mod_lt total hK
  have htot : total = K_U * q + r := (Nat.div_add_mod total K_U).symm
  by_cases htm : total < min K_U alpha
  · have hltK : total < K_U := lt_of_lt_of_le htm (min_le_left _ _)
    have hq0 : q = 0 := Nat.div_eq_of_lt hltK
    have hrt : r = total := Nat.mod_eq_of_lt hltK
    have hm1 : min total (min K_U alpha) = total := min_eq_left (le_of_lt htm)
    rw [hm1, Nat.sub_self, balancedList_zero]
    simp only [balancedList, q, r, hq0, hrt]
    have ha : (List.replicate total (0 + 1)).length ≤ alpha := by
      simp only [List.length_replicate]
      exact le_of_lt (lt_of_lt_of_le htm (min_le_right _ _))
    rw [decFirst_append_ge ha, List.length_replicate]
    have hmap : (List.replicate total (0 + 1)).map (· - 1) = List.replicate total 0 := by
      simp [List.map_replicate]
    have hdec0 : decFirst (alpha - total) (List.replicate (K_U - total) 0) =
        List.replicate (K_U - total) 0 := by
      by_cases hrem : alpha - total ≤ K_U - total
      · rw [decFirst_replicate hrem, Nat.zero_sub,
          perm_replicate_append_replicate (show (alpha - total) + (K_U - total - (alpha - total)) =
            K_U - total by omega)]
      · have hle : (List.replicate (K_U - total) 0).length ≤ alpha - total := by
          simp only [List.length_replicate]
          omega
        have h' := decFirst_append_ge (l₁ := List.replicate (K_U - total) 0) (l₂ := []) hle
        rw [List.append_nil] at h'
        rw [h', List.length_replicate, decFirst, List.append_nil, List.map_replicate]
    rw [hmap, hdec0, perm_replicate_append_replicate (show total + (K_U - total) = K_U by omega)]
    exact List.mergeSort_eq_self (r := fun a b : ℕ ↦ a ≥ b)
      (by simp only [List.pairwise_replicate_of_refl])
  · have hmle : min K_U alpha ≤ total := le_of_not_gt htm
    have hm_eq : min total (min K_U alpha) = min K_U alpha := min_eq_right hmle
    rw [hm_eq]
    set m := min K_U alpha
    have hmK : m ≤ K_U := min_le_left _ _
    have hma : m ≤ alpha := min_le_right _ _
    by_cases hmr : m ≤ r
    · have ha_dec : decFirst alpha (balancedList K_U total) =
          decFirst m (balancedList K_U total) := by
        by_cases hmKa : K_U ≤ alpha
        · have hmEq : m = K_U := min_eq_left hmKa
          have hlen1 : (balancedList K_U total).length ≤ alpha := by
            simp only [balancedList, List.length_append, List.length_replicate]
            omega
          have hlen2 : (balancedList K_U total).length ≤ K_U := by
            simp only [balancedList, List.length_append, List.length_replicate]
            omega
          have h1 := decFirst_append_ge (l₂ := []) hlen1
          have h2 := decFirst_append_ge (l₂ := []) hlen2
          simp only [List.append_nil] at h1 h2
          rw [hmEq, h1, h2]
          simp [decFirst]
        · have hmEq : m = alpha := min_eq_right (le_of_lt (lt_of_not_ge hmKa))
          rw [hmEq]
      rw [ha_dec, balancedList, decFirst_append_le (by simpa using hmr), decFirst_replicate hmr]
      have hnew : total - m = K_U * q + (r - m) := by omega
      have hrsub : (total - m) % K_U = r - m := by
        rw [hnew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hqsub : (total - m) / K_U = q := by
        rw [hnew, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega), add_zero]
      have hperm :
          List.Perm
            ((List.replicate m (q + 1 - 1) ++ List.replicate (r - m) (q + 1)) ++
              List.replicate (K_U - r) q)
            (balancedList K_U (total - m)) := by
        rw [balancedList, hrsub, hqsub]
        simp only [Nat.add_sub_cancel]
        have hcomm :
            List.Perm
              ((List.replicate m q ++ List.replicate (r - m) (q + 1)) ++
                List.replicate (K_U - r) q)
              (List.replicate (r - m) (q + 1) ++
                (List.replicate m q ++ List.replicate (K_U - r) q)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm_assoc (List.replicate m q)
              (List.replicate (r - m) (q + 1)) (List.replicate (K_U - r) q))
        rwa [perm_replicate_append_replicate (show m + (K_U - r) = K_U - (r - m) by omega)]
          at hcomm
      exact mergeSort_ge_eq_of_perm_sorted balancedList_sorted hperm
    · have hrm : r < m := lt_of_not_ge hmr
      have hqpos : 1 ≤ q := by
        by_contra hq0
        have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq0
        have hlt : total < m := by
          rw [htot, hqzero, mul_zero, zero_add]
          exact hrm
        exact absurd hlt (not_lt_of_ge hmle)
      have ha_dec : decFirst alpha (balancedList K_U total) =
          decFirst m (balancedList K_U total) := by
        by_cases hmKa : K_U ≤ alpha
        · have hmEq : m = K_U := min_eq_left hmKa
          have hlen1 : (balancedList K_U total).length ≤ alpha := by
            simp only [balancedList, List.length_append, List.length_replicate]
            omega
          have hlen2 : (balancedList K_U total).length ≤ K_U := by
            simp only [balancedList, List.length_append, List.length_replicate]
            omega
          have h1 := decFirst_append_ge (l₂ := []) hlen1
          have h2 := decFirst_append_ge (l₂ := []) hlen2
          simp only [List.append_nil] at h1 h2
          rw [hmEq, h1, h2]
          simp [decFirst]
        · have hmEq : m = alpha := min_eq_right (le_of_lt (lt_of_not_ge hmKa))
          rw [hmEq]
      rw [ha_dec, balancedList, decFirst_append_ge (by simp; omega)]
      simp only [List.length_replicate, List.map_replicate, Nat.add_sub_cancel]
      rw [decFirst_replicate (by omega)]
      have hnew : total - m = K_U * (q - 1) + (K_U - (m - r)) := by
        calc total - m = K_U * q + r - m := by rw [htot]
          _ = K_U * (q - 1 + 1) + r - m := by rw [Nat.sub_add_cancel hqpos]
          _ = K_U * (q - 1) + K_U + r - m := by rw [Nat.mul_add, Nat.mul_one]
          _ = K_U * (q - 1) + (K_U - (m - r)) := by omega
      have hrsub : (total - m) % K_U = K_U - (m - r) := by
        rw [hnew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hqsub : (total - m) / K_U = q - 1 := by
        rw [hnew, Nat.mul_add_div hK, Nat.div_eq_of_lt (by omega), add_zero]
      have hbal_eq : balancedList K_U (total - m) =
          List.replicate (K_U - (m - r)) q ++ List.replicate (m - r) (q - 1) := by
        rw [balancedList, hrsub, hqsub, Nat.sub_add_cancel hqpos]
        congr 2
        omega
      have hperm :
          List.Perm
            (List.replicate r q ++ (List.replicate (m - r) (q - 1) ++
              List.replicate (K_U - r - (m - r)) q))
            (balancedList K_U (total - m)) := by
        rw [hbal_eq]
        have hcomm :
            List.Perm
              (List.replicate r q ++ (List.replicate (m - r) (q - 1) ++
                List.replicate (K_U - r - (m - r)) q))
              (List.replicate r q ++ (List.replicate (K_U - r - (m - r)) q ++
                List.replicate (m - r) (q - 1))) :=
          List.Perm.append_left _ List.perm_append_comm
        have hassoc :
            List.replicate r q ++ (List.replicate (K_U - r - (m - r)) q ++
              List.replicate (m - r) (q - 1)) =
              List.replicate (K_U - (m - r)) q ++ List.replicate (m - r) (q - 1) := by
          rw [← List.append_assoc,
            perm_replicate_append_replicate (show r + (K_U - r - (m - r)) = K_U - (m - r) by omega)]
        exact hassoc ▸ hcomm
      exact mergeSort_ge_eq_of_perm_sorted balancedList_sorted hperm

private theorem iterate_ucStep_balancedList {alpha K_U : ℕ} (hK : 0 < K_U) :
    ∀ t total : ℕ,
      Nat.iterate (ucStep alpha) t (balancedList K_U total) =
        balancedList K_U (total - t * min K_U alpha) := by
  intro t
  induction t with
  | zero =>
    intro total
    simp
  | succ t ih =>
    intro total
    rw [Function.iterate_succ_apply, ucStep_balancedList hK, ih]
    congr 1
    by_cases h : total ≤ min K_U alpha
    · have h1 : total - min total (min K_U alpha) = 0 := by omega
      have h2 : total - (t + 1) * min K_U alpha = 0 := by
        have : min K_U alpha ≤ (t + 1) * min K_U alpha :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
        omega
      rw [h1, h2, Nat.zero_sub]
    · have h1 : min total (min K_U alpha) = min K_U alpha :=
        min_eq_right (le_of_lt (lt_of_not_ge h))
      rw [h1, Nat.sub_sub, add_mul, one_mul, add_comm]

private theorem sum_balancedList {K_U total : ℕ} (hK : 0 < K_U) :
    (balancedList K_U total).sum = total := by
  rw [balancedList, List.sum_append, List.sum_replicate, List.sum_replicate]
  simp only [smul_eq_mul]
  have hr : total % K_U ≤ K_U := le_of_lt (Nat.mod_lt total hK)
  calc (total % K_U) * (total / K_U + 1) + (K_U - total % K_U) * (total / K_U)
      = K_U * (total / K_U) + total % K_U := by
          rw [mul_add, mul_one, add_assoc, add_comm (total % K_U), ← add_assoc, ← add_mul,
            Nat.add_sub_cancel' hr]
    _ = total := Nat.div_add_mod total K_U

/-- Greedy unicast delivery starting from `K_U` users each needing `M` subpackets empties all
missing subpackets in exact `⌈(K_U * M : ℝ) / min K_U alpha⌉₊` transmissions, and no fewer. -/
theorem ucRounds_eq_ceil {alpha K_U M : ℕ} (hK : 0 < K_U) (ha : 0 < alpha) :
    (Nat.iterate (ucStep alpha) ⌈((K_U * M : ℕ) : ℝ) / (min (K_U : ℝ) (alpha : ℝ))⌉₊
      (List.replicate K_U M)).sum = 0 ∧
    ∀ t < ⌈((K_U * M : ℕ) : ℝ) / (min (K_U : ℝ) (alpha : ℝ))⌉₊,
      0 < (Nat.iterate (ucStep alpha) t (List.replicate K_U M)).sum := by
  have hm : 0 < min K_U alpha := lt_min hK ha
  have hceil : ⌈((K_U * M : ℕ) : ℝ) / (min (K_U : ℝ) (alpha : ℝ))⌉₊ =
      (K_U * M + min K_U alpha - 1) / min K_U alpha := by
    rw [← Nat.cast_min]
    exact Nat.ceil_div_eq_add_sub_one_div (K_U * M) (min K_U alpha)
  rw [← balancedList_mul K_U M hK]
  constructor
  · rw [iterate_ucStep_balancedList hK, sum_balancedList hK, hceil]
    have hmul : K_U * M ≤ ((K_U * M + min K_U alpha - 1) / min K_U alpha) * min K_U alpha := by
      have hrem : (K_U * M + min K_U alpha - 1) % min K_U alpha < min K_U alpha :=
        Nat.mod_lt _ hm
      have hsum := Nat.div_add_mod (K_U * M + min K_U alpha - 1) (min K_U alpha)
      rw [mul_comm] at hsum
      omega
    exact Nat.sub_eq_zero_of_le hmul
  · intro t ht
    rw [iterate_ucStep_balancedList hK, sum_balancedList hK]
    rw [hceil] at ht
    have hlt : t * min K_U alpha < K_U * M := by
      have ht1 : t + 1 ≤ (K_U * M + min K_U alpha - 1) / min K_U alpha := ht
      have hmul := Nat.mul_le_mul_right (min K_U alpha) ht1
      have hle := Nat.div_mul_le_self (K_U * M + min K_U alpha - 1) (min K_U alpha)
      have h2 : (t + 1) * min K_U alpha ≤ K_U * M + min K_U alpha - 1 := le_trans hmul hle
      rw [add_mul, one_mul] at h2
      omega
    exact Nat.sub_pos_of_lt hlt

end GreedyUnicast

end

end Papers.arxiv_2304_11623
