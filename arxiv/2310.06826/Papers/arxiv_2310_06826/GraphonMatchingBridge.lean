module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.CriticalEdges

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Symmetric Slot Allocation and Perfect-Matching Extension on Complete Graphs

Combinatorial slot-allocation and matching-extension infrastructure for the finite-to-graphon
direction of `Remark 6` (`ECs_AP_cliques.tex`):

- `allocCount`, `SlotPairIdx`, `slotSumMap`, `card_slotLabel_eq`: symmetric integer slot counts
  with even diagonal buckets, canonical pairing into `Fin k₁ × Fin q`, and exact cardinality
  accounting.
- `exists_perfectMatching_extending_dirPairs`: converts disjoint directed edge families between
  paired subparts `B' i (σ i x)` and `B' j (σ j y)` into a matching `μ₀` in `K_{2M}` and extends
  it arbitrarily on `ExcVerts` to a perfect matching `μ`, preserving exact edge-label membership
  for all vertices covered by `μ₀`.
-/

public section

namespace Papers.arxiv_2310_06826

open Finset SimpleGraph

/-! ### Symmetric Slot Allocation and Canonical Slot Pairing -/

/-- Symmetric integer slot allocation `cnt i j t ≤ k₁ * q * T i j t` with even diagonal counts. -/
noncomputable def allocCount {k₁ m : ℕ} (q : ℕ) (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (i j : Fin k₁) (t : Fin m) : ℕ :=
  if i = j then 2 * ⌊(k₁ : ℝ) * (q : ℝ) * T i j t / 2⌋₊
  else if i < j then ⌊(k₁ : ℝ) * (q : ℝ) * T i j t⌋₊
  else ⌊(k₁ : ℝ) * (q : ℝ) * T j i t⌋₊

theorem allocCount_symm {k₁ m : ℕ} (q : ℕ) (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (i j : Fin k₁) (t : Fin m) : allocCount q T j i t = allocCount q T i j t := by
  dsimp only [allocCount]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h.ne', h, not_lt.mpr h.le]
  · rfl
  · simp [h.ne, h.ne', h, not_lt.mpr h.le]

theorem allocCount_diag_even {k₁ m : ℕ} (q : ℕ) (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (i : Fin k₁) (t : Fin m) : allocCount q T i i t = 2 * (allocCount q T i i t / 2) := by
  simp [allocCount, Nat.mul_div_right _ (by decide : 0 < 2)]

theorem pos_of_allocCount_pos {k₁ q m : ℕ} (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (hTsymm : ∀ i j t, T j i t = T i j t) {i j : Fin k₁} {t : Fin m}
    (hpos : 0 < allocCount q T i j t) : 0 < T i j t := by
  have hfl : ∀ x : ℝ, 0 < ⌊x⌋₊ → 0 < x := fun x hx ↦ by
    by_contra hnot
    rw [Nat.floor_of_nonpos (not_lt.mp hnot)] at hx
    omega
  have hmul : ∀ a b : ℝ, 0 ≤ a → 0 < a * b → 0 < b := fun a b ha hab ↦
    pos_of_mul_pos_right hab ha
  dsimp only [allocCount] at hpos
  split_ifs at hpos with hij hlt
  · have hpos' : 0 < ⌊(k₁ : ℝ) * (q : ℝ) * T i j t / 2⌋₊ := by omega
    exact hmul ((k₁ : ℝ) * (q : ℝ)) (T i j t) (by positivity)
      (by linarith [hfl ((k₁ : ℝ) * (q : ℝ) * T i j t / 2) hpos'])
  · exact hmul ((k₁ : ℝ) * (q : ℝ)) (T i j t) (by positivity)
      (hfl ((k₁ : ℝ) * (q : ℝ) * T i j t) hpos)
  · rw [← hTsymm i j t]
    exact hmul ((k₁ : ℝ) * (q : ℝ)) (T j i t) (by positivity)
      (hfl ((k₁ : ℝ) * (q : ℝ) * T j i t) hpos)

theorem cast_allocCount_le {k₁ q m : ℕ} (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (hT0 : ∀ i j t, 0 ≤ T i j t) (hTsymm : ∀ i j t, T j i t = T i j t)
    (i j : Fin k₁) (t : Fin m) :
    (allocCount q T i j t : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) * T i j t := by
  have hkqn : (0 : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := by positivity
  dsimp only [allocCount]
  split_ifs with hij hlt
  · have hle := Nat.floor_le (div_nonneg (mul_nonneg hkqn (hT0 i j t)) (by norm_num : (0 : ℝ) ≤ 2))
    push_cast; linarith
  · exact Nat.floor_le (mul_nonneg hkqn (hT0 i j t))
  · rw [← hTsymm i j t]; exact Nat.floor_le (mul_nonneg hkqn (hT0 j i t))

theorem sum_allocCount_le {k₁ q m : ℕ} (hk₁ : 1 ≤ k₁) (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (hT0 : ∀ i j t, 0 ≤ T i j t) (hTsymm : ∀ i j t, T j i t = T i j t)
    (hTsum : ∀ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, T i j t = 1 / (k₁ : ℝ))
    (i : Fin k₁) : ∑ jt : Fin k₁ × Fin m, allocCount q T i jt.1 jt.2 ≤ q := by
  have hle : (∑ jt : Fin k₁ × Fin m, (allocCount q T i jt.1 jt.2 : ℝ)) ≤ (q : ℝ) := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : Fin k₁, ∑ t : Fin m, (allocCount q T i j t : ℝ)
        ≤ ∑ j : Fin k₁, ∑ t : Fin m, (k₁ : ℝ) * (q : ℝ) * T i j t :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦
            cast_allocCount_le T hT0 hTsymm i j t
      _ = (k₁ : ℝ) * (q : ℝ) * ∑ j : Fin k₁, ∑ t : Fin m, T i j t := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = (k₁ : ℝ) * (q : ℝ) * (1 / (k₁ : ℝ)) := by rw [hTsum i]
      _ = (q : ℝ) := by
          have hkpos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
          field_simp
  exact_mod_cast hle

theorem q_sub_sum_allocCount_le {k₁ q m : ℕ} (hk₁ : 1 ≤ k₁) (T : Fin k₁ → Fin k₁ → Fin m → ℝ)
    (hTsymm : ∀ i j t, T j i t = T i j t)
    (hTsum : ∀ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, T i j t = 1 / (k₁ : ℝ))
    (i : Fin k₁) :
    (q : ℝ) - ∑ jt : Fin k₁ × Fin m, (allocCount q T i jt.1 jt.2 : ℝ) ≤
      ((k₁ : ℝ) + 1) * (m : ℝ) := by
  have hpt : ∀ j : Fin k₁, ∀ t : Fin m,
      (k₁ : ℝ) * (q : ℝ) * T i j t - ((1 : ℝ) + if j = i then 1 else 0) ≤
        (allocCount q T i j t : ℝ) := fun j t ↦ by
    dsimp only [allocCount]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : (k₁ : ℝ) * (q : ℝ) * T i j t <
          (⌊(k₁ : ℝ) * (q : ℝ) * T i j t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [hij.ne, hij.ne', hij, ↓reduceIte]; linarith
    · have h1 : (k₁ : ℝ) * (q : ℝ) * T i i t / 2 <
          (⌊(k₁ : ℝ) * (q : ℝ) * T i i t / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [↓reduceIte]; push_cast; linarith
    · have h1 : (k₁ : ℝ) * (q : ℝ) * T j i t <
          (⌊(k₁ : ℝ) * (q : ℝ) * T j i t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [hji.ne, hji.ne', not_lt.mpr hji.le, ↓reduceIte]
      rw [hTsymm i j t] at h1 ⊢
      linarith
  have hsum_lo : (q : ℝ) - ((k₁ : ℝ) + 1) * (m : ℝ) ≤
      ∑ jt : Fin k₁ × Fin m, (allocCount q T i jt.1 jt.2 : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hconst : ∑ j : Fin k₁, ∑ _t : Fin m, ((1 : ℝ) + if j = i then 1 else 0) =
        ((k₁ : ℝ) + 1) * (m : ℝ) := by
      have hin : ∀ j : Fin k₁, ∑ _t : Fin m, ((1 : ℝ) + if j = i then 1 else 0) =
          (m : ℝ) + if j = i then (m : ℝ) else 0 := fun j ↦ by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        split_ifs <;> ring
      simp_rw [hin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
      ring
    have hmain : ∑ j : Fin k₁, ∑ t : Fin m, (k₁ : ℝ) * (q : ℝ) * T i j t = (q : ℝ) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hTsum i]
      have hkpos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
      field_simp
    calc (q : ℝ) - ((k₁ : ℝ) + 1) * (m : ℝ)
        = (∑ j : Fin k₁, ∑ t : Fin m, (k₁ : ℝ) * (q : ℝ) * T i j t) -
          ∑ j : Fin k₁, ∑ _t : Fin m, ((1 : ℝ) + if j = i then 1 else 0) := by
            rw [hmain, hconst]
      _ = ∑ j : Fin k₁, ∑ t : Fin m,
            ((k₁ : ℝ) * (q : ℝ) * T i j t - ((1 : ℝ) + if j = i then 1 else 0)) := by
            simp_rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin k₁, ∑ t : Fin m, (allocCount q T i j t : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ hpt j t
  linarith

/-- Canonical index type of matched slot pairs across off-diagonal (`i < j`) and diagonal (`i = j`)
allocated buckets. -/
abbrev SlotPairIdx {k₁ m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ) : Type :=
  (Σ (p : {ij : Fin k₁ × Fin k₁ // ij.1 < ij.2}) (t : Fin m), Fin (cnt p.1.1 p.1.2 t)) ⊕
  (Σ (i : Fin k₁) (t : Fin m), Fin (cnt i i t / 2))

/-- Color label `t : Fin m` assigned to a matched slot pair. -/
def slotPairLabel {k₁ m : ℕ} {cnt : Fin k₁ → Fin k₁ → Fin m → ℕ} : SlotPairIdx cnt → Fin m
  | .inl ⟨_, t, _⟩ => t
  | .inr ⟨_, t, _⟩ => t

/-- First component `j` of a matched slot pair when viewed from endpoint `b : Bool`. -/
def slotPairCoarse {k₁ m : ℕ} {cnt : Fin k₁ → Fin k₁ → Fin m → ℕ} :
    SlotPairIdx cnt → Bool → Fin k₁
  | .inl ⟨⟨⟨i, _⟩, _⟩, _, _⟩, false => i
  | .inl ⟨⟨⟨_, j⟩, _⟩, _, _⟩, true => j
  | .inr ⟨i, _, _⟩, _ => i

theorem pos_cnt_of_slotPairIdx {k₁ m : ℕ} {cnt : Fin k₁ → Fin k₁ → Fin m → ℕ}
    (p : SlotPairIdx cnt) :
    0 < cnt (slotPairCoarse p false) (slotPairCoarse p true) (slotPairLabel p) := by
  rcases p with ⟨⟨⟨i, j⟩, _⟩, t, r⟩ | ⟨i, t, r⟩
  · exact Fin.pos r
  · have hr := Fin.pos r; dsimp [slotPairCoarse, slotPairLabel]; omega

private def slotBucket {k₁ m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2)) :
    SlotPairIdx cnt × Bool → Σ i : Fin k₁, Σ jt : Fin k₁ × Fin m, Fin (cnt i jt.1 jt.2)
  | (.inl ⟨⟨⟨i, j⟩, _⟩, t, r⟩, false) => ⟨i, (j, t), r⟩
  | (.inl ⟨⟨⟨i, j⟩, _⟩, t, r⟩, true) =>
      ⟨j, (i, t), ⟨r.val, (hsymm i j t).symm ▸ r.isLt⟩⟩
  | (.inr ⟨i, t, r⟩, false) =>
      ⟨i, (i, t), ⟨2 * r.val, by
        have h : r.val < cnt i i t / 2 := r.isLt
        have hev := heven i t
        calc 2 * r.val < 2 * (cnt i i t / 2) := by omega
          _ = cnt i i t := hev.symm⟩⟩
  | (.inr ⟨i, t, r⟩, true) =>
      ⟨i, (i, t), ⟨2 * r.val + 1, by
        have h : r.val < cnt i i t / 2 := r.isLt
        have hev := heven i t
        calc 2 * r.val + 1 < 2 * (cnt i i t / 2) := by omega
          _ = cnt i i t := hev.symm⟩⟩

private theorem slotBucket_bijective {k₁ m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2)) :
    Function.Bijective (slotBucket cnt hsymm heven) := by
  let inv : (Σ i : Fin k₁, Σ jt : Fin k₁ × Fin m, Fin (cnt i jt.1 jt.2)) →
      SlotPairIdx cnt × Bool := fun ⟨i, ⟨j, t⟩, r⟩ ↦
    if hij : i < j then (.inl ⟨⟨(i, j), hij⟩, t, r⟩, false)
    else if hji : j < i then
      (.inl ⟨⟨(j, i), hji⟩, t, ⟨r.val, (hsymm j i t) ▸ r.isLt⟩⟩, true)
    else
      let r' : Fin (cnt i i t / 2) := ⟨r.val / 2, by
        have hi : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        have hlt : r.val < cnt i j t := r.isLt
        have hcnt : cnt i j t = cnt i i t := congrArg (fun a ↦ cnt i a t) hi.symm
        have hlt' : r.val < cnt i i t := hlt.trans_eq hcnt
        have hev : cnt i i t = 2 * (cnt i i t / 2) := heven i t
        omega⟩
      (.inr ⟨i, t, r'⟩, decide (r.val % 2 = 1))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨p, b⟩
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, t, r⟩ | ⟨i, t, r⟩ <;> cases b
    · dsimp only [slotBucket, inv]; simp only [hij, ↓reduceDIte]
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      dsimp only [slotBucket, inv]; simp only [hnot, hij, ↓reduceDIte]
    · have hnot : ¬ i < i := lt_irrefl i
      have hmod : decide ((2 * r.val) % 2 = 1) = false := decide_eq_false (by omega)
      dsimp only [slotBucket, inv]; simp only [hnot, ↓reduceDIte, hmod]
      congr 1; apply congrArg Sum.inr; congr 1; congr 1
      apply Fin.ext; dsimp only; omega
    · have hnot : ¬ i < i := lt_irrefl i
      have hmod : decide ((2 * r.val + 1) % 2 = 1) = true := decide_eq_true (by omega)
      dsimp only [slotBucket, inv]; simp only [hnot, ↓reduceDIte, hmod]
      congr 1; apply congrArg Sum.inr; congr 1; congr 1
      apply Fin.ext; dsimp only; omega
  · rintro ⟨i, ⟨j, t⟩, r⟩
    dsimp only [inv]
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte, slotBucket]
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceDIte, slotBucket]
      · have hi : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst hi
        simp only [hij, ↓reduceDIte]
        by_cases hmod : r.val % 2 = 1
        · have hd : decide (r.val % 2 = 1) = true := decide_eq_true hmod
          simp only [hd, slotBucket]
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
          dsimp only; omega
        · have hd : decide (r.val % 2 = 1) = false := decide_eq_false hmod
          simp only [hd, slotBucket]
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
          dsimp only; omega

private noncomputable def bucketEquiv {k₁ q m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q) (i : Fin k₁) :
    (Σ jt : Fin k₁ × Fin m, Fin (cnt i jt.1 jt.2)) ↪ Fin q :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa [Fintype.card_sigma, Fintype.card_fin] using hsum i))

/-- Canonical injective map embedding `SlotPairIdx cnt × Bool` into `Fin k₁ × Fin q`. -/
noncomputable def slotSumMap {k₁ q m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hsum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q)
    (pb : SlotPairIdx cnt × Bool) : Fin k₁ × Fin q :=
  let s := slotBucket cnt hsymm heven pb
  (s.1, bucketEquiv cnt hsum s.1 s.2)

theorem slotSumMap_injective {k₁ q m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hsum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q) :
    Function.Injective (slotSumMap cnt hsymm heven hsum) := by
  intro pb₁ pb₂ heq
  have hfst : (slotBucket cnt hsymm heven pb₁).1 = (slotBucket cnt hsymm heven pb₂).1 :=
    (Prod.ext_iff.mp heq).1
  have hsnd : bucketEquiv cnt hsum (slotBucket cnt hsymm heven pb₁).1
      (slotBucket cnt hsymm heven pb₁).2 =
      bucketEquiv cnt hsum (slotBucket cnt hsymm heven pb₂).1
        (slotBucket cnt hsymm heven pb₂).2 :=
    (Prod.ext_iff.mp heq).2
  have hb_eq : slotBucket cnt hsymm heven pb₁ = slotBucket cnt hsymm heven pb₂ := by
    rcases hs₁ : slotBucket cnt hsymm heven pb₁ with ⟨i₁, s₁⟩
    rcases hs₂ : slotBucket cnt hsymm heven pb₂ with ⟨i₂, s₂⟩
    rw [hs₁, hs₂] at hfst hsnd
    dsimp only at hfst hsnd
    subst hfst
    exact Sigma.ext rfl (heq_of_eq ((bucketEquiv cnt hsum i₁).injective hsnd))
  exact (slotBucket_bijective cnt hsymm heven).1 hb_eq

theorem slotSumMap_fst_eq {k₁ q m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hsum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q)
    (p : SlotPairIdx cnt) (b : Bool) :
    (slotSumMap cnt hsymm heven hsum (p, b)).1 = slotPairCoarse p b := by
  rcases p with ⟨⟨⟨i, j⟩, hij⟩, t, r⟩ | ⟨i, t, r⟩ <;> cases b <;>
    dsimp only [slotSumMap, slotBucket, slotPairCoarse]

private theorem slotPairLabel_eq_slotBucket_label {k₁ m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (p : SlotPairIdx cnt) (b : Bool) :
    slotPairLabel p = (slotBucket cnt hsymm heven (p, b)).2.1.2 := by
  rcases p with ⟨⟨⟨i, j⟩, hij⟩, t, r⟩ | ⟨i, t, r⟩ <;> cases b <;> rfl

theorem two_mul_card_slotPairIdx_eq {k₁ m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2)) :
    2 * Fintype.card (SlotPairIdx cnt) =
      ∑ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, cnt i j t := by
  have h1 : Fintype.card (SlotPairIdx cnt × Bool) =
      Fintype.card (Σ i : Fin k₁, Σ jt : Fin k₁ × Fin m, Fin (cnt i jt.1 jt.2)) :=
    Fintype.card_of_bijective (slotBucket_bijective cnt hsymm heven)
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at h1
  simpa [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_prod_type] using h1

theorem card_slotLabel_eq {k₁ q m : ℕ} (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hsymm : ∀ i j t, cnt j i t = cnt i j t)
    (heven : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hsum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q)
    (i : Fin k₁) (t : Fin m) :
    ((Finset.univ : Finset (SlotPairIdx cnt × Bool)).filter fun pb ↦
      (slotSumMap cnt hsymm heven hsum pb).1 = i ∧ slotPairLabel pb.1 = t).card =
      ∑ j : Fin k₁, cnt i j t := by
  classical
  have hbij := slotBucket_bijective cnt hsymm heven
  let S := Finset.univ.filter fun x : Σ i' : Fin k₁, Σ jt : Fin k₁ × Fin m, Fin (cnt i' jt.1 jt.2) ↦
    x.1 = i ∧ x.2.1.2 = t
  have hcard1 : ((Finset.univ : Finset (SlotPairIdx cnt × Bool)).filter fun pb ↦
      (slotSumMap cnt hsymm heven hsum pb).1 = i ∧ slotPairLabel pb.1 = t).card = S.card := by
    refine Finset.card_bij (fun pb _ ↦ slotBucket cnt hsymm heven pb)
      (fun pb hpb ↦ ?_) (fun _ _ _ _ h ↦ hbij.1 h) (fun x hx ↦ ?_)
    · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hpb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
      rw [← h2]; exact (slotPairLabel_eq_slotBucket_label cnt hsymm heven pb.1 pb.2).symm
    · obtain ⟨y, hy⟩ := hbij.2 x
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hy⟩
      · change (slotBucket cnt hsymm heven y).1 = i; rwa [hy]
      · rw [slotPairLabel_eq_slotBucket_label cnt hsymm heven y.1 y.2, hy]; exact h2
  have hcard2 : S.card = Fintype.card (Σ j : Fin k₁, Fin (cnt i j t)) := by
    refine Finset.card_bij (fun x hx ↦ ⟨x.2.1.1, ⟨x.2.2.val, by
        have hx' := (Finset.mem_filter.mp hx).2
        rcases x with ⟨i', ⟨j', t'⟩, r'⟩
        dsimp only at hx' ⊢
        rcases hx' with ⟨rfl, rfl⟩
        exact r'.isLt⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun ⟨j, r⟩ _ ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      rcases x₁ with ⟨i₁, ⟨j₁, t₁⟩, r₁⟩
      rcases x₂ with ⟨i₂, ⟨j₂, t₂⟩, r₂⟩
      dsimp only at h1 h2 heq
      obtain ⟨hi1, ht1⟩ := h1
      obtain ⟨hi2, ht2⟩ := h2
      subst hi1; subst ht1
      have hi2' : i₁ = i₂ := hi2.symm
      have ht2' : t₁ = t₂ := ht2.symm
      subst hi2'; subst ht2'
      have hj : j₁ = j₂ := (Sigma.mk.inj_iff.mp heq).1
      subst hj
      have hr : r₁ = r₂ := by
        have hheq := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        exact Fin.ext (congrArg Fin.val hheq)
      subst hr; rfl
    · exact ⟨⟨i, (j, t), r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
  rw [hcard1, hcard2, Fintype.card_sigma]
  simp [Fintype.card_fin]

/-! ### Extending Disjoint Directed Pair Matchings to a Perfect Matching -/

private def subgraphFromFinset {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : (⊤ : SimpleGraph (Fin N)).Subgraph where
  verts := {v : Fin N | ∃ e ∈ E, v ∈ e}
  Adj u v := s(u, v) ∈ E
  adj_sub h := by rintro rfl; exact hE _ h (Sym2.mk_isDiag_iff.mpr rfl)
  edge_vert {u v} h := ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

private theorem subgraphFromFinset_edgeSet {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : (subgraphFromFinset E hE).edgeSet = (E : Set (Sym2 (Fin N))) := by
  ext e; induction e using Sym2.ind; rfl

private theorem subgraphFromFinset_isMatching {N : ℕ} (E : Finset (Sym2 (Fin N)))
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v : Fin N, v ∈ e₁ → v ∉ e₂) :
    (subgraphFromFinset E hE).IsMatching := by
  have aux : ∀ v w : Fin N, s(v, w) ∈ E → ∃! y, s(v, y) ∈ E := fun v w hvw ↦
    ⟨w, hvw, fun y hy ↦ by
      by_contra hyw
      have hvwNe : v ≠ w := Sym2.mk_isDiag_iff.not.mpr (hE _ hvw)
      have hne : s(v, y) ≠ s(v, w) := fun h ↦
        (Sym2.eq_iff.mp h).elim (fun ⟨_, rfl⟩ ↦ hyw rfl) (fun ⟨rfl, rfl⟩ ↦ hvwNe rfl)
      exact hdisj _ hy _ hvw hne v (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩
  rintro v ⟨e, heE, hve⟩
  induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact aux v b heE
    · exact aux v a (Sym2.eq_swap ▸ heE)

/-- Given disjoint vertex subparts `B' i x ⊆ Fin (2 * M)`, a permutation family `σ`, an injective
slot pairing `slotMap : P_idx × Bool → Fin k₁ × Fin q`, and disjoint directed-edge matchings
`dirPairs p ⊆ B' (slot (p, false)) ×ˢ B' (slot (p, true))`, produces a perfect matching `μ` on
`Fin (2 * M)` whose uncovered-by-`μ₀` set `ExcVerts` has size `2 * M - 2 * ∑ p, #(dirPairs p)`
and such that every `w ∈ Fin (2 * M) \ ExcVerts` belongs to a unique `slotMap (p, b)` block and
is matched inside `dirPairs p`. -/
theorem exists_perfectMatching_extending_dirPairs {M k₁ q : ℕ}
    {P_idx : Type*} [Fintype P_idx]
    (B' : Fin k₁ → Fin q → Finset (Fin (2 * M)))
    (hB'_disj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B' i x) (B' j y))
    (σ : Fin k₁ → Equiv.Perm (Fin q))
    (slotMap : P_idx × Bool → Fin k₁ × Fin q)
    (hslotInj : Function.Injective slotMap)
    (dirPairs : P_idx → Finset (Fin (2 * M) × Fin (2 * M)))
    (hdp_mem : ∀ p, ∀ uv ∈ dirPairs p,
      uv.1 ∈ B' (slotMap (p, false)).1 (σ (slotMap (p, false)).1 (slotMap (p, false)).2) ∧
      uv.2 ∈ B' (slotMap (p, true)).1 (σ (slotMap (p, true)).1 (slotMap (p, true)).2))
    (hdp_inj₁ : ∀ p, Set.InjOn Prod.fst (dirPairs p : Set (Fin (2 * M) × Fin (2 * M))))
    (hdp_inj₂ : ∀ p, Set.InjOn Prod.snd (dirPairs p : Set (Fin (2 * M) × Fin (2 * M)))) :
    ∃ (μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph) (hμ : μ.IsPerfectMatching)
      (ExcVerts : Finset (Fin (2 * M))),
      ExcVerts.card = 2 * M - 2 * ∑ p : P_idx, (dirPairs p).card ∧
      (∀ w : Fin (2 * M), w ∉ ExcVerts → ∃ (p : P_idx) (b : Bool),
        w ∈ B' (slotMap (p, b)).1 (σ (slotMap (p, b)).1 (slotMap (p, b)).2)) ∧
      ∀ (p : P_idx) (b : Bool) (w : Fin (2 * M)),
        w ∈ B' (slotMap (p, b)).1 (σ (slotMap (p, b)).1 (slotMap (p, b)).2) →
        w ∉ ExcVerts →
        ∃ uv ∈ dirPairs p,
          (matchedEdge hμ w : Sym2 (Fin (2 * M))) = s(uv.1, uv.2) ∧
          (b = false → w = uv.1) ∧ (b = true → w = uv.2) := by
  classical
  let slotB : P_idx × Bool → Finset (Fin (2 * M)) := fun pb ↦
    B' (slotMap pb).1 (σ (slotMap pb).1 (slotMap pb).2)
  have hslotB_disj : ∀ pb₁ pb₂, pb₁ ≠ pb₂ → Disjoint (slotB pb₁) (slotB pb₂) := by
    intro pb₁ pb₂ hne
    refine hB'_disj _ _ _ _ fun heq ↦ hne (hslotInj ?_)
    have hfst : (slotMap pb₁).1 = (slotMap pb₂).1 := (Prod.ext_iff.mp heq).1
    have hsnd := (Prod.ext_iff.mp heq).2
    dsimp only at hsnd
    refine Prod.ext hfst ((σ (slotMap pb₂).1).injective ?_)
    have heq1 : σ (slotMap pb₁).1 (slotMap pb₁).2 = σ (slotMap pb₂).1 (slotMap pb₁).2 := by
      rw [hfst]
    exact heq1.symm.trans hsnd
  let Ep : P_idx → Finset (Sym2 (Fin (2 * M))) := fun p ↦
    (dirPairs p).image fun uv ↦ s(uv.1, uv.2)
  let E₀ : Finset (Sym2 (Fin (2 * M))) := Finset.univ.biUnion Ep
  have hEp_diag : ∀ p, ∀ e ∈ Ep p, ¬ e.IsDiag := by
    rintro p e he
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp he
    have hm := hdp_mem p uv huv
    have hdis := hslotB_disj (p, false) (p, true) (by simp)
    exact Sym2.mk_isDiag_iff.not.mpr fun heq ↦
      Finset.disjoint_left.mp hdis hm.1 (heq ▸ hm.2)
  have hEp_card : ∀ p, (Ep p).card = (dirPairs p).card := fun p ↦ by
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
    have h1 := hdp_mem p u₁ hu₁
    have h2 := hdp_mem p u₂ hu₂
    have hdis := hslotB_disj (p, false) (p, true) (by simp)
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hdp_inj₁ p hu₁ hu₂ ha
    · exact (Finset.disjoint_left.mp hdis h1.1 (ha ▸ h2.2)).elim
  have hEp_disj : Set.PairwiseDisjoint (Finset.univ : Finset P_idx) Ep := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp he₂
    have hm1 := hdp_mem p₁ u₁ hu₁
    have hm2 := hdp_mem p₂ u₂ hu₂
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact Finset.disjoint_left.mp (hslotB_disj (p₁, false) (p₂, false)
        (fun h ↦ hne (congrArg Prod.fst h))) hm1.1 (ha ▸ hm2.1)
    · exact Finset.disjoint_left.mp (hslotB_disj (p₁, false) (p₂, true)
        (by simp [hne])) hm1.1 (hb ▸ hm2.2)
  have hE₀_card : E₀.card = ∑ p : P_idx, (dirPairs p).card := by
    rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ hEp_disj (Finset.mem_univ p₁)
      (Finset.mem_univ p₂) hne)]
    exact Finset.sum_congr rfl fun p _ ↦ hEp_card p
  have hE₀_diag : ∀ e ∈ E₀, ¬ e.IsDiag := fun e he ↦ by
    obtain ⟨p, _, hep⟩ := Finset.mem_biUnion.mp he
    exact hEp_diag p e hep
  have hE₀_disj : ∀ e₁ ∈ E₀, ∀ e₂ ∈ E₀, e₁ ≠ e₂ → ∀ w : Fin (2 * M), w ∈ e₁ → w ∉ e₂ := by
    intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
    obtain ⟨p₁, _, hp₁⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨p₂, _, hp₂⟩ := Finset.mem_biUnion.mp he₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hp₂
    have hm1 := hdp_mem p₁ u₁ hu₁
    have hm2 := hdp_mem p₂ u₂ hu₂
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h2 | h2
    · have hp : p₁ = p₂ := by
        by_contra hnp
        exact Finset.disjoint_left.mp (hslotB_disj (p₁, false) (p₂, false) (by simp [hnp]))
          hm1.1 (h2 ▸ hm2.1)
      subst hp
      exact hne (congrArg (fun uv ↦ s(uv.1, uv.2)) (hdp_inj₁ p₁ hu₁ hu₂ h2))
    · have hne' : (p₁, false) ≠ (p₂, true) := by simp
      exact Finset.disjoint_left.mp (hslotB_disj (p₁, false) (p₂, true) hne') hm1.1 (h2 ▸ hm2.2)
    · have hne' : (p₁, true) ≠ (p₂, false) := by simp
      exact Finset.disjoint_left.mp (hslotB_disj (p₁, true) (p₂, false) hne') hm1.2 (h2 ▸ hm2.1)
    · have hp : p₁ = p₂ := by
        by_contra hnp
        exact Finset.disjoint_left.mp (hslotB_disj (p₁, true) (p₂, true) (by simp [hnp]))
          hm1.2 (h2 ▸ hm2.2)
      subst hp
      exact hne (congrArg (fun uv ↦ s(uv.1, uv.2)) (hdp_inj₂ p₁ hu₁ hu₂ h2))
  let μ₀ := subgraphFromFinset E₀ hE₀_diag
  have hμ₀ : μ₀.IsMatching := subgraphFromFinset_isMatching E₀ hE₀_diag hE₀_disj
  have hμ₀_ncard : μ₀.edgeSet.ncard = E₀.card := by
    rw [subgraphFromFinset_edgeSet E₀ hE₀_diag, Set.ncard_coe_finset]
  let MatchedVerts : Finset (Fin (2 * M)) := Finset.univ.filter fun v ↦ v ∈ μ₀.verts
  let ExcVerts : Finset (Fin (2 * M)) := Finset.univ \ MatchedVerts
  have hMatched_card : MatchedVerts.card = 2 * E₀.card := by
    have h1 := ncard_verts_of_isMatching hμ₀
    rw [hμ₀_ncard] at h1
    have h2 : (MatchedVerts : Set (Fin (2 * M))).ncard = μ₀.verts.ncard := by
      congr 1; ext v; simp [MatchedVerts]
    rwa [Set.ncard_coe_finset, h1] at h2
  have hE₀_le_M : E₀.card ≤ M := by
    have hle : MatchedVerts.card ≤ 2 * M :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hExc_card : ExcVerts.card = 2 * (M - E₀.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hMatched_card]
    omega
  let r : ℕ := M - E₀.card
  let eExc : Fin (2 * r) ≃ ↥ExcVerts :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hExc_card)).symm
  let excEdge : Fin r → Sym2 (Fin (2 * M)) := fun k ↦
    s((eExc ⟨2 * k.val, by omega⟩).1, (eExc ⟨2 * k.val + 1, by omega⟩).1)
  let E_exc : Finset (Sym2 (Fin (2 * M))) := Finset.univ.image excEdge
  let E : Finset (Sym2 (Fin (2 * M))) := E₀ ∪ E_exc
  have hExc_diag : ∀ e ∈ E_exc, ¬ e.IsDiag := by
    rintro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    intro heq
    have hidx := congrArg Fin.val (eExc.injective (Subtype.ext heq))
    dsimp only at hidx; omega
  have hE_diag : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦
    (Finset.mem_union.mp he).elim (hE₀_diag e) (hExc_diag e)
  have hE₀_vert : ∀ e ∈ E₀, ∀ w ∈ e, w ∈ MatchedVerts := fun e he w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, hw⟩⟩
  have hExc_vert : ∀ e ∈ E_exc, ∀ w ∈ e, w ∈ ExcVerts := fun e he w hw ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact (eExc _).2
    · exact (eExc _).2
  have hE_disj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ w : Fin (2 * M), w ∈ e₁ → w ∉ e₂ := by
    intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
    · exact hE₀_disj e₁ h1 e₂ h2 hne w hw₁ hw₂
    · exact (Finset.mem_sdiff.mp (hExc_vert e₂ h2 w hw₂)).2 (hE₀_vert e₁ h1 w hw₁)
    · exact (Finset.mem_sdiff.mp (hExc_vert e₁ h1 w hw₁)).2 (hE₀_vert e₂ h2 w hw₂)
    · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hne_k : k₁ ≠ k₂ := fun hk ↦ hne (congrArg excEdge hk)
      rcases Sym2.mem_iff.mp hw₁ with h1w | h1w <;> rcases Sym2.mem_iff.mp hw₂ with h2w | h2w
      · have hi := congrArg Fin.val (eExc.injective (Subtype.ext (h1w.symm.trans h2w)))
        dsimp only at hi; exact hne_k (Fin.ext (by omega))
      · have hi := congrArg Fin.val (eExc.injective (Subtype.ext (h1w.symm.trans h2w)))
        dsimp only at hi; omega
      · have hi := congrArg Fin.val (eExc.injective (Subtype.ext (h1w.symm.trans h2w)))
        dsimp only at hi; omega
      · have hi := congrArg Fin.val (eExc.injective (Subtype.ext (h1w.symm.trans h2w)))
        dsimp only at hi; exact hne_k (Fin.ext (by omega))
  let μ := subgraphFromFinset E hE_diag
  have hμM : μ.IsMatching := subgraphFromFinset_isMatching E hE_diag hE_disj
  have hμ : μ.IsPerfectMatching := ⟨hμM, fun v ↦ by
    by_cases hv : v ∈ MatchedVerts
    · obtain ⟨e, he, hve⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨e, Finset.mem_union_left _ he, hve⟩
    · have hvExc : v ∈ ExcVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      let idx := eExc.symm ⟨v, hvExc⟩
      let k : Fin r := ⟨idx.val / 2, by have := idx.isLt; omega⟩
      refine ⟨excEdge k,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_⟩
      have hv_eq : v = (eExc idx).1 := congrArg Subtype.val (eExc.apply_symm_apply ⟨v, hvExc⟩).symm
      rw [hv_eq, Sym2.mem_iff]
      by_cases hm2 : idx.val % 2 = 0
      · left; exact congrArg (fun x ↦ (eExc x).1) (Fin.ext (by dsimp [k]; omega))
      · right; exact congrArg (fun x ↦ (eExc x).1) (Fin.ext (by dsimp [k]; omega))⟩
  refine ⟨μ, hμ, ExcVerts, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hMatched_card, hE₀_card]
  · intro w hwNotExc
    have hwMatched : w ∈ MatchedVerts := by
      by_contra hnm
      exact hwNotExc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnm⟩)
    obtain ⟨_, heE₀, hwe⟩ := (Finset.mem_filter.mp hwMatched).2
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp heE₀
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hp
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact ⟨p, false, (hdp_mem p uv huv).1⟩
    · exact ⟨p, true, (hdp_mem p uv huv).2⟩
  · intro p b w hwB hwNotExc
    have hwMatched : w ∈ MatchedVerts := by
      by_contra hnm
      exact hwNotExc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnm⟩)
    obtain ⟨e, heE₀, hwe⟩ := (Finset.mem_filter.mp hwMatched).2
    have heMem : (e : Sym2 (Fin (2 * M))) ∈ μ.edgeSet := by
      rw [subgraphFromFinset_edgeSet E hE_diag]
      exact Finset.mem_union_left _ heE₀
    have he_eq : (matchedEdge hμ w : Sym2 (Fin (2 * M))) = e :=
      congrArg Subtype.val (eq_matchedEdge_of_mem hμ w
        (m := ⟨e, hE₀_diag e heE₀⟩) heMem hwe).symm
    obtain ⟨p', _, hp'⟩ := Finset.mem_biUnion.mp heE₀
    obtain ⟨uv, huv, rfl⟩ := Finset.mem_image.mp hp'
    have hm_uv := hdp_mem p' uv huv
    have hw_branch : (p = p' ∧ b = false ∧ w = uv.1) ∨ (p = p' ∧ b = true ∧ w = uv.2) := by
      rcases Sym2.mem_iff.mp hwe with hwu | hwv
      · have hpb : (p, b) = (p', false) := by
          by_contra hne
          exact Finset.disjoint_left.mp (hslotB_disj (p, b) (p', false) hne) hwB (hwu ▸ hm_uv.1)
        exact .inl ⟨congrArg Prod.fst hpb, congrArg Prod.snd hpb, hwu⟩
      · have hpb : (p, b) = (p', true) := by
          by_contra hne
          exact Finset.disjoint_left.mp (hslotB_disj (p, b) (p', true) hne) hwB (hwv ▸ hm_uv.2)
        exact .inr ⟨congrArg Prod.fst hpb, congrArg Prod.snd hpb, hwv⟩
    rcases hw_branch with ⟨rfl, rfl, hwu⟩ | ⟨rfl, rfl, hwv⟩
    · exact ⟨uv, huv, he_eq, fun _ ↦ hwu, fun h ↦ absurd h (by simp)⟩
    · exact ⟨uv, huv, he_eq, fun h ↦ absurd h (by simp), fun _ ↦ hwv⟩

end Papers.arxiv_2310_06826
