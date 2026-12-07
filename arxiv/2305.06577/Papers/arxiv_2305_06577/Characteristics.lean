module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Byrne, Lawrence Ong, Parastoo
   Sadeghi, Badri N. Vellambi, "Preferential Pliable Index Coding", arXiv:2305.06577 (v2),
   https://arxiv.org/abs/2305.06577v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2305_06577.Defs

/-!
# Deriving Theoretical Characteristics of PPICOD

This module formalizes Section III (up to Section III-A) and Appendix A of
Byrne–Ong–Sadeghi–Vellambi, *Preferential Pliable Index Coding* (`arXiv:2305.06577v2`):
1. **Proposition 1** (`PPICODProblem.LinearPPICODCode.padZeros`,
   `PPICODProblem.GeneralCode.padZeros`, `PPICODProblem.IsAchievable.of_le`,
   `PPICODProblem.IsAchievable.of_lt`, `PPICODProblem.IsGenAchievable.of_le`,
   `PPICODProblem.IsGenAchievable.of_lt`).
2. **Proposition 3 and Appendix A**
   (`PPICODProblem.isAchievable_receivers_count`, `PPICODProblem.isAchievable_messages_count`,
   `PPICODProblem.minSideInfoCard`, `PPICODProblem.mdsMatrix`,
   `PPICODProblem.canDecodeMessage_mdsMatrix`, `PPICODProblem.isAchievable_sub_minSideInfoCard`,
   `PPICODProblem.isAchievable_min_receivers_messages`,
   `PPICODProblem.isAchievable_min_receivers_mds`,
   `PPICODProblem.isGenAchievable_min_receivers_messages`,
   `PPICODProblem.isGenAchievable_min_receivers_mds`,
   `PPICODProblem.fst_le_min_receivers_messages_of_mem_paretoRegion`,
   `PPICODProblem.fst_le_min_receivers_mds_of_mem_paretoRegion`).
3. **Proposition 4** (`fst_lt_of_snd_gt_of_mem_paretoBoundary`,
   `PPICODProblem.length_lt_of_satisfaction_gt_of_mem_paretoRegion`,
   `PPICODProblem.length_lt_of_satisfaction_gt_of_mem_genParetoRegion`,
   `PPICODProblem.paretoRegion_eq_singleton_of_le`).
4. **Equation (7), Proposition 2, and Figure 1** (`examplePPICOD`,
`isAchievable_examplePPICOD_one_three`,
   `isAchievable_examplePPICOD_one_iff`, `not_isAchievable_examplePPICOD_one_two`,
   `not_isAchievable_examplePPICOD_one_four`, `not_isGenAchievable_examplePPICOD_one_two`,
   `not_isGenAchievable_examplePPICOD_one_four`,
   `exists_isAchievable_and_forall_ne_not_isAchievable`,
   `exists_isGenAchievable_and_forall_ne_not_isGenAchievable`,
   `feasibleRegion_examplePPICOD`, `paretoRegion_examplePPICOD`).
5. **Bipartite graph representation and Example 1**
   (`PPICODProblem.simpleGraph`, `PPICODProblem.isBipartiteWith_simpleGraph`,
   `examplePPICOD_edges_eq`, `examplePPICOD_weights`; `PPICODGraph` and
   `PPICODProblem.toBipartiteGraph` are defined in `Defs.lean`).

## Main declarations

- `Papers.arxiv_2305_06577.PPICODProblem.IsAchievable.of_lt`
- `Papers.arxiv_2305_06577.exists_isAchievable_and_forall_ne_not_isAchievable`
- `Papers.arxiv_2305_06577.exists_isGenAchievable_and_forall_ne_not_isGenAchievable`
- `Papers.arxiv_2305_06577.PPICODProblem.isAchievable_min_receivers_messages`
- `Papers.arxiv_2305_06577.PPICODProblem.isAchievable_min_receivers_mds`
- `Papers.arxiv_2305_06577.PPICODProblem.isGenAchievable_min_receivers_messages`
- `Papers.arxiv_2305_06577.PPICODProblem.isGenAchievable_min_receivers_mds`
- `Papers.arxiv_2305_06577.PPICODProblem.length_lt_of_satisfaction_gt_of_mem_paretoRegion`
- `Papers.arxiv_2305_06577.PPICODProblem.length_lt_of_satisfaction_gt_of_mem_genParetoRegion`
- `Papers.arxiv_2305_06577.examplePPICOD`
- `Papers.arxiv_2305_06577.feasibleRegion_examplePPICOD`
- `Papers.arxiv_2305_06577.paretoRegion_examplePPICOD`
- `Papers.arxiv_2305_06577.PPICODProblem.simpleGraph`
- `Papers.arxiv_2305_06577.PPICODProblem.isBipartiteWith_simpleGraph`

## Source correspondence

- `PPICOD-ISIT-extended.tex` (`arXiv:2305.06577v2`), Section III
  and Appendix A.

## Formalization Notes

None in Section III or Appendix A.
-/

public section

namespace Papers.arxiv_2305_06577

open Finset Function Matrix

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-! ### 1. Proposition 1: Code-Length Padding and Lower-Length Obstructions -/

/-- Pad a linear PPICOD code of length `ℓ` with `ℓ' - ℓ` zero rows (`ℓ ≤ ℓ'`), preserving the
decoding choice and decoding correctness (proof of Proposition 1, line 295). -/
def LinearPPICODCode.padZeros {F : Type*} [Semiring F] {ℓ ℓ' : ℕ}
    (C : prob.LinearPPICODCode F ℓ) (h : ℓ ≤ ℓ') : prob.LinearPPICODCode F ℓ' :=
  { A := Matrix.of fun (r : Fin ℓ') (j : Fin m) ↦
      if hr : (r : ℕ) < ℓ then C.A ⟨r, hr⟩ j else 0
    decodeChoice := C.decodeChoice, validChoice := C.validChoice
    decode := fun i y s ↦ C.decode i (fun r : Fin ℓ ↦ y ⟨r.1, r.2.trans_le h⟩) s
    decode_correct := fun i x ↦ by
      have hmul : (fun r : Fin ℓ ↦
          ((Matrix.of fun (r' : Fin ℓ') (j : Fin m) ↦
            if hr : (r' : ℕ) < ℓ then C.A ⟨r', hr⟩ j else 0).mulVec x)
            ⟨r.1, r.2.trans_le h⟩) = C.A.mulVec x := by
        ext r; simp [Matrix.mulVec, dotProduct, r.2]
      rw [hmul, C.decode_correct] }

@[simp] theorem LinearPPICODCode.padZeros_decodeChoice {F : Type*} [Semiring F] {ℓ ℓ' : ℕ}
    (C : prob.LinearPPICODCode F ℓ) (h : ℓ ≤ ℓ') :
    (C.padZeros prob h).decodeChoice = C.decodeChoice := by simp [LinearPPICODCode.padZeros]

/-- Pad a general PPICOD code of length `ℓ` with `ℓ' - ℓ` zero coordinates (`ℓ ≤ ℓ'`). -/
def GeneralCode.padZeros {F : Type*} [Zero F] {ℓ ℓ' : ℕ}
    (C : prob.GeneralCode F ℓ) (h : ℓ ≤ ℓ') : prob.GeneralCode F ℓ' :=
  { encode := fun x r ↦ if hr : (r : ℕ) < ℓ then C.encode x ⟨r, hr⟩ else 0
    decodeChoice := C.decodeChoice, validChoice := C.validChoice
    decode := fun i y s ↦ C.decode i (fun r : Fin ℓ ↦ y ⟨r.1, r.2.trans_le h⟩) s
    decode_correct := fun i x ↦ by
      have henc : (fun r : Fin ℓ ↦
          (if hr : (r : ℕ) < ℓ then C.encode x ⟨r.1, hr⟩ else 0)) = C.encode x := by
        ext r; simp [r.2]
      rw [henc, C.decode_correct] }

@[simp] theorem GeneralCode.padZeros_decodeChoice {F : Type*} [Zero F] {ℓ ℓ' : ℕ}
    (C : prob.GeneralCode F ℓ) (h : ℓ ≤ ℓ') :
    (C.padZeros prob h).decodeChoice = C.decodeChoice := by simp [GeneralCode.padZeros]

/-- Monotonicity of `IsAchievable` in the code length `ℓ ≤ ℓ'`. -/
theorem IsAchievable.of_le {F : Type*} [Semiring F] {ℓ ℓ' : ℕ} {s : ℝ}
    (h : prob.IsAchievable F ℓ s) (hle : ℓ ≤ ℓ') : prob.IsAchievable F ℓ' s := by
  obtain ⟨C, rfl⟩ := h; exact ⟨C.padZeros prob hle, rfl⟩

/-- **Proposition 1** (, lines 290–296): if `(ℓ, s)` is achievable, then
`(ℓ', s)` is achievable for all `ℓ' > ℓ`. -/
theorem IsAchievable.of_lt {F : Type*} [Semiring F] {ℓ ℓ' : ℕ} {s : ℝ}
    (h : prob.IsAchievable F ℓ s) (hlt : ℓ < ℓ') : prob.IsAchievable F ℓ' s := h.of_le prob hlt.le

/-- Monotonicity of `IsGenAchievable` in the code length `ℓ ≤ ℓ'`. -/
theorem IsGenAchievable.of_le {F : Type*} [Zero F] {ℓ ℓ' : ℕ} {s : ℝ}
    (h : prob.IsGenAchievable F ℓ s) (hle : ℓ ≤ ℓ') : prob.IsGenAchievable F ℓ' s := by
  obtain ⟨C, rfl⟩ := h; exact ⟨C.padZeros prob hle, rfl⟩

/-- General-code version of **Proposition 1**: if `(ℓ, s)` is generally achievable, then `(ℓ', s)`
is generally achievable for all `ℓ' > ℓ`. -/
theorem IsGenAchievable.of_lt {F : Type*} [Zero F] {ℓ ℓ' : ℕ} {s : ℝ}
    (h : prob.IsGenAchievable F ℓ s) (hlt : ℓ < ℓ') : prob.IsGenAchievable F ℓ' s :=
  h.of_le prob hlt.le

/-- When `0 < n` and the alphabet `F` is nontrivial, no code of length `0` can satisfy a PPICOD
problem. -/
theorem not_isGenAchievable_zero {F : Type*} [Nontrivial F] (hn : 0 < n) (s : ℝ) :
    ¬ prob.IsGenAchievable F 0 s := by
  rintro ⟨C, _⟩; obtain ⟨a, b, hab⟩ := exists_pair_ne F
  let i₀ : Fin n := ⟨0, hn⟩
  have hj : C.decodeChoice i₀ ∉ prob.sideInfo i₀ := C.validChoice i₀
  let xa : Fin m → F := Function.update (fun _ ↦ a) (C.decodeChoice i₀) a
  let xb : Fin m → F := Function.update (fun _ ↦ a) (C.decodeChoice i₀) b
  have henc : C.encode xa = C.encode xb := Subsingleton.elim _ _
  have hside : prob.restrictSideInfo i₀ xa = prob.restrictSideInfo i₀ xb := by
    ext ⟨k, hk⟩; have hkj : k ≠ C.decodeChoice i₀ := fun h ↦ hj (h ▸ hk); simp [xa, xb, hkj]
  have ha := C.decode_correct i₀ xa; have hb := C.decode_correct i₀ xb
  rw [henc, hside] at ha
  have hxa : xa (C.decodeChoice i₀) = a := by simp [xa]
  have hxb : xb (C.decodeChoice i₀) = b := by simp [xb]
  exact hab (hxa.symm.trans (ha.symm.trans (hb.trans hxb)))

/-- Over a nontrivial semiring `F`, no pair `(0, s)` is linearly achievable when `0 < n`. -/
theorem not_isAchievable_zero {F : Type*} [Semiring F] [Nontrivial F] (hn : 0 < n) (s : ℝ) :
    ¬ prob.IsAchievable F 0 s :=
  fun h ↦ prob.not_isGenAchievable_zero hn s h.isGenAchievable

/-- In any length-`1` linear PPICOD code over a nontrivial commutative ring `F`, if receiver `i`'s
decoded message `D(i)` does not belong to receiver `i'`'s side information `H_{i'}`, then receivers
`i` and `i'` must decode the same message (`D(i) = D(i')`). -/
theorem LinearPPICODCode.decodeChoice_eq_of_length_one_of_notMem_sideInfo
    {F : Type*} [CommRing F] [Nontrivial F] (C : prob.LinearPPICODCode F 1)
    {i i' : Fin n} (hnot : C.decodeChoice i ∉ prob.sideInfo i') :
    C.decodeChoice i = C.decodeChoice i' := by
  by_contra hne
  have hj : C.decodeChoice i ∉ prob.sideInfo i := C.validChoice i
  have hj' : C.decodeChoice i' ∉ prob.sideInfo i' := C.validChoice i'
  let z : Fin m → F :=
    Pi.single (C.decodeChoice i) (C.A 0 (C.decodeChoice i')) -
      Pi.single (C.decodeChoice i') (C.A 0 (C.decodeChoice i))
  have hz_mul : C.A.mulVec z = C.A.mulVec 0 := by
    ext r; rw [Fin.eq_zero r]
    simp only [Matrix.mulVec, dotProduct, z, Pi.sub_apply, Pi.zero_apply, mul_sub, mul_zero,
      sum_sub_distrib, sum_const_zero, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]; ring
  have hz_side : prob.restrictSideInfo i' z = prob.restrictSideInfo i' 0 := by
    ext ⟨k, hk⟩
    have hkj : k ≠ C.decodeChoice i := fun h ↦ hnot (h ▸ hk)
    have hkj' : k ≠ C.decodeChoice i' := fun h ↦ hj' (h ▸ hk)
    simp [z, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj']
  have hz_dec := C.decode_correct i' z; have h0_dec := C.decode_correct i' 0
  rw [hz_mul, hz_side, h0_dec] at hz_dec
  have hzj' : z (C.decodeChoice i') = -C.A 0 (C.decodeChoice i) := by simp [z, hne]
  have hAj : C.A 0 (C.decodeChoice i) = 0 := neg_eq_zero.mp (hzj'.symm.trans hz_dec.symm)
  let w : Fin m → F := Pi.single (C.decodeChoice i) 1
  have hw_mul : C.A.mulVec w = C.A.mulVec 0 := by
    ext r; rw [Fin.eq_zero r]; simp [Matrix.mulVec, dotProduct, w, Pi.single_apply, hAj]
  have hw_side : prob.restrictSideInfo i w = prob.restrictSideInfo i 0 := by
    ext ⟨k, hk⟩; have hkj : k ≠ C.decodeChoice i := fun h ↦ hj (h ▸ hk)
    simp [w, Pi.single_eq_of_ne hkj]
  have hw_dec := C.decode_correct i w; have hw0_dec := C.decode_correct i 0
  rw [hw_mul, hw_side, hw0_dec] at hw_dec
  have hwj : w (C.decodeChoice i) = 1 := by simp [w]
  exact one_ne_zero (hwj.symm.trans hw_dec.symm)

/-- In any length-`1` general PPICOD code over a finite nontrivial alphabet `F`, if receiver `i`'s
decoded message `D(i)` does not belong to receiver `i'`'s side information `H_{i'}`, then receivers
`i` and `i'` must decode the same message (`D(i) = D(i')`). -/
theorem GeneralCode.decodeChoice_eq_of_length_one_of_notMem_sideInfo
    {F : Type*} [Finite F] [Nontrivial F] (C : prob.GeneralCode F 1)
    {i i' : Fin n} (hnot : C.decodeChoice i ∉ prob.sideInfo i') :
    C.decodeChoice i = C.decodeChoice i' := by
  have := Fintype.ofFinite F; by_contra hne
  obtain ⟨z₀, _, _⟩ := exists_pair_ne F
  have hj : C.decodeChoice i ∉ prob.sideInfo i := C.validChoice i
  have hj' : C.decodeChoice i' ∉ prob.sideInfo i' := C.validChoice i'
  let vec : F × F → (Fin m → F) := fun p ↦
    Function.update (Function.update (fun _ ↦ z₀) (C.decodeChoice i) p.1) (C.decodeChoice i') p.2
  have hside' : ∀ p : F × F, prob.restrictSideInfo i' (vec p) = fun _ ↦ z₀ := by
    intro p; ext ⟨k, hk⟩
    have hkj : k ≠ C.decodeChoice i := fun h ↦ hnot (h ▸ hk)
    have hkj' : k ≠ C.decodeChoice i' := fun h ↦ hj' (h ▸ hk)
    simp [vec, hkj, hkj']
  have hside : ∀ u₁ u₂ v : F,
      prob.restrictSideInfo i (vec (u₁, v)) = prob.restrictSideInfo i (vec (u₂, v)) := by
    intro u₁ u₂ v; ext ⟨k, hk⟩
    have hkj : k ≠ C.decodeChoice i := fun h ↦ hj (h ▸ hk)
    by_cases hkj' : k = C.decodeChoice i'
    · subst hkj'; simp [vec]
    · simp [vec, hkj, hkj']
  have hinj : Function.Injective (fun p : F × F ↦ (C.encode (vec p)) 0) := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have henc : C.encode (vec (u₁, v₁)) = C.encode (vec (u₂, v₂)) := by
      ext r; rw [Fin.eq_zero r]; exact heq
    have hv : v₁ = v₂ := by
      have h1 := C.decode_correct i' (vec (u₁, v₁)); have h2 := C.decode_correct i' (vec (u₂, v₂))
      rw [hside'] at h1 h2; rw [henc] at h1
      have hv1 : vec (u₁, v₁) (C.decodeChoice i') = v₁ := by simp [vec]
      have hv2 : vec (u₂, v₂) (C.decodeChoice i') = v₂ := by simp [vec]
      exact hv1.symm.trans (h1.symm.trans (h2.trans hv2))
    subst hv
    have hu : u₁ = u₂ := by
      have h1 := C.decode_correct i (vec (u₁, v₁)); have h2 := C.decode_correct i (vec (u₂, v₁))
      rw [henc, hside u₁ u₂ v₁] at h1
      have hu1 : vec (u₁, v₁) (C.decodeChoice i) = u₁ := by simp [vec, Function.update_of_ne hne]
      have hu2 : vec (u₂, v₁) (C.decodeChoice i) = u₂ := by simp [vec, Function.update_of_ne hne]
      exact hu1.symm.trans (h1.symm.trans (h2.trans hu2))
    subst hu; rfl
  have hcard := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_prod] at hcard
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card; nlinarith

/-! ### 2. Proposition 3 and Appendix A: Code-Length Upper Bounds and MDS Codes -/

/-- **Appendix A, Code 1** (line 685): for any valid decoding choice `D`, the linear code of length
`n` with encoding `E(X) = (X_{D(i)})_{i ∈ [1:n]}` allows every receiver `i` to decode `X_{D(i)}`. -/
def LinearPPICODCode.ofReceivers (F : Type*) [Semiring F] (D : Fin n → Fin m)
    (hD : prob.IsValidDecodingChoice D) : prob.LinearPPICODCode F n :=
  { A := Matrix.of fun (i : Fin n) (j : Fin m) ↦ if j = D i then 1 else 0
    decodeChoice := D, validChoice := hD, decode := fun i y _ ↦ y i
    decode_correct := fun _ _ ↦ by simp [Matrix.mulVec, dotProduct] }

/-- **Appendix A, Code 1 Achievability**: for every valid decoding choice `D`, `(n, s(D))` is
achievable over any semiring `F`. -/
theorem isAchievable_receivers_count (F : Type*) [Semiring F] {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) : prob.IsAchievable F n (prob.satisfactionMetric D) :=
  ⟨LinearPPICODCode.ofReceivers prob F D hD, by simp [LinearPPICODCode.ofReceivers]⟩

/-- Any achievable satisfaction metric `s` is achievable at code length `n`. -/
theorem isAchievable_receivers_count_of_isAchievableSatisfaction {F : Type*} [Semiring F] {s : ℝ}
    (hs : prob.IsAchievableSatisfaction F s) : prob.IsAchievable F n s := by
  obtain ⟨D, hD, rfl⟩ := prob.isAchievableSatisfaction_iff_exists_validDecodingChoice.mp hs
  exact prob.isAchievable_receivers_count F hD

/-- **Appendix A, Code 2** (line 686): for any valid decoding choice `D`, the uncoded linear
transmission `E(X) = X_{[1:m]}` (`A = 1`) of length `m` allows every receiver `i` to decode
`X_{D(i)}`. -/
def LinearPPICODCode.ofMessages (F : Type*) [Semiring F] (D : Fin n → Fin m)
    (hD : prob.IsValidDecodingChoice D) : prob.LinearPPICODCode F m :=
  { A := 1, decodeChoice := D, validChoice := hD, decode := fun i y _ ↦ y (D i)
    decode_correct := fun _ _ ↦ by simp }

/-- **Appendix A, Code 2 Achievability**: for every valid decoding choice `D`, `(m, s(D))` is
achievable over any semiring `F`. -/
theorem isAchievable_messages_count (F : Type*) [Semiring F] {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) : prob.IsAchievable F m (prob.satisfactionMetric D) :=
  ⟨LinearPPICODCode.ofMessages prob F D hD, by simp [LinearPPICODCode.ofMessages]⟩

/-- Any achievable satisfaction metric `s` is achievable at code length `m`. -/
theorem isAchievable_messages_count_of_isAchievableSatisfaction {F : Type*} [Semiring F] {s : ℝ}
    (hs : prob.IsAchievableSatisfaction F s) : prob.IsAchievable F m s := by
  obtain ⟨D, hD, rfl⟩ := prob.isAchievableSatisfaction_iff_exists_validDecodingChoice.mp hs
  exact prob.isAchievable_messages_count F hD

/-- The minimum side-information cardinality `min_{i ∈ [1:n]} |H_i|` across all receivers
(Proposition 3, line 320; defaulting to `m` when `n = 0`). -/
noncomputable def minSideInfoCard : ℕ :=
  if h : (univ : Finset (Fin n)).Nonempty then univ.inf' h fun i ↦ (prob.sideInfo i).card else m

/-- For every receiver `i`, `prob.minSideInfoCard ≤ |H_i|`. -/
theorem minSideInfoCard_le_card_sideInfo (i : Fin n) :
    prob.minSideInfoCard ≤ (prob.sideInfo i).card := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  simp only [minSideInfoCard, dite_eq_left hne]
  exact inf'_le (fun k ↦ (prob.sideInfo k).card) (mem_univ i)

/-- Every receiver `i` has at most `m - min_k |H_k|` unknown messages. -/
theorem card_unknownMessages_le_sub_minSideInfoCard (i : Fin n) :
    (prob.unknownMessages i).card ≤ m - prob.minSideInfoCard := by
  rw [prob.card_unknownMessages i]
  exact Nat.sub_le_sub_left (prob.minSideInfoCard_le_card_sideInfo i) m

/-- The `(m, k)` Vandermonde MDS encoding matrix `A_{r, j} = α_j^r` associated with evaluation
points `α : Fin m → F` (Appendix A, Code 3, line 687). -/
def mdsMatrix {F : Type*} [Semiring F] (k : ℕ) (α : Fin m → F) : Matrix (Fin k) (Fin m) F :=
  Matrix.of fun (r : Fin k) (j : Fin m) ↦ (α j) ^ (r : ℕ)

/-- **Appendix A, Code 3 Decodability** (line 687): over any field `F` with distinct evaluation
points `α : Fin m ↪ F`, the `(m - min_i |H_i|) × m` Vandermonde MDS matrix allows every receiver
`i` to decode every unknown message `j ∉ H_i`. -/
theorem canDecodeMessage_mdsMatrix {F : Type*} [Field F] (α : Fin m ↪ F)
    (i : Fin n) {j : Fin m} (hj : j ∉ prob.sideInfo i) :
    prob.CanDecodeMessage (mdsMatrix (m - prob.minSideInfoCard) α) i j := by
  classical
  rw [prob.canDecodeMessage_iff_exists_vecMul]; refine ⟨hj, ?_⟩
  let U := prob.unknownMessages i
  have hjU : j ∈ U := prob.mem_unknownMessages_iff.mpr hj
  have hInj : Set.InjOn (α : Fin m → F) U := α.injective.injOn
  let p : Polynomial F := Lagrange.basis U α j
  have hU_pos : 0 < U.card := Finset.card_pos.mpr ⟨j, hjU⟩
  have hU_le : U.card ≤ m - prob.minSideInfoCard :=
    prob.card_unknownMessages_le_sub_minSideInfoCard i
  have hdeg : p.natDegree < m - prob.minSideInfoCard := by
    rw [Lagrange.natDegree_basis hInj hjU]; omega
  let b : Fin (m - prob.minSideInfoCard) → F := fun r ↦ p.coeff (r : ℕ)
  have heval : ∀ c : Fin m,
      ((mdsMatrix (m - prob.minSideInfoCard) α).vecMul b) c = p.eval (α c) := fun c ↦ by
    simp only [mdsMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply, b]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ p.coeff r * (α c) ^ r),
      ← Polynomial.eval_eq_sum_range' hdeg (α c)]
  refine ⟨b, ?_, fun c hc hne ↦ ?_⟩
  · rw [heval j]; exact Lagrange.eval_basis_self hInj hjU
  · rw [heval c]
    exact Lagrange.eval_basis_of_ne (Ne.symm hne) (prob.mem_unknownMessages_iff.mpr hc)

/-- **Appendix A, Code 3** (line 687): linear PPICOD code of length `m - min_i |H_i|` constructed
from a Vandermonde MDS matrix over `[Field F]` with evaluation points `α : Fin m ↪ F`. -/
noncomputable def LinearPPICODCode.ofMDS {F : Type*} [Field F] (α : Fin m ↪ F)
    (D : Fin n → Fin m) (hD : prob.IsValidDecodingChoice D) :
    prob.LinearPPICODCode F (m - prob.minSideInfoCard) :=
  LinearPPICODCode.ofCanDecode prob (mdsMatrix (m - prob.minSideInfoCard) α) D
    (fun i ↦ prob.canDecodeMessage_mdsMatrix α i (hD i))

/-- **Appendix A, Code 3 Achievability (embedding form)**: if `α : Fin m ↪ F` and `s` is an
achievable satisfaction metric, then `(m - min_i |H_i|, s)` is achievable over `F`. -/
theorem isAchievable_sub_minSideInfoCard_of_embedding {F : Type*} [Field F] (α : Fin m ↪ F)
    {s : ℝ} (hs : prob.IsAchievableSatisfaction F s) :
    prob.IsAchievable F (m - prob.minSideInfoCard) s := by
  obtain ⟨D, hD, rfl⟩ := prob.isAchievableSatisfaction_iff_exists_validDecodingChoice.mp hs
  exact ⟨LinearPPICODCode.ofMDS prob α D hD, rfl⟩

/-- **Appendix A, Code 3 Achievability (finite-field cardinality form)**: over any finite field `F`
with `m ≤ |F|`, every achievable satisfaction metric `s` is achievable at length
`m - min_i |H_i|`. -/
theorem isAchievable_sub_minSideInfoCard {F : Type*} [Field F] [Fintype F]
    (hq : m ≤ Fintype.card F) {s : ℝ} (hs : prob.IsAchievableSatisfaction F s) :
    prob.IsAchievable F (m - prob.minSideInfoCard) s :=
  prob.isAchievable_sub_minSideInfoCard_of_embedding
    ((⟨Fin.castLE hq, Fin.castLE_injective hq⟩ : Fin m ↪ Fin (Fintype.card F)).trans
      (Fintype.equivFin F).symm.toEmbedding) hs

/-- **Proposition 3, Item 2** (, line 321): if a satisfaction metric `s` is
achievable, then `(min n m, s)` is achievable over any semiring `F`. -/
theorem isAchievable_min_receivers_messages {F : Type*} [Semiring F] {s : ℝ}
    (hs : prob.IsAchievableSatisfaction F s) : prob.IsAchievable F (min n m) s := by
  rcases min_cases n m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact prob.isAchievable_receivers_count_of_isAchievableSatisfaction hs
  · exact prob.isAchievable_messages_count_of_isAchievableSatisfaction hs

/-- **Proposition 3, Item 1 (embedding form)** (, line 320): over any field `F`
admitting `α : Fin m ↪ F`, if `s` is achievable, then `(min n (m - min_i |H_i|), s)` is
achievable. -/
theorem isAchievable_min_receivers_mds_of_embedding {F : Type*} [Field F] (α : Fin m ↪ F)
    {s : ℝ} (hs : prob.IsAchievableSatisfaction F s) :
    prob.IsAchievable F (min n (m - prob.minSideInfoCard)) s := by
  rcases min_cases n (m - prob.minSideInfoCard) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact prob.isAchievable_receivers_count_of_isAchievableSatisfaction hs
  · exact prob.isAchievable_sub_minSideInfoCard_of_embedding α hs

/-- **Proposition 3, Item 1** (, line 320): over any finite field `F` of size
`m ≤ |F|`, if `s` is achievable, then `(min n (m - min_i |H_i|), s)` is achievable. -/
theorem isAchievable_min_receivers_mds {F : Type*} [Field F] [Fintype F]
    (hq : m ≤ Fintype.card F) {s : ℝ} (hs : prob.IsAchievableSatisfaction F s) :
    prob.IsAchievable F (min n (m - prob.minSideInfoCard)) s :=
  prob.isAchievable_min_receivers_mds_of_embedding
    ((⟨Fin.castLE hq, Fin.castLE_injective hq⟩ : Fin m ↪ Fin (Fintype.card F)).trans
      (Fintype.equivFin F).symm.toEmbedding) hs

/-- **Corollary to Propositions 1 and 3** (line 325): every Pareto-optimal point
`(ℓ, s) ∈ prob.paretoRegion F` satisfies `ℓ ≤ min n m`. -/
theorem fst_le_min_receivers_messages_of_mem_paretoRegion {F : Type*} [Semiring F]
    {p : ℕ × ℝ} (hp : p ∈ prob.paretoRegion F) : p.1 ≤ min n m := by
  by_contra hlt; push Not at hlt
  exact hp.2 (min n m, p.2) (prob.isAchievable_min_receivers_messages ⟨p.1, hp.1⟩)
    ⟨hlt.le, le_rfl, Or.inl hlt⟩

/-- **Corollary to Propositions 1 and 3** (line 325): for `m ≤ |F|`, every Pareto-optimal point
`(ℓ, s) ∈ prob.paretoRegion F` satisfies `ℓ ≤ min n (m - min_i |H_i|)`. -/
theorem fst_le_min_receivers_mds_of_mem_paretoRegion {F : Type*} [Field F] [Fintype F]
    (hq : m ≤ Fintype.card F) {p : ℕ × ℝ} (hp : p ∈ prob.paretoRegion F) :
    p.1 ≤ min n (m - prob.minSideInfoCard) := by
  by_contra hlt; push Not at hlt
  exact hp.2 (min n (m - prob.minSideInfoCard), p.2)
    (prob.isAchievable_min_receivers_mds hq ⟨p.1, hp.1⟩) ⟨hlt.le, le_rfl, Or.inl hlt⟩

/-- **Proposition 3, Item 2 (general codes)** (Section III-B, line 428): if a satisfaction metric
`s` is generally achievable over `F`, then `(min n m, s)` is generally achievable over `F`. -/
theorem isGenAchievable_min_receivers_messages {F : Type*} {s : ℝ}
    (hs : prob.IsGenAchievableSatisfaction F s) : prob.IsGenAchievable F (min n m) s := by
  obtain ⟨D, hD, rfl⟩ := prob.isGenAchievableSatisfaction_iff_exists_validDecodingChoice.mp hs
  rcases min_cases n m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact ⟨⟨fun x i ↦ x (D i), D, hD, fun i y _ ↦ y i, fun _ _ ↦ rfl⟩, rfl⟩
  · exact ⟨⟨id, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ rfl⟩, rfl⟩

/-- **Proposition 3, Item 1 (general codes)** (Section III-B, line 428): over any finite field `F`
of size `m ≤ |F|`, if `s` is generally achievable, then `(min n (m - min_i |H_i|), s)` is
generally achievable. -/
theorem isGenAchievable_min_receivers_mds {F : Type*} [Field F] [Fintype F]
    (hq : m ≤ Fintype.card F) {s : ℝ} (hs : prob.IsGenAchievableSatisfaction F s) :
    prob.IsGenAchievable F (min n (m - prob.minSideInfoCard)) s := by
  have hs' : prob.IsAchievableSatisfaction F s :=
    prob.isAchievableSatisfaction_iff_exists_validDecodingChoice.mpr
      (prob.isGenAchievableSatisfaction_iff_exists_validDecodingChoice.mp hs)
  exact (prob.isAchievable_min_receivers_mds hq hs').isGenAchievable

end PPICODProblem

/-! ### 3. Proposition 4: Strict Trade-Off Along the Pareto Boundary -/

/-- General form of **Proposition 4** on `paretoBoundary T`: for any two points
`p, q ∈ paretoBoundary T`, if `p.2 < q.2`, then `q.1 < p.1`. -/
theorem fst_lt_of_snd_gt_of_mem_paretoBoundary {T : Set (ℕ × ℝ)} {p q : ℕ × ℝ}
    (hp : p ∈ paretoBoundary T) (hq : q ∈ paretoBoundary T) (hs : p.2 < q.2) : q.1 < p.1 := by
  by_contra hge; push Not at hge; exact hq.2 p hp.1 ⟨hge, hs.le, Or.inr hs⟩

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-- **Proposition 4** (, lines 334–340): for any two points
`(ℓ₁, s₁), (ℓ₂, s₂) ∈ ℛ^*`, if `s₂ > s₁`, then `ℓ₂ < ℓ₁`. -/
theorem length_lt_of_satisfaction_gt_of_mem_paretoRegion {F : Type*} [Semiring F]
    {ℓ₁ ℓ₂ : ℕ} {s₁ s₂ : ℝ} (h₁ : (ℓ₁, s₁) ∈ prob.paretoRegion F)
    (h₂ : (ℓ₂, s₂) ∈ prob.paretoRegion F) (hs : s₁ < s₂) : ℓ₂ < ℓ₁ :=
  fst_lt_of_snd_gt_of_mem_paretoBoundary h₁ h₂ hs

/-- **Proposition 4 (general codes)** (Section III-B, line 428): for any two points
`(ℓ₁, s₁), (ℓ₂, s₂) ∈ ℛ_gen^*`, if `s₂ > s₁`, then `ℓ₂ < ℓ₁`. -/
theorem length_lt_of_satisfaction_gt_of_mem_genParetoRegion {F : Type*}
    {ℓ₁ ℓ₂ : ℕ} {s₁ s₂ : ℝ} (h₁ : (ℓ₁, s₁) ∈ prob.genParetoRegion F)
    (h₂ : (ℓ₂, s₂) ∈ prob.genParetoRegion F) (hs : s₁ < s₂) : ℓ₂ < ℓ₁ :=
  fst_lt_of_snd_gt_of_mem_paretoBoundary h₁ h₂ hs

/-- **Degenerate Single-Point Pareto Boundary** (line 342): if an achievable point
`p₀ ∈ prob.feasibleRegion F` simultaneously achieves the minimum code length and minimum
satisfaction metric across `prob.feasibleRegion F`, then `prob.paretoRegion F = {p₀}`. -/
theorem paretoRegion_eq_singleton_of_le {F : Type*} [Semiring F] {p₀ : ℕ × ℝ}
    (hp₀ : p₀ ∈ prob.feasibleRegion F)
    (hle : ∀ p ∈ prob.feasibleRegion F, p₀.1 ≤ p.1 ∧ p₀.2 ≤ p.2) :
    prob.paretoRegion F = {p₀} := by
  ext p; simp only [paretoRegion_def, mem_paretoBoundary_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hnd⟩
    obtain ⟨h1, h2⟩ := hle p hp; by_contra hne
    have hdom : Dominates p₀ p := by
      rw [dominates_iff_lt, Prod.lt_iff]
      rcases ne_or_eq p₀.1 p.1 with hne1 | heq1
      · exact Or.inl ⟨lt_of_le_of_ne h1 hne1, h2⟩
      · have hne2 : p₀.2 ≠ p.2 := fun heq2 ↦ hne (Prod.ext heq1.symm heq2.symm)
        exact Or.inr ⟨h1, lt_of_le_of_ne h2 hne2⟩
    exact hnd p₀ hp₀ hdom
  · rintro rfl; refine ⟨hp₀, fun q hq hdom ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hle q hq
    rcases hdom with ⟨_, _, hlt1 | hlt2⟩
    · exact not_lt_of_ge h1 hlt1
    · exact not_lt_of_ge h2 hlt2

end PPICODProblem

/-! ### 4. Equation (7), Proposition 2, and Figure 1: Concrete 2 × 5 Instance -/

@[simp] private theorem untopD_two : WithTop.untopD (0 : ℝ) (2 : WithTop ℝ) = 2 := rfl

/-- The `2 × 5` preference matrix `P` from Equation (7) (, line 308):
row 0 is `[2, ∞, 1, ∞, 2]` and row 1 is `[∞, 1, 2, 1, ∞]`. -/
@[expose] def examplePPICODMatrix : Matrix (Fin 2) (Fin 5) (WithTop ℝ) :=
  Matrix.of ![![(2 : WithTop ℝ), ⊤, 1, ⊤, 2], ![⊤, 1, 2, 1, ⊤]]

/-- The `2`-receiver, `5`-message PPICOD instance from Equation (7)
(, lines 303–310). -/
@[expose] def examplePPICOD : PPICODProblem 2 5 where
  P := examplePPICODMatrix
  exists_unknown i := by fin_cases i <;> exact ⟨2, by decide⟩

/-- Every unknown-message preference rank in `examplePPICOD` is strictly positive. -/
theorem hasPositiveRanks_examplePPICOD : examplePPICOD.HasPositiveRanks := by
  intro i j hj; fin_cases i <;> fin_cases j <;>
    simp [examplePPICOD, examplePPICODMatrix, PPICODProblem.prefRank_def] at hj ⊢

/-- In `examplePPICOD`, receiver `0` ($r_1$) has side information $H_1 = \{1, 3\}$
(1-indexed $\{2, 4\}$). -/
theorem sideInfo_examplePPICOD_zero : examplePPICOD.sideInfo 0 = ({1, 3} : Finset (Fin 5)) := by
  ext j; fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix]

/-- In `examplePPICOD`, receiver `1` ($r_2$) has side information $H_2 = \{0, 4\}$
(1-indexed $\{1, 5\}$). -/
theorem sideInfo_examplePPICOD_one : examplePPICOD.sideInfo 1 = ({0, 4} : Finset (Fin 5)) := by
  ext j; fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix]

/-- In `examplePPICOD`, receiver `0`'s unknown messages are $\{0, 2, 4\}$
(1-indexed $\{1, 3, 5\}$). -/
theorem unknownMessages_examplePPICOD_zero :
    examplePPICOD.unknownMessages 0 = ({0, 2, 4} : Finset (Fin 5)) := by
  ext j; fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix]

/-- In `examplePPICOD`, receiver `1`'s unknown messages are $\{1, 2, 3\}$
(1-indexed $\{2, 3, 4\}$). -/
theorem unknownMessages_examplePPICOD_one :
    examplePPICOD.unknownMessages 1 = ({1, 2, 3} : Finset (Fin 5)) := by
  ext j; fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix]

/-- Message `2` (1-indexed $X_3$) is unknown to both receivers in `examplePPICOD`. -/
theorem two_notMem_sideInfo_examplePPICOD (i : Fin 2) :
    (2 : Fin 5) ∉ examplePPICOD.sideInfo i := by
  fin_cases i <;> simp [examplePPICOD, examplePPICODMatrix]

/-- Explicit expansion of `examplePPICOD.satisfactionMetric D` as the sum of receiver `0` and
receiver `1` preference ranks. -/
theorem satisfactionMetric_examplePPICOD_eq (D : Fin 2 → Fin 5) :
    examplePPICOD.satisfactionMetric D =
      examplePPICOD.prefRank 0 (D 0) + examplePPICOD.prefRank 1 (D 1) := by
  simp [PPICODProblem.satisfactionMetric_def, Fin.sum_univ_two]

/-- For receiver `0` in `examplePPICOD`, any valid decoded message `j ∉ H_0` has preference rank
`1` if `j = 2` and `2` if `j = 0 ∨ j = 4`. -/
theorem prefRank_examplePPICOD_zero_of_notMem {j : Fin 5} (hj : j ∉ examplePPICOD.sideInfo 0) :
    (j = 2 ∧ examplePPICOD.prefRank 0 j = 1) ∨
      ((j = 0 ∨ j = 4) ∧ examplePPICOD.prefRank 0 j = 2) := by
  fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix, PPICODProblem.prefRank_def] at hj ⊢

/-- For receiver `1` in `examplePPICOD`, any valid decoded message `j ∉ H_1` has preference rank
`1` if `j = 1 ∨ j = 3` and `2` if `j = 2`. -/
theorem prefRank_examplePPICOD_one_of_notMem {j : Fin 5} (hj : j ∉ examplePPICOD.sideInfo 1) :
    ((j = 1 ∨ j = 3) ∧ examplePPICOD.prefRank 1 j = 1) ∨
      (j = 2 ∧ examplePPICOD.prefRank 1 j = 2) := by
  fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix, PPICODProblem.prefRank_def] at hj ⊢

/-- Every valid decoding choice `D` of `examplePPICOD` yields satisfaction metric
`s ∈ {2, 3, 4}`. -/
theorem satisfactionMetric_examplePPICOD_mem {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D) :
    examplePPICOD.satisfactionMetric D ∈ ({2, 3, 4} : Set ℝ) := by
  rw [satisfactionMetric_examplePPICOD_eq]
  rcases prefRank_examplePPICOD_zero_of_notMem (hD 0) with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
    rcases prefRank_examplePPICOD_one_of_notMem (hD 1) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    simp [h0, h1] <;> norm_num

private theorem satisfactionMetric_examplePPICOD_eq_iff {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D) (s : ℝ) :
    examplePPICOD.satisfactionMetric D = s ↔
      (D 0 = 2 ∧ (D 1 = 1 ∨ D 1 = 3) ∧ (2 : ℝ) = s) ∨
        (((D 0 = 2 ∧ D 1 = 2) ∨ ((D 0 = 0 ∨ D 0 = 4) ∧ (D 1 = 1 ∨ D 1 = 3))) ∧ (3 : ℝ) = s) ∨
        ((D 0 = 0 ∨ D 0 = 4) ∧ D 1 = 2 ∧ (4 : ℝ) = s) := by
  rw [satisfactionMetric_examplePPICOD_eq]
  rcases prefRank_examplePPICOD_zero_of_notMem (hD 0) with ⟨h0j, h0⟩ | ⟨h0j, h0⟩ <;>
    rcases prefRank_examplePPICOD_one_of_notMem (hD 1) with ⟨h1j, h1⟩ | ⟨h1j, h1⟩ <;> rw [h0, h1]
  · have : ¬(D 1 = 2) ∧ ¬(D 0 = 0 ∨ D 0 = 4) := by omega
    simp [h0j, h1j, this]; norm_num
  · simp [h0j, h1j]; norm_num
  · have : ¬(D 0 = 2) ∧ ¬(D 1 = 2) := by omega
    simp [h0j, h1j, this]; norm_num
  · have : ¬(D 0 = 2) ∧ ¬(D 1 = 1 ∨ D 1 = 3) := by omega
    simp [h0j, h1j, this]; norm_num

/-- Characterization of valid decoding choices of `examplePPICOD` achieving `s = 2`
(Proposition 2 proof, lines 311–312): `D 0 = 2` and `D 1 ∈ {1, 3}`. -/
theorem satisfactionMetric_examplePPICOD_eq_two_iff {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D) :
    examplePPICOD.satisfactionMetric D = 2 ↔ D 0 = 2 ∧ (D 1 = 1 ∨ D 1 = 3) := by
  rw [satisfactionMetric_examplePPICOD_eq_iff hD 2]; norm_num

/-- Characterization of valid decoding choices of `examplePPICOD` achieving `s = 3`
(Proposition 2 proof, line 311): either `D 0 = 2 ∧ D 1 = 2`, or `D 0 ∈ {0, 4} ∧ D 1 ∈ {1, 3}`. -/
theorem satisfactionMetric_examplePPICOD_eq_three_iff {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D) :
    examplePPICOD.satisfactionMetric D = 3 ↔
      (D 0 = 2 ∧ D 1 = 2) ∨ ((D 0 = 0 ∨ D 0 = 4) ∧ (D 1 = 1 ∨ D 1 = 3)) := by
  rw [satisfactionMetric_examplePPICOD_eq_iff hD 3]; norm_num

/-- Characterization of valid decoding choices of `examplePPICOD` achieving `s = 4`
(Proposition 2 proof, line 313): `D 0 ∈ {0, 4}` and `D 1 = 2`. -/
theorem satisfactionMetric_examplePPICOD_eq_four_iff {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D) :
    examplePPICOD.satisfactionMetric D = 4 ↔ (D 0 = 0 ∨ D 0 = 4) ∧ D 1 = 2 := by
  rw [satisfactionMetric_examplePPICOD_eq_iff hD 4]; norm_num

/-- The pair `(1, 3)` is achievable for `examplePPICOD` over any semiring `F` by transmitting
`E(X) = X_2` (1-indexed $X_3$) with decoding choice `D = ![2, 2]` (Proposition 2 proof,
line 311, and Figure 1, line 345). -/
theorem isAchievable_examplePPICOD_one_three (F : Type*) [Semiring F] :
    examplePPICOD.IsAchievable F 1 3 := by
  have hvalid : examplePPICOD.IsValidDecodingChoice ![2, 2] := fun i ↦ by
    fin_cases i <;> exact two_notMem_sideInfo_examplePPICOD _
  refine ⟨{
    A := Matrix.of fun (_ : Fin 1) (j : Fin 5) ↦ if j = 2 then 1 else 0
    decodeChoice := ![2, 2], validChoice := hvalid, decode := fun _ y _ ↦ y 0
    decode_correct := fun i x ↦ by fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  }, (satisfactionMetric_examplePPICOD_eq_three_iff hvalid).mpr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The pair `(2, 2)` is achievable for `examplePPICOD` over any semiring `F` (Figure 1,
line 344). -/
theorem isAchievable_examplePPICOD_two_two (F : Type*) [Semiring F] :
    examplePPICOD.IsAchievable F 2 2 := by
  have hvalid : examplePPICOD.IsValidDecodingChoice ![2, 1] := fun i ↦ by
    fin_cases i <;> simp [examplePPICOD, examplePPICODMatrix]
  have hs := (satisfactionMetric_examplePPICOD_eq_two_iff hvalid).mpr ⟨rfl, Or.inl rfl⟩
  exact hs ▸ examplePPICOD.isAchievable_receivers_count F hvalid

/-- The pair `(2, 4)` is achievable for `examplePPICOD` over any semiring `F` (Figure 1,
line 346). -/
theorem isAchievable_examplePPICOD_two_four (F : Type*) [Semiring F] :
    examplePPICOD.IsAchievable F 2 4 := by
  have hvalid : examplePPICOD.IsValidDecodingChoice ![0, 2] := fun i ↦ by
    fin_cases i <;> simp [examplePPICOD, examplePPICODMatrix]
  have hs := (satisfactionMetric_examplePPICOD_eq_four_iff hvalid).mpr ⟨Or.inl rfl, rfl⟩
  exact hs ▸ examplePPICOD.isAchievable_receivers_count F hvalid

private theorem satisfactionMetric_examplePPICOD_eq_three_of_forall {D : Fin 2 → Fin 5}
    (hD : examplePPICOD.IsValidDecodingChoice D)
    (heq : ∀ i i' : Fin 2, D i ∉ examplePPICOD.sideInfo i' → D i = D i') :
    examplePPICOD.satisfactionMetric D = 3 := by
  have hiff : D 0 = 2 ↔ D 1 = 2 :=
    ⟨fun h0 ↦ (heq 0 1 (h0 ▸ two_notMem_sideInfo_examplePPICOD 1)).symm.trans h0,
      fun h1 ↦ (heq 1 0 (h1 ▸ two_notMem_sideInfo_examplePPICOD 0)).symm.trans h1⟩
  rw [satisfactionMetric_examplePPICOD_eq_three_iff hD]
  rcases prefRank_examplePPICOD_zero_of_notMem (hD 0) with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact Or.inl ⟨h0, hiff.mp h0⟩
  · rcases prefRank_examplePPICOD_one_of_notMem (hD 1) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inr ⟨h0, h1⟩
    · have h02 := hiff.mpr h1; rcases h0 with h0 | h0 <;> omega

/-- Every length-`1` linear code for `examplePPICOD` over a nontrivial commutative ring `F`
has overall satisfaction metric `s = 3`. -/
theorem PPICODProblem.LinearPPICODCode.satisfactionMetric_examplePPICOD_one {F : Type*}
    [CommRing F] [Nontrivial F] (C : examplePPICOD.LinearPPICODCode F 1) :
    examplePPICOD.satisfactionMetric C.decodeChoice = 3 :=
  satisfactionMetric_examplePPICOD_eq_three_of_forall C.validChoice fun _ _ ↦
    C.decodeChoice_eq_of_length_one_of_notMem_sideInfo examplePPICOD

/-- Every length-`1` general code for `examplePPICOD` over a finite nontrivial alphabet `F`
has overall satisfaction metric `s = 3`. -/
theorem PPICODProblem.GeneralCode.satisfactionMetric_examplePPICOD_one {F : Type*} [Finite F]
    [Nontrivial F] (C : examplePPICOD.GeneralCode F 1) :
    examplePPICOD.satisfactionMetric C.decodeChoice = 3 :=
  satisfactionMetric_examplePPICOD_eq_three_of_forall C.validChoice fun _ _ ↦
    C.decodeChoice_eq_of_length_one_of_notMem_sideInfo examplePPICOD

/-- Over any nontrivial commutative ring `F`, `(1, s)` is achievable for `examplePPICOD` if and
only if `s = 3`. -/
theorem isAchievable_examplePPICOD_one_iff (F : Type*) [CommRing F] [Nontrivial F] (s : ℝ) :
    examplePPICOD.IsAchievable F 1 s ↔ s = 3 :=
  ⟨fun ⟨C, h⟩ ↦ h.symm.trans C.satisfactionMetric_examplePPICOD_one,
    fun h ↦ h ▸ isAchievable_examplePPICOD_one_three F⟩

/-- In `examplePPICOD`, `(1, 2)` is not achievable by any linear code over a nontrivial commutative
ring `F` (Proposition 2 proof, line 314). -/
theorem not_isAchievable_examplePPICOD_one_two (F : Type*) [CommRing F] [Nontrivial F] :
    ¬ examplePPICOD.IsAchievable F 1 2 := by rw [isAchievable_examplePPICOD_one_iff]; norm_num

/-- In `examplePPICOD`, `(1, 4)` is not achievable by any linear code over a nontrivial commutative
ring `F` (Proposition 2 proof, line 314). -/
theorem not_isAchievable_examplePPICOD_one_four (F : Type*) [CommRing F] [Nontrivial F] :
    ¬ examplePPICOD.IsAchievable F 1 4 := by rw [isAchievable_examplePPICOD_one_iff]; norm_num

/-- In `examplePPICOD`, `(1, 2)` is not achievable even by a general nonlinear code over any finite
nontrivial alphabet `F`. -/
theorem not_isGenAchievable_examplePPICOD_one_two (F : Type*) [Finite F] [Nontrivial F] :
    ¬ examplePPICOD.IsGenAchievable F 1 2 := by
  rintro ⟨C, hs⟩; have h3 := C.satisfactionMetric_examplePPICOD_one; linarith

/-- In `examplePPICOD`, `(1, 4)` is not achievable even by a general nonlinear code over any finite
nontrivial alphabet `F`. -/
theorem not_isGenAchievable_examplePPICOD_one_four (F : Type*) [Finite F] [Nontrivial F] :
    ¬ examplePPICOD.IsGenAchievable F 1 4 := by
  rintro ⟨C, hs⟩; have h3 := C.satisfactionMetric_examplePPICOD_one; linarith

/-- **Proposition 2** (, lines 298–314): achievability of
`(ℓ, s)` does not imply achievability of `(ℓ, s')` for any `s' ≠ s`; specifically, for
`examplePPICOD` at `ℓ = 1` and `s = 3`, `(1, 3)` is achievable while `(1, s')` is unachievable for
every `s' ≠ 3` (even though `s' = 2` and `s' = 4` are achievable satisfaction metrics at `ℓ = 2`).
-/
theorem exists_isAchievable_and_forall_ne_not_isAchievable (F : Type*) [CommRing F] [Nontrivial F] :
    examplePPICOD.IsAchievable F 1 3 ∧ examplePPICOD.IsAchievableSatisfaction F 2 ∧
      examplePPICOD.IsAchievableSatisfaction F 4 ∧
      ∀ s' : ℝ, s' ≠ 3 → ¬ examplePPICOD.IsAchievable F 1 s' :=
  ⟨isAchievable_examplePPICOD_one_three F, ⟨2, isAchievable_examplePPICOD_two_two F⟩,
    ⟨2, isAchievable_examplePPICOD_two_four F⟩, fun s' hs' h ↦
      hs' ((isAchievable_examplePPICOD_one_iff F s').mp h)⟩

/-- **Proposition 2 (general codes)** (Section III-B, line 428): even without restricting to linear
encoding functions, achievability of `(ℓ, s)` does not imply achievability of `(ℓ, s')` for any
`s' ≠ s`. -/
theorem exists_isGenAchievable_and_forall_ne_not_isGenAchievable (F : Type*) [Finite F]
    [Nontrivial F] :
    examplePPICOD.IsGenAchievable F 1 3 ∧ examplePPICOD.IsGenAchievableSatisfaction F 2 ∧
      examplePPICOD.IsGenAchievableSatisfaction F 4 ∧
      ∀ s' : ℝ, s' ≠ 3 → ¬ examplePPICOD.IsGenAchievable F 1 s' := by
  have h13 : examplePPICOD.IsGenAchievable F 1 3 := by
    have hvalid : examplePPICOD.IsValidDecodingChoice ![2, 2] := fun i ↦ by
      fin_cases i <;> exact two_notMem_sideInfo_examplePPICOD _
    exact ⟨⟨fun x _ ↦ x 2, ![2, 2], hvalid, fun _ y _ ↦ y 0, fun i x ↦ by fin_cases i <;> rfl⟩,
      (satisfactionMetric_examplePPICOD_eq_three_iff hvalid).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hs2 : examplePPICOD.IsGenAchievableSatisfaction F 2 := by
    rw [examplePPICOD.isGenAchievableSatisfaction_iff_exists_validDecodingChoice]
    have hvalid : examplePPICOD.IsValidDecodingChoice ![2, 1] := fun i ↦ by
      fin_cases i <;> simp [examplePPICOD, examplePPICODMatrix]
    exact ⟨![2, 1], hvalid,
      (satisfactionMetric_examplePPICOD_eq_two_iff hvalid).mpr ⟨rfl, Or.inl rfl⟩⟩
  have hs4 : examplePPICOD.IsGenAchievableSatisfaction F 4 := by
    rw [examplePPICOD.isGenAchievableSatisfaction_iff_exists_validDecodingChoice]
    have hvalid : examplePPICOD.IsValidDecodingChoice ![0, 2] := fun i ↦ by
      fin_cases i <;> simp [examplePPICOD, examplePPICODMatrix]
    exact ⟨![0, 2], hvalid,
      (satisfactionMetric_examplePPICOD_eq_four_iff hvalid).mpr ⟨Or.inl rfl, rfl⟩⟩
  refine ⟨h13, hs2, hs4, fun s' hs' ⟨C, hCs⟩ ↦ ?_⟩
  exact hs' (hCs.symm.trans C.satisfactionMetric_examplePPICOD_one)

/-- **Figure 1 Feasible Region Characterization** (, lines 327–348): over any
nontrivial commutative ring `F`, the feasible region `ℛ` of `examplePPICOD` consists of all pairs
`(ℓ, s)` with `(s = 2 ∧ 2 ≤ ℓ)`, `(s = 3 ∧ 1 ≤ ℓ)`, or `(s = 4 ∧ 2 ≤ ℓ)`. -/
theorem feasibleRegion_examplePPICOD (F : Type*) [CommRing F] [Nontrivial F] :
    examplePPICOD.feasibleRegion F =
      {p : ℕ × ℝ | (p.2 = 2 ∧ 2 ≤ p.1) ∨ (p.2 = 3 ∧ 1 ≤ p.1) ∨ (p.2 = 4 ∧ 2 ≤ p.1)} := by
  ext ⟨ℓ, s⟩; simp only [PPICODProblem.mem_feasibleRegion_iff]
  change examplePPICOD.IsAchievable F ℓ s ↔ (s = 2 ∧ 2 ≤ ℓ) ∨ (s = 3 ∧ 1 ≤ ℓ) ∨ (s = 4 ∧ 2 ≤ ℓ)
  constructor
  · intro h
    have h0 : ℓ ≠ 0 := by rintro rfl; exact examplePPICOD.not_isAchievable_zero (by decide) s h
    obtain ⟨C, rfl⟩ := h
    have hmem := satisfactionMetric_examplePPICOD_mem C.validChoice
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hs | hs | hs
    · have h1 : ℓ ≠ 1 := by rintro rfl; exact not_isAchievable_examplePPICOD_one_two F ⟨C, hs⟩
      exact Or.inl ⟨hs, by omega⟩
    · exact Or.inr (Or.inl ⟨hs, by omega⟩)
    · have h1 : ℓ ≠ 1 := by rintro rfl; exact not_isAchievable_examplePPICOD_one_four F ⟨C, hs⟩
      exact Or.inr (Or.inr ⟨hs, by omega⟩)
  · rintro (⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩)
    · exact (isAchievable_examplePPICOD_two_two F).of_le examplePPICOD hℓ
    · exact (isAchievable_examplePPICOD_one_three F).of_le examplePPICOD hℓ
    · exact (isAchievable_examplePPICOD_two_four F).of_le examplePPICOD hℓ

/-- **Figure 1 Pareto Boundary Characterization** (, lines 327–348): over any
nontrivial commutative ring `F`, the Pareto boundary `ℛ^*` of `examplePPICOD` is `{(1, 3), (2, 2)}`
(the red circles in Figure 1). -/
theorem paretoRegion_examplePPICOD (F : Type*) [CommRing F] [Nontrivial F] :
    examplePPICOD.paretoRegion F = {(1, 3), (2, 2)} := by
  ext ⟨ℓ, s⟩
  simp only [PPICODProblem.paretoRegion_def, mem_paretoBoundary_iff,
    feasibleRegion_examplePPICOD F, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  change ((s = 2 ∧ 2 ≤ ℓ) ∨ (s = 3 ∧ 1 ≤ ℓ) ∨ (s = 4 ∧ 2 ≤ ℓ)) ∧
      (∀ q : ℕ × ℝ, ((q.2 = 2 ∧ 2 ≤ q.1) ∨ (q.2 = 3 ∧ 1 ≤ q.1) ∨ (q.2 = 4 ∧ 2 ≤ q.1)) →
        ¬ Dominates q (ℓ, s)) ↔ (ℓ = 1 ∧ s = 3) ∨ (ℓ = 2 ∧ s = 2)
  constructor
  · rintro ⟨(⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩), hnd⟩
    · right; refine ⟨?_, rfl⟩; by_contra hne
      have hgt : 2 < ℓ := by omega
      exact hnd (2, 2) (Or.inl ⟨rfl, le_rfl⟩) ⟨hgt.le, le_rfl, Or.inl hgt⟩
    · left; refine ⟨?_, rfl⟩; by_contra hne
      have hgt : 1 < ℓ := by omega
      exact hnd (1, 3) (Or.inr (Or.inl ⟨rfl, le_rfl⟩)) ⟨hgt.le, le_rfl, Or.inl hgt⟩
    · exfalso; exact hnd (2, 2) (Or.inl ⟨rfl, le_rfl⟩) ⟨hℓ, by norm_num, Or.inr (by norm_num)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Or.inr (Or.inl ⟨rfl, le_rfl⟩), ?_⟩
      rintro ⟨ℓ', s'⟩ (⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩) ⟨h1, h2, hlt | hlt⟩ <;>
        first | omega | linarith
    · refine ⟨Or.inl ⟨rfl, le_rfl⟩, ?_⟩
      rintro ⟨ℓ', s'⟩ (⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩ | ⟨rfl, hℓ⟩) ⟨h1, h2, hlt | hlt⟩ <;>
        first | omega | linarith

/-! ### 5. Section III-A: Bipartite Graph Representation and Example 1 -/

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-- The underlying undirected Mathlib `SimpleGraph (Fin n ⊕ Fin m)` of a PPICOD problem on the
disjoint union of receivers `Fin n` (`Sum.inl`) and messages `Fin m` (`Sum.inr`). -/
@[expose] def simpleGraph : SimpleGraph (Fin n ⊕ Fin m) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inr v => v ∉ prob.sideInfo u
    | Sum.inr v, Sum.inl u => v ∉ prob.sideInfo u
    | _, _ => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a ↦ by cases a <;> exact False.elim⟩

/-- Adjacency between receiver `Sum.inl u` and message `Sum.inr v` in `prob.simpleGraph` holds iff
`(u, v) ∈ prob.toBipartiteGraph.edges` (`v ∉ H_u`). -/
@[simp, grind =] theorem simpleGraph_adj_inl_inr (u : Fin n) (v : Fin m) :
    prob.simpleGraph.Adj (Sum.inl u) (Sum.inr v) ↔ v ∉ prob.sideInfo u := .rfl

/-- The underlying `SimpleGraph` of any PPICOD problem is bipartite between the receiver vertex set
`𝕌 = Set.range Sum.inl` and the message vertex set `[1:m] = Set.range Sum.inr`
(Section III-A, lines 353–354). -/
theorem isBipartiteWith_simpleGraph :
    prob.simpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨v, h⟩; cases h
  mem_of_adj a b hadj := by
    cases a <;> cases b
    · exact False.elim hadj
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim hadj

end PPICODProblem

/-- **Example 1 Edge Set** (, lines 359–368, Figure 2 `graph.pdf`):
the bipartite PPICOD graph of `examplePPICOD` has the 6 edges
`{(0, 0), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3)}` (in 1-indexed notation:
`{(r₁, 1), (r₁, 3), (r₁, 5), (r₂, 2), (r₂, 3), (r₂, 4)}`). -/
theorem examplePPICOD_edges_eq :
    examplePPICOD.toBipartiteGraph.edges =
      ({(0, 0), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3)} : Finset (Fin 2 × Fin 5)) := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [examplePPICOD, examplePPICODMatrix]

/-- **Example 1 Edge Weights** (, Figure 2 `graph.pdf`): the 6 edge
weights of `examplePPICOD.toBipartiteGraph` match Figure 2:
`w(r₁, 1) = 2`, `w(r₁, 3) = 1`, `w(r₁, 5) = 2`, `w(r₂, 2) = 1`, `w(r₂, 3) = 2`, `w(r₂, 4) = 1`. -/
theorem examplePPICOD_weights :
    examplePPICOD.toBipartiteGraph.weight (0, 0) = 2 ∧
      examplePPICOD.toBipartiteGraph.weight (0, 2) = 1 ∧
      examplePPICOD.toBipartiteGraph.weight (0, 4) = 2 ∧
      examplePPICOD.toBipartiteGraph.weight (1, 1) = 1 ∧
      examplePPICOD.toBipartiteGraph.weight (1, 2) = 2 ∧
      examplePPICOD.toBipartiteGraph.weight (1, 3) = 1 := by
  simp [examplePPICOD, examplePPICODMatrix, PPICODProblem.prefRank_def]

end Papers.arxiv_2305_06577
