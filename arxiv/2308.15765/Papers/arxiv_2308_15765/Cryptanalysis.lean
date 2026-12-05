/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski, "Cryptanalysis of a
   Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field",
   arXiv:2308.15765 (v3), https://arxiv.org/abs/2308.15765. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15765.GhaffariMostaghim
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination

/-!
# Cryptanalysis of the Ghaffari–Mostaghim Hash Function

This module formalizes Section 5 of Bianca Sosnovski,
*Cryptanalysis of a Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field*
(`arXiv:2308.15765v3`).

## Main definitions and results

* `ssHash2_eq_of_ssGroupHash_eq`, `isCollision_ssHash2_of_isCollision_ssGroupHash`:
  **Lemma 2** (Section 5, lines 286–304): every collision `(m, m')` for the Shpilrain–Sosnovski
  hash `H` is also a collision for the two-pass hash `H₂`.
* `gmHash2_eq_of_gmHash_eq_of_length_mod_eq`,
  `isCollision_gmHash2_of_isCollision_gmHash_of_length_mod_eq`,
  `isCollision_gmHash2_of_isCollision_gmHash_of_dvd_length`:
  **Lemma 1** (Section 5, lines 267–284): every collision `(m, m')` for `Ĥ` with
  `|m| ≡ |m'| (mod t)` (in particular when `t ∣ |m|` and `t ∣ |m'|`, where the proof's step
  `Ĥ(m ‖ s) = Ĥ(m) Ĥ(s)` holds) is also a collision for `Ĥ₂`.
* `spliceEvery`, `spliceEvery_injective`, `length_spliceEvery_mod`,
  `gmHash_spliceEvery_eq_ssGroupHash`, `gmHash_spliceEvery_eq_ssGroupHash_iff`:
  periodic block splicing inserting `b'` after every `t`-bit block of `m` (Section 5,
  lines 316–339), proving `m ≠ m' → m_* ≠ m_*'`, `|m_*| ≡ |m| (mod t)`, and the exact
  characterization `(∀ m, Ĥ(m_*) = H(m)) ↔ (t ∣ |b'| ∧ Ĥ(b') = g⁻¹)` for `t > 1`, `g ≠ 1`.
* `gmBlockHash`, `gmBlockHash_eq_ssGroupHash`, `isCollision_gmHash_spliceEvery`,
  `isCollision_gmHash2_spliceEvery`:
  the two-stage block model where `b'` is hashed by `H(b') = g⁻¹`, and the splicing collision
  reductions from `H` to `Ĥ` and `Ĥ₂`.
* `gmSwapBlock`, `gmSwapWord`, `gmSwapWord_injective`, `gmSwapStepRatio`,
  `gmHash_gmSwapWord_eq_iff`, `isCollision_gmHash_gmSwapWord`,
  `isCollision_gmHash2_gmSwapWord`, `exists_short_gmHash_gmHash2_collision`:
  unconditional direct reduction of `Ĥ`- and `Ĥ₂`-collisions to Monico's Modular Subset-Sum
  Problem `∑_{j=0}^{n-1} x_j R^j ≡ ∑_{j=0}^{n-1} x'_j R^j (mod p)` for all primes `p > 3`,
  periods `t > 1`, and perturbations `g`, together with polylogarithmic-length
  `t * (Nat.log 2 p + 1)` collision existence for both `Ĥ` and `Ĥ₂`.
-/

public section

namespace Papers.arxiv_2308_15765

open Matrix TauCeti

/-! ## Section 5: Lemma 2 (Collisions for `H` Yield Collisions for `H₂`) -/

/-- If two messages `m` and `m'` have the same `H`-hash (`ssGroupHash`), then they have the
same two-pass `H₂`-hash (`ssHash2`), following the five-step derivation of Lemma 2
(Section 5, lines 286–304). -/
theorem ssHash2_eq_of_ssGroupHash_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hH : ssGroupHash p hp m = ssGroupHash p hp m') :
    ssHash2 p hp encode c_rnd m = ssHash2 p hp encode c_rnd m' := by
  calc
    ssHash2 p hp encode c_rnd m =
        ssGroupHash p hp (m ++ xorPad encode c_rnd (ssGroupHash p hp m)) :=
      ssHash2_apply p hp encode c_rnd m
    _ = ssGroupHash p hp m *
          ssGroupHash p hp (xorPad encode c_rnd (ssGroupHash p hp m)) :=
      ssGroupHash_append p hp m _
    _ = ssGroupHash p hp m' *
          ssGroupHash p hp (xorPad encode c_rnd (ssGroupHash p hp m')) := by
      rw [hH]
    _ = ssGroupHash p hp (m' ++ xorPad encode c_rnd (ssGroupHash p hp m')) :=
      (ssGroupHash_append p hp m' _).symm
    _ = ssHash2 p hp encode c_rnd m' :=
      (ssHash2_apply p hp encode c_rnd m').symm

/-- **Lemma 2** (Section 5, lines 286–304): A collision `(m, m')` for `H` (`ssGroupHash`) is
also a collision for `H₂` (`ssHash2`). -/
theorem isCollision_ssHash2_of_isCollision_ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hcol : IsCollision (ssGroupHash p hp) m m') :
    IsCollision (ssHash2 p hp encode c_rnd) m m' := by
  rw [isCollision_iff] at hcol ⊢
  exact ⟨hcol.1, ssHash2_eq_of_ssGroupHash_eq p hp encode c_rnd hcol.2⟩

/-- Also at the concatenated input level `m ‖ (H(m) ⊕ c_rnd)`, distinct colliding inputs
`m ≠ m'` remain distinct after appending their common suffix `(H(m) ⊕ c_rnd)`. -/
theorem isCollision_ssGroupHash_padded_of_isCollision (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hcol : IsCollision (ssGroupHash p hp) m m') :
    IsCollision (ssGroupHash p hp)
      (m ++ xorPad encode c_rnd (ssGroupHash p hp m))
      (m' ++ xorPad encode c_rnd (ssGroupHash p hp m')) := by
  rw [isCollision_iff] at hcol ⊢
  refine ⟨?_, ?_⟩
  · rw [hcol.2]
    exact fun h ↦ hcol.1 (List.append_inj_left' h rfl)
  · rw [← ssHash2_apply, ← ssHash2_apply]
    exact ssHash2_eq_of_ssGroupHash_eq p hp encode c_rnd hcol.2

/-! ## Section 5: Lemma 1 (Collisions for `Ĥ` Yield Collisions for `Ĥ₂`) -/

/-- If `Ĥ(m) = Ĥ(m')` and `|m| ≡ |m'| (mod t)`, then `Ĥ₂(m) = Ĥ₂(m')`
(Section 5, Lemma 1, lines 267–284). -/
theorem gmHash2_eq_of_gmHash_eq_of_length_mod_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hH : gmHash p hp t g m = gmHash p hp t g m')
    (hmod : m.length % t = m'.length % t) :
    gmHash2 p hp t g encode c_rnd m = gmHash2 p hp t g encode c_rnd m' := by
  rw [gmHash2_apply, gmHash2_apply, gmHash_append, gmHash_append, hH,
    gmHashShift_eq_of_mod_eq p hp t g hmod (xorPad encode c_rnd (gmHash p hp t g m'))]

/-- When `t ∣ |m|` and `t ∣ |m'|`, the five-step multiplicative equation chain of the proof of
Lemma 1 (`Ĥ₂(m) = Ĥ(m) Ĥ(Ĥ(m) ⊕ c_rnd) = Ĥ(m') Ĥ(Ĥ(m') ⊕ c_rnd) = Ĥ₂(m')`, lines 275–281)
holds literally. -/
theorem gmHash2_eq_of_gmHash_eq_of_dvd_length (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hH : gmHash p hp t g m = gmHash p hp t g m')
    (hm : t ∣ m.length) (hm' : t ∣ m'.length) :
    gmHash2 p hp t g encode c_rnd m = gmHash2 p hp t g encode c_rnd m' := by
  calc
    gmHash2 p hp t g encode c_rnd m =
        gmHash p hp t g (m ++ xorPad encode c_rnd (gmHash p hp t g m)) :=
      gmHash2_apply p hp t g encode c_rnd m
    _ = gmHash p hp t g m *
          gmHash p hp t g (xorPad encode c_rnd (gmHash p hp t g m)) :=
      gmHash_append_of_dvd p hp t g _ hm
    _ = gmHash p hp t g m' *
          gmHash p hp t g (xorPad encode c_rnd (gmHash p hp t g m')) := by
      rw [hH]
    _ = gmHash p hp t g (m' ++ xorPad encode c_rnd (gmHash p hp t g m')) :=
      (gmHash_append_of_dvd p hp t g _ hm').symm
    _ = gmHash2 p hp t g encode c_rnd m' :=
      (gmHash2_apply p hp t g encode c_rnd m').symm

/-- **Lemma 1 (length-congruent form)** (Section 5, lines 267–284): Any collision `(m, m')` for
`Ĥ` (`gmHash`) with `|m| ≡ |m'| (mod t)` is also a collision for `Ĥ₂` (`gmHash2`). -/
theorem isCollision_gmHash2_of_isCollision_gmHash_of_length_mod_eq
    (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hcol : IsCollision (gmHash p hp t g) m m')
    (hmod : m.length % t = m'.length % t) :
    IsCollision (gmHash2 p hp t g encode c_rnd) m m' := by
  rw [isCollision_iff] at hcol ⊢
  exact ⟨hcol.1, gmHash2_eq_of_gmHash_eq_of_length_mod_eq p hp t g encode c_rnd hcol.2 hmod⟩

/-- **Lemma 1 (`t`-divisible form)** (Section 5, lines 267–284): Any collision `(m, m')` for
`Ĥ` (`gmHash`) whose lengths are multiples of `t` is also a collision for `Ĥ₂` (`gmHash2`). -/
theorem isCollision_gmHash2_of_isCollision_gmHash_of_dvd_length
    (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {m m' : List Bool} (hcol : IsCollision (gmHash p hp t g) m m')
    (hm : t ∣ m.length) (hm' : t ∣ m'.length) :
    IsCollision (gmHash2 p hp t g encode c_rnd) m m' := by
  rw [isCollision_iff] at hcol ⊢
  exact ⟨hcol.1, gmHash2_eq_of_gmHash_eq_of_dvd_length p hp t g encode c_rnd hcol.2 hm hm'⟩

/-! ## Section 5: Periodic Block Splicing and Sharp Cancellation Characterization -/

/-- Periodic block-splicing operator `m ↦ m_*` (Section 5, lines 316–318): inserts `b'`
immediately after every full `t`-bit block of `m`, transforming
`m = m₁ ⋯ m_t m_{t+1} ⋯ m_{l₁}` into `m_* = m₁ ⋯ m_t b' m_{t+1} ⋯ m_{l₁}`. -/
def spliceEvery (t : ℕ) (b' : List Bool) (m : List Bool) : List Bool :=
  if h : 0 < t ∧ t ≤ m.length then
    have : (m.drop t).length < m.length := by
      rw [List.length_drop]
      omega
    (m.take t ++ b') ++ spliceEvery t b' (m.drop t)
  else
    m
termination_by m.length

/-- When `t = 0`, `spliceEvery 0 b' m` leaves `m` unchanged. -/
theorem spliceEvery_zero (b' m : List Bool) :
    spliceEvery 0 b' m = m := by
  conv_lhs => rw [spliceEvery]
  simp

/-- When `m.length < t`, `spliceEvery t b' m` leaves `m` unchanged. -/
theorem spliceEvery_of_lt {t : ℕ} (b' : List Bool) {m : List Bool} (hlt : m.length < t) :
    spliceEvery t b' m = m := by
  conv_lhs => rw [spliceEvery]
  have hcond : ¬ (0 < t ∧ t ≤ m.length) := by omega
  simp [hcond]

@[simp]
theorem spliceEvery_nil (t : ℕ) (b' : List Bool) :
    spliceEvery t b' [] = [] := by
  conv_lhs => rw [spliceEvery]
  simp
  omega

/-- When `0 < t` and `B.length = t`, `spliceEvery t b' (B ++ rest)` splices `b'` after the
leading `t`-bit block `B` and recurses on `rest`. -/
theorem spliceEvery_append_of_length_eq {t : ℕ} (ht : 0 < t) (b' : List Bool)
    {B : List Bool} (hB : B.length = t) (rest : List Bool) :
    spliceEvery t b' (B ++ rest) = (B ++ b') ++ spliceEvery t b' rest := by
  conv_lhs => rw [spliceEvery]
  have hcond : 0 < t ∧ t ≤ (B ++ rest).length := by
    rw [List.length_append, hB]
    exact ⟨ht, Nat.le_add_right t rest.length⟩
  have htake : (B ++ rest).take t = B := by
    rw [← hB, List.take_append_of_le_length (le_refl _), List.take_length]
  have hdrop : (B ++ rest).drop t = rest := by
    rw [← hB, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
  simp only [hcond, and_self, ↓reduceDIte, htake, hdrop]

/-- If `m.length < t`, then `(spliceEvery t b' m).length < t`. -/
theorem length_spliceEvery_lt_of_lt {t : ℕ} (b' : List Bool) {m : List Bool}
    (hlt : m.length < t) :
    (spliceEvery t b' m).length < t := by
  rw [spliceEvery_of_lt b' hlt]
  exact hlt

/-- If `0 < t` and `t ≤ m.length`, then `t ≤ (spliceEvery t b' m).length`. -/
theorem le_length_spliceEvery_of_le {t : ℕ} (ht : 0 < t) (b' : List Bool) {m : List Bool}
    (hle : t ≤ m.length) :
    t ≤ (spliceEvery t b' m).length := by
  conv_rhs => rw [spliceEvery]
  have hcond : 0 < t ∧ t ≤ m.length := ⟨ht, hle⟩
  simp only [hcond, and_self, ↓reduceDIte, List.length_append, List.length_take]
  omega

/-- `spliceEvery t b'` is injective for every `t > 0` and every inserted block `b'`, so
`m ≠ m'` implies `m_* ≠ m_*'` (Section 5, line 320). -/
theorem spliceEvery_injective {t : ℕ} (ht : 0 < t) (b' : List Bool) :
    Function.Injective (spliceEvery t b') := by
  suffices ∀ n (m₁ m₂ : List Bool), m₁.length ≤ n →
      spliceEvery t b' m₁ = spliceEvery t b' m₂ → m₁ = m₂ by
    intro m₁ m₂ heq
    exact this m₁.length m₁ m₂ (le_refl _) heq
  intro n
  induction n with
  | zero =>
    intro m₁ m₂ hm₁ heq
    have hnil₁ : m₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil₁
    by_cases h₂ : m₂.length < t
    · simpa [spliceEvery_of_lt b' h₂] using heq.symm
    · have hle₂ : t ≤ (spliceEvery t b' m₂).length :=
        le_length_spliceEvery_of_le ht b' (by omega)
      rw [← heq, spliceEvery_nil] at hle₂
      simp at hle₂
      omega
  | succ n ih =>
    intro m₁ m₂ hm₁ heq
    by_cases h₁ : m₁.length < t
    · by_cases h₂ : m₂.length < t
      · rwa [spliceEvery_of_lt b' h₁, spliceEvery_of_lt b' h₂] at heq
      · have hlt₁ : (spliceEvery t b' m₁).length < t := length_spliceEvery_lt_of_lt b' h₁
        have hle₂ : t ≤ (spliceEvery t b' m₂).length :=
          le_length_spliceEvery_of_le ht b' (by omega)
        rw [heq] at hlt₁
        omega
    · by_cases h₂ : m₂.length < t
      · have hle₁ : t ≤ (spliceEvery t b' m₁).length :=
          le_length_spliceEvery_of_le ht b' (by omega)
        have hlt₂ : (spliceEvery t b' m₂).length < t := length_spliceEvery_lt_of_lt b' h₂
        rw [heq] at hle₁
        omega
      · have hB₁ : (m₁.take t).length = t := List.length_take_of_le (by omega)
        have hB₂ : (m₂.take t).length = t := List.length_take_of_le (by omega)
        have hm₁_decomp : m₁ = m₁.take t ++ m₁.drop t := (List.take_append_drop t m₁).symm
        have hm₂_decomp : m₂ = m₂.take t ++ m₂.drop t := (List.take_append_drop t m₂).symm
        rw [hm₁_decomp, hm₂_decomp,
          spliceEvery_append_of_length_eq ht b' hB₁,
          spliceEvery_append_of_length_eq ht b' hB₂] at heq
        have hlen_pre : (m₁.take t ++ b').length = (m₂.take t ++ b').length := by
          simp [hB₁, hB₂]
        have hpre : m₁.take t ++ b' = m₂.take t ++ b' :=
          List.append_inj_left heq hlen_pre
        have hpost : spliceEvery t b' (m₁.drop t) = spliceEvery t b' (m₂.drop t) :=
          List.append_inj_right heq hlen_pre
        have htake : m₁.take t = m₂.take t :=
          List.append_inj_left' hpre rfl
        have hdrop_le : (m₁.drop t).length ≤ n := by
          rw [List.length_drop]
          omega
        have hdrop : m₁.drop t = m₂.drop t :=
          ih (m₁.drop t) (m₂.drop t) hdrop_le hpost
        rw [hm₁_decomp, hm₂_decomp, htake, hdrop]

/-- When `t ∣ |b'|`, `spliceEvery t b' m` preserves the message length modulo `t`:
`|m_*| ≡ |m| (mod t)`. -/
theorem length_spliceEvery_mod {t : ℕ} (ht : 0 < t) {b' : List Bool}
    (hb' : t ∣ b'.length) (m : List Bool) :
    (spliceEvery t b' m).length % t = m.length % t := by
  suffices ∀ n (w : List Bool), w.length ≤ n →
      (spliceEvery t b' w).length % t = w.length % t from
    this m.length m (le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hnil]
  | succ n ih =>
    intro w hw
    by_cases hlt : w.length < t
    · rw [spliceEvery_of_lt b' hlt]
    · have hB : (w.take t).length = t := List.length_take_of_le (by omega)
      have hw_decomp : w = w.take t ++ w.drop t := (List.take_append_drop t w).symm
      have hdrop_le : (w.drop t).length ≤ n := by
        rw [List.length_drop]
        omega
      have ih_drop := ih (w.drop t) hdrop_le
      conv_lhs =>
        rw [hw_decomp, spliceEvery_append_of_length_eq ht b' hB]
      simp only [List.length_append, hB]
      have hdvd_pre : t ∣ (t + b'.length) := dvd_add dvd_rfl hb'
      rcases hdvd_pre with ⟨q, hq⟩
      rw [hq, Nat.mul_add_mod, ih_drop]
      conv_rhs => rw [hw_decomp, List.length_append, hB, Nat.add_mod_left]

/-- If `t ∣ |b'|` and `t ∣ |m|`, then `t ∣ |spliceEvery t b' m|`. -/
theorem dvd_length_spliceEvery {t : ℕ} (ht : 0 < t) {b' : List Bool}
    (hb' : t ∣ b'.length) {m : List Bool} (hm : t ∣ m.length) :
    t ∣ (spliceEvery t b' m).length := by
  rw [Nat.dvd_iff_mod_eq_zero, length_spliceEvery_mod ht hb' m]
  exact Nat.mod_eq_zero_of_dvd hm

/-- **Cancellation identity for `spliceEvery`** (Section 5, proof of Theorem, lines 322–339):
If `0 < t`, `t ∣ |b'|`, and `Ĥ(b') = g⁻¹`, then for every bit string `m ∈ {0, 1}*`,
splicing `b'` after every `t`-bit block of `m` cancels every periodic factor `g` and yields
`Ĥ(m_*) = H(m)`. -/
theorem gmHash_spliceEvery_eq_ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 0 < t) (g : TauCeti.AffineGroup (ZMod p))
    {b' : List Bool} (hb'_dvd : t ∣ b'.length)
    (hb'_hash : gmHash p hp t g b' = g⁻¹) (m : List Bool) :
    gmHash p hp t g (spliceEvery t b' m) = ssGroupHash p hp m := by
  suffices ∀ n (w : List Bool), w.length ≤ n →
      gmHash p hp t g (spliceEvery t b' w) = ssGroupHash p hp w from
    this m.length m (le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hnil]
  | succ n ih =>
    intro w hw
    by_cases hlt : w.length < t
    · rw [spliceEvery_of_lt b' hlt, gmHash_eq_ssGroupHash_of_lt p hp t g hlt]
    · have hB : (w.take t).length = t := List.length_take_of_le (by omega)
      have hw_decomp : w = w.take t ++ w.drop t := (List.take_append_drop t w).symm
      have hdrop_le : (w.drop t).length ≤ n := by
        rw [List.length_drop]
        omega
      have ih_drop := ih (w.drop t) hdrop_le
      conv_lhs =>
        rw [hw_decomp, spliceEvery_append_of_length_eq ht b' hB]
      have hdvd_B : t ∣ (w.take t).length := by rw [hB]
      have hdvd_Bb : t ∣ (w.take t ++ b').length := by
        rw [List.length_append, hB]
        exact dvd_add dvd_rfl hb'_dvd
      rw [gmHash_append_of_dvd p hp t g _ hdvd_Bb,
        gmHash_append_of_dvd p hp t g _ hdvd_B,
        gmHash_eq_ssGroupHash_mul_of_length_eq p hp ht g hB,
        hb'_hash, mul_inv_cancel_right, ih_drop]
      conv_rhs => rw [hw_decomp, ssGroupHash_append]

private theorem gmHashShift_eq_ssGroupHash_mul_of_add_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t offset : ℕ} (g : TauCeti.AffineGroup (ZMod p)) {w : List Bool}
    (hw : 0 < w.length) (hsum : offset + w.length = t) :
    gmHashShift p hp t g offset w = ssGroupHash p hp w * g := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos hw
  rw [← List.dropLast_append_getLast hne, gmHashShift_append, ssGroupHash_append]
  have hlt : offset + w.dropLast.length < t := by
    rw [List.length_dropLast]
    omega
  rw [gmHashShift_eq_ssGroupHash_of_lt p hp t g offset w.dropLast hlt]
  have hlast_pos : offset + w.dropLast.length + 1 = t := by
    rw [List.length_dropLast]
    omega
  have hlast : gmHashShift p hp t g (offset + w.dropLast.length) [w.getLast hne] =
      ssGen p hp (w.getLast hne) * g := by
    rw [gmHashShift_cons, gmHashShift_nil, mul_one, hlast_pos,
      gmStepFactor_of_dvd p hp t g dvd_rfl]
  rw [hlast, ssGroupHash_singleton, mul_assoc]

/-- **Necessary and sufficient characterization of `spliceEvery` cancellation**:
For any prime `p > 3`, period `t > 1`, non-identity perturbation `g ≠ 1`, and inserted block `b'`,
the bit-level splicing identity `Ĥ(spliceEvery t b' m) = H(m)` holds for every bit string `m`
if and only if `t ∣ |b'|` and `Ĥ(b') = g⁻¹`. -/
theorem gmHash_spliceEvery_eq_ssGroupHash_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) {g : TauCeti.AffineGroup (ZMod p)} (hg : g ≠ 1) (b' : List Bool) :
    (∀ m : List Bool, gmHash p hp t g (spliceEvery t b' m) = ssGroupHash p hp m) ↔
      t ∣ b'.length ∧ gmHash p hp t g b' = g⁻¹ := by
  have ht0 : 0 < t := by omega
  constructor
  · intro hall
    have hB_len : (List.replicate t false).length = t := List.length_replicate
    have h1 := hall (List.replicate t false)
    have hsp1 : spliceEvery t b' (List.replicate t false) = List.replicate t false ++ b' := by
      simpa using spliceEvery_append_of_length_eq ht0 b' hB_len []
    rw [hsp1, gmHash_append_of_dvd p hp t g b' (by rw [hB_len]),
      gmHash_eq_ssGroupHash_mul_of_length_eq p hp ht0 g hB_len] at h1
    have hmul : g * gmHash p hp t g b' = 1 := by
      have h1' : ssGroupHash p hp (List.replicate t false) * (g * gmHash p hp t g b') =
          ssGroupHash p hp (List.replicate t false) * 1 := by
        simpa [mul_assoc] using h1
      exact mul_left_cancel h1'
    have hb'_hash : gmHash p hp t g b' = g⁻¹ := inv_eq_of_mul_eq_one_right hmul |>.symm
    refine ⟨?_, hb'_hash⟩
    by_contra hndvd
    have hq_pos : 0 < b'.length % t := Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
    have hq_lt : b'.length % t < t := Nat.mod_lt _ ht0
    set r : ℕ := t - b'.length % t
    have hr_pos : 0 < r := by omega
    have hr_lt : r < t := by omega
    have hr_len : (List.replicate r false).length = r := List.length_replicate
    have h2 := hall (List.replicate t false ++ List.replicate r false)
    rw [spliceEvery_append_of_length_eq ht0 b' hB_len (List.replicate r false),
      spliceEvery_of_lt b' (by rw [hr_len]; exact hr_lt),
      gmHash_append,
      gmHash_append_of_dvd p hp t g b' (by rw [hB_len]),
      gmHash_eq_ssGroupHash_mul_of_length_eq p hp ht0 g hB_len,
      hb'_hash, mul_inv_cancel_right] at h2
    have hmod : (List.replicate t false ++ b').length % t = (b'.length % t) % t := by
      rw [List.length_append, hB_len, Nat.add_mod_left, Nat.mod_mod]
    rw [gmHashShift_eq_of_mod_eq p hp t g hmod,
      gmHashShift_eq_ssGroupHash_mul_of_add_eq p hp g (by rw [hr_len]; exact hr_pos)
        (by rw [hr_len]; omega),
      ssGroupHash_append, ← mul_assoc] at h2
    have h2' : ssGroupHash p hp (List.replicate t false ++ List.replicate r false) * g =
        ssGroupHash p hp (List.replicate t false ++ List.replicate r false) * 1 := by
      simpa [ssGroupHash_append] using h2
    exact hg (mul_left_cancel h2')
  · rintro ⟨hdvd, hhash⟩ m
    exact gmHash_spliceEvery_eq_ssGroupHash p hp ht0 g hdvd hhash m

/-- **Two-stage block model of the Theorem's equation chain** (Section 5, lines 323–328):
If `b'` is treated as an inserted compensation block evaluated via `H(b') = g⁻¹` after each
`t`-bit block of `m`, then each `t`-bit block `B` contributes `(H(B) * g) * H(b') = H(B)`,
so the block-level product equals `H(m)`. -/
def gmBlockHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (b' : List Bool) (m : List Bool) :
    TauCeti.AffineGroup (ZMod p) :=
  if h : 0 < t ∧ t ≤ m.length then
    have : (m.drop t).length < m.length := by
      rw [List.length_drop]
      omega
    (ssGroupHash p hp (m.take t) * g * ssGroupHash p hp b') *
      gmBlockHash p hp t g b' (m.drop t)
  else
    ssGroupHash p hp m
termination_by m.length

/-- When `t = 0`, `gmBlockHash p hp 0 g b' m` reduces to `ssGroupHash p hp m`. -/
theorem gmBlockHash_zero (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (g : TauCeti.AffineGroup (ZMod p)) (b' m : List Bool) :
    gmBlockHash p hp 0 g b' m = ssGroupHash p hp m := by
  conv_lhs => rw [gmBlockHash]
  simp

/-- When `m.length < t`, `gmBlockHash p hp t g b' m` reduces to `ssGroupHash p hp m`. -/
theorem gmBlockHash_of_lt (p : ℕ) [Fact p.Prime] (hp : 3 < p) (t : ℕ)
    (g : TauCeti.AffineGroup (ZMod p)) (b' : List Bool) {m : List Bool} (hlt : m.length < t) :
    gmBlockHash p hp t g b' m = ssGroupHash p hp m := by
  conv_lhs => rw [gmBlockHash]
  have hcond : ¬ (0 < t ∧ t ≤ m.length) := by omega
  simp [hcond]

@[simp]
theorem gmBlockHash_nil (p : ℕ) [Fact p.Prime] (hp : 3 < p) (t : ℕ)
    (g : TauCeti.AffineGroup (ZMod p)) (b' : List Bool) :
    gmBlockHash p hp t g b' [] = 1 := by
  conv_lhs => rw [gmBlockHash]
  simp
  omega

/-- When `0 < t` and `B.length = t`, `gmBlockHash` peels off the leading `t`-bit block `B`
with perturbation `g * ssGroupHash p hp b'` and recurses on `rest`. -/
theorem gmBlockHash_append_of_length_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p) {t : ℕ} (ht : 0 < t)
    (g : TauCeti.AffineGroup (ZMod p)) (b' : List Bool) {B : List Bool} (hB : B.length = t)
    (rest : List Bool) :
    gmBlockHash p hp t g b' (B ++ rest) =
      (ssGroupHash p hp B * g * ssGroupHash p hp b') * gmBlockHash p hp t g b' rest := by
  conv_lhs => rw [gmBlockHash]
  have hcond : 0 < t ∧ t ≤ (B ++ rest).length := by
    rw [List.length_append, hB]
    exact ⟨ht, Nat.le_add_right t rest.length⟩
  have htake : (B ++ rest).take t = B := by
    rw [← hB, List.take_append_of_le_length (le_refl _), List.take_length]
  have hdrop : (B ++ rest).drop t = rest := by
    rw [← hB, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
  simp only [hcond, and_self, ↓reduceDIte, htake, hdrop]

/-- In the block-level model `gmBlockHash`, any `H`-preimage `H(b') = g⁻¹` cancels `g` after
every `t`-bit block of `m` to produce `H(m)` (Section 5, lines 323–328). -/
theorem gmBlockHash_eq_ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {b' : List Bool}
    (hb' : ssGroupHash p hp b' = g⁻¹) (m : List Bool) :
    gmBlockHash p hp t g b' m = ssGroupHash p hp m := by
  suffices ∀ n (w : List Bool), w.length ≤ n →
      gmBlockHash p hp t g b' w = ssGroupHash p hp w from
    this m.length m (le_refl _)
  intro n
  induction n with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    conv_lhs => rw [gmBlockHash]
    simp
    omega
  | succ n ih =>
    intro w hw
    conv_lhs => rw [gmBlockHash]
    by_cases hcond : 0 < t ∧ t ≤ w.length
    · have hdrop_le : (w.drop t).length ≤ n := by
        rw [List.length_drop]
        omega
      have ih_drop := ih (w.drop t) hdrop_le
      simp only [hcond, and_self, ↓reduceDIte, hb', mul_inv_cancel_right, ih_drop]
      rw [← ssGroupHash_append, List.take_append_drop]
    · simp [hcond]

/-- **Collision reduction from `H` to `Ĥ` via `spliceEvery`** (Section 5, lines 315–339):
Given `b'` with `t ∣ |b'|` and `Ĥ(b') = g⁻¹`, any collision `(m, m')` for `H` (`ssGroupHash`)
is transformed by `spliceEvery t b'` into a collision `(m_*, m_*')` for `Ĥ` (`gmHash`). -/
theorem isCollision_gmHash_spliceEvery (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 0 < t) (g : TauCeti.AffineGroup (ZMod p))
    {b' : List Bool} (hb'_dvd : t ∣ b'.length)
    (hb'_hash : gmHash p hp t g b' = g⁻¹)
    {m m' : List Bool} (hcol : IsCollision (ssGroupHash p hp) m m') :
    IsCollision (gmHash p hp t g) (spliceEvery t b' m) (spliceEvery t b' m') := by
  rw [isCollision_iff] at hcol ⊢
  refine ⟨?_, ?_⟩
  · exact fun heq ↦ hcol.1 (spliceEvery_injective ht b' heq)
  · rw [gmHash_spliceEvery_eq_ssGroupHash p hp ht g hb'_dvd hb'_hash m,
      gmHash_spliceEvery_eq_ssGroupHash p hp ht g hb'_dvd hb'_hash m', hcol.2]

/-- **Collision reduction from `H` to `Ĥ₂` via `spliceEvery` and Lemma 1**
(Section 5, proof of Theorem, lines 313–353):
Given `b'` with `t ∣ |b'|` and `Ĥ(b') = g⁻¹`, any collision `(m, m')` for `H` with
`|m| ≡ |m'| (mod t)` is transformed by `spliceEvery t b'` into a collision `(m_*, m_*')`
for `Ĥ₂` (`gmHash2`). -/
theorem isCollision_gmHash2_spliceEvery (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 0 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {b' : List Bool} (hb'_dvd : t ∣ b'.length)
    (hb'_hash : gmHash p hp t g b' = g⁻¹)
    {m m' : List Bool} (hcol : IsCollision (ssGroupHash p hp) m m')
    (hmod : m.length % t = m'.length % t) :
    IsCollision (gmHash2 p hp t g encode c_rnd)
      (spliceEvery t b' m) (spliceEvery t b' m') := by
  apply isCollision_gmHash2_of_isCollision_gmHash_of_length_mod_eq p hp t g encode c_rnd
  · exact isCollision_gmHash_spliceEvery p hp ht g hb'_dvd hb'_hash hcol
  · rw [length_spliceEvery_mod ht hb'_dvd m, length_spliceEvery_mod ht hb'_dvd m', hmod]

/-! ## Section 5: Direct Monico Modular Subset-Sum Reduction for `Ĥ` and `Ĥ₂` -/

/-- A `t`-bit swap block (`t > 1`): `01 ‖ 0^{t-2}` for `false` and `10 ‖ 0^{t-2}` for `true`.
Under `Ĥ`, both blocks share the same linear slope `R = 6 * 2^(t-2) * affineLinear g` while their
translation coefficients differ by exactly `1` in `ZMod p`. -/
def gmSwapBlock (t : ℕ) (b : Bool) : List Bool :=
  monicoPairBits b ++ List.replicate (t - 2) false

@[simp]
theorem gmSwapBlock_apply (t : ℕ) (b : Bool) :
    gmSwapBlock t b = monicoPairBits b ++ List.replicate (t - 2) false := by
  rfl

theorem length_gmSwapBlock {t : ℕ} (ht : 1 < t) (b : Bool) :
    (gmSwapBlock t b).length = t := by
  cases b <;> simp [gmSwapBlock] <;> omega

theorem gmSwapBlock_injective (t : ℕ) : Function.Injective (gmSwapBlock t) := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [gmSwapBlock] at h ⊢

/-- Concatenation of `t`-bit swap blocks determined by a bit vector `x ∈ {0, 1}^n`, having total
length `t * n` (divisible by `t`). -/
def gmSwapWord (t : ℕ) (x : List Bool) : List Bool :=
  x.flatMap (gmSwapBlock t)

theorem gmSwapWord_apply (t : ℕ) (x : List Bool) :
    gmSwapWord t x = x.flatMap (gmSwapBlock t) := by
  rfl

@[simp]
theorem gmSwapWord_nil (t : ℕ) : gmSwapWord t [] = [] := by
  rfl

@[simp]
theorem gmSwapWord_cons (t : ℕ) (b : Bool) (rest : List Bool) :
    gmSwapWord t (b :: rest) = gmSwapBlock t b ++ gmSwapWord t rest := by
  rfl

@[simp]
theorem gmSwapWord_append (t : ℕ) (x y : List Bool) :
    gmSwapWord t (x ++ y) = gmSwapWord t x ++ gmSwapWord t y := by
  simp [gmSwapWord, List.flatMap_append]

theorem length_gmSwapWord {t : ℕ} (ht : 1 < t) (x : List Bool) :
    (gmSwapWord t x).length = t * x.length := by
  induction x with
  | nil => simp [gmSwapWord]
  | cons b rest ih =>
    simp only [gmSwapWord, List.flatMap_cons, List.length_append, length_gmSwapBlock ht,
      List.length_cons]
    rw [show (rest.flatMap (gmSwapBlock t)).length = t * rest.length from ih]
    ring

theorem dvd_length_gmSwapWord {t : ℕ} (ht : 1 < t) (x : List Bool) :
    t ∣ (gmSwapWord t x).length :=
  ⟨x.length, length_gmSwapWord ht x⟩

/-- `gmSwapWord t` is injective for every `t > 1`. -/
theorem gmSwapWord_injective {t : ℕ} (ht : 1 < t) :
    Function.Injective (gmSwapWord t) := by
  intro x₁
  induction x₁ with
  | nil =>
    intro x₂ h
    cases x₂ with
    | nil => rfl
    | cons b₂ r₂ =>
      have hlen := congrArg List.length h
      simp only [gmSwapWord, List.flatMap_nil, List.flatMap_cons, List.length_nil,
        List.length_append, length_gmSwapBlock ht] at hlen
      omega
  | cons b₁ r₁ ih =>
    intro x₂ h
    cases x₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [gmSwapWord, List.flatMap_nil, List.flatMap_cons, List.length_nil,
        List.length_append, length_gmSwapBlock ht] at hlen
      omega
    | cons b₂ r₂ =>
      simp only [gmSwapWord, List.flatMap_cons] at h
      have hlen : (gmSwapBlock t b₁).length = (gmSwapBlock t b₂).length := by
        rw [length_gmSwapBlock ht, length_gmSwapBlock ht]
      have hhead : gmSwapBlock t b₁ = gmSwapBlock t b₂ := List.append_inj_left h hlen
      have htail : gmSwapWord t r₁ = gmSwapWord t r₂ := List.append_inj_right h hlen
      rw [gmSwapBlock_injective t hhead, ih htail]

/-- The common linear multiplier `R = 6 * 2^(t - 2) * affineLinear g ∈ ZMod p` of every
`t`-bit swap block under `Ĥ`. -/
def gmSwapStepRatio (p : ℕ) (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) : ZMod p :=
  6 * (2 : ZMod p) ^ (t - 2) * affineLinear g

@[simp]
theorem gmSwapStepRatio_apply (p : ℕ) (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) :
    gmSwapStepRatio p t g = 6 * (2 : ZMod p) ^ (t - 2) * affineLinear g := by
  rfl

private theorem gmHash_gmSwapBlock (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p)) (b : Bool) :
    gmHash p hp t g (gmSwapBlock t b) =
      ssGroupHash p hp (monicoPairBits b) *
        (ssGroupHash p hp (List.replicate (t - 2) false) * g) := by
  rw [gmHash_eq_ssGroupHash_mul_of_length_eq p hp (by omega) g (length_gmSwapBlock ht b),
    gmSwapBlock, ssGroupHash_append, mul_assoc]

theorem affineLinear_gmHash_gmSwapBlock (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p)) (b : Bool) :
    affineLinear (gmHash p hp t g (gmSwapBlock t b)) = gmSwapStepRatio p t g := by
  rw [gmHash_gmSwapBlock p hp ht g b, affineLinear_mul, affineLinear_mul,
    affineLinear_ssGroupHash_monicoPairBits, affineLinear_ssGroupHash,
    countZeros_replicate_false, countOnes_replicate_false]
  simp only [pow_zero, mul_one, gmSwapStepRatio, mul_assoc]

theorem affineTranslation_gmHash_gmSwapBlock_sub (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p)) (b : Bool) :
    affineTranslation (gmHash p hp t g (gmSwapBlock t b)) -
      affineTranslation (gmHash p hp t g (gmSwapBlock t false)) =
      if b then 1 else 0 := by
  rw [gmHash_gmSwapBlock p hp ht g b, gmHash_gmSwapBlock p hp ht g false]
  simp only [affineTranslation_mul, affineTranslation_ssGroupHash_monicoPairBits,
    affineLinear_ssGroupHash_monicoPairBits, Bool.false_eq_true, ↓reduceIte]
  ring

theorem affineLinear_gmHash_gmSwapWord (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p)) (x : List Bool) :
    affineLinear (gmHash p hp t g (gmSwapWord t x)) =
      (gmSwapStepRatio p t g) ^ x.length := by
  induction x with
  | nil => simp [gmSwapWord]
  | cons b rest ih =>
    have hB : t ∣ (gmSwapBlock t b).length := by rw [length_gmSwapBlock ht b]
    simp only [gmSwapWord, List.flatMap_cons]
    rw [gmHash_append_of_dvd p hp t g _ hB, affineLinear_mul,
      affineLinear_gmHash_gmSwapBlock p hp ht g b,
      show affineLinear (gmHash p hp t g (rest.flatMap (gmSwapBlock t))) =
        (gmSwapStepRatio p t g) ^ rest.length from ih,
      List.length_cons, pow_succ']

theorem affineTranslation_gmHash_gmSwapWord_sub_base (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p)) (x : List Bool) :
    affineTranslation (gmHash p hp t g (gmSwapWord t x)) -
      affineTranslation (gmHash p hp t g (gmSwapWord t (List.replicate x.length false))) =
      modularSubsetSum p (gmSwapStepRatio p t g) x := by
  induction x with
  | nil => simp [gmSwapWord]
  | cons b rest ih =>
    have hB : t ∣ (gmSwapBlock t b).length := by rw [length_gmSwapBlock ht b]
    have hB0 : t ∣ (gmSwapBlock t false).length := by rw [length_gmSwapBlock ht false]
    simp only [gmSwapWord, List.length_cons, List.replicate_succ, List.flatMap_cons,
      modularSubsetSum_cons]
    rw [gmHash_append_of_dvd p hp t g _ hB, gmHash_append_of_dvd p hp t g _ hB0,
      affineTranslation_mul, affineTranslation_mul,
      affineLinear_gmHash_gmSwapBlock p hp ht g b,
      affineLinear_gmHash_gmSwapBlock p hp ht g false]
    have hblk := affineTranslation_gmHash_gmSwapBlock_sub p hp ht g b
    have ih' :
        affineTranslation (gmHash p hp t g (rest.flatMap (gmSwapBlock t))) -
          affineTranslation
            (gmHash p hp t g ((List.replicate rest.length false).flatMap (gmSwapBlock t))) =
          modularSubsetSum p (gmSwapStepRatio p t g) rest := ih
    linear_combination hblk + gmSwapStepRatio p t g * ih'

/-- **Direct Monico Modular Subset-Sum Characterization for `Ĥ`**:
For every prime `p > 3`, period `t > 1`, perturbation `g ∈ AffineGroup (ZMod p)`, and
equal-length bit vectors `x, x' ∈ {0, 1}^n`, the `t`-divisible words `gmSwapWord t x` and
`gmSwapWord t x'` collide under `Ĥ` if and only if they have the same modular subset sum
`∑_{j=0}^{n-1} x_j R^j ≡ ∑_{j=0}^{n-1} x'_j R^j (mod p)` with `R = 6 * 2^(t-2) * affineLinear g`. -/
theorem gmHash_gmSwapWord_eq_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    {x x' : List Bool} (hlen : x.length = x'.length) :
    gmHash p hp t g (gmSwapWord t x) = gmHash p hp t g (gmSwapWord t x') ↔
      modularSubsetSum p (gmSwapStepRatio p t g) x =
        modularSubsetSum p (gmSwapStepRatio p t g) x' := by
  rw [affineGroup_ext_iff]
  have hlin : affineLinear (gmHash p hp t g (gmSwapWord t x)) =
      affineLinear (gmHash p hp t g (gmSwapWord t x')) := by
    rw [affineLinear_gmHash_gmSwapWord p hp ht g x,
      affineLinear_gmHash_gmSwapWord p hp ht g x', hlen]
  have htr1 := affineTranslation_gmHash_gmSwapWord_sub_base p hp ht g x
  have htr2 := affineTranslation_gmHash_gmSwapWord_sub_base p hp ht g x'
  rw [hlen] at htr1
  constructor
  · rintro ⟨_, htr⟩
    rw [← htr1, ← htr2, htr]
  · intro hsum
    refine ⟨hlin, ?_⟩
    linear_combination htr1 - htr2 + hsum

/-- **Direct Monico collision reduction for `Ĥ`** (unconditional over all `p > 3`, `t > 1`, `g`):
any distinct equal-length bit vectors `x ≠ x'` solving `∑ x_j R^j = ∑ x'_j R^j` in `ZMod p`
yield a collision `(gmSwapWord t x, gmSwapWord t x')` for `Ĥ`. -/
theorem isCollision_gmHash_gmSwapWord (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    {x x' : List Bool} (hlen : x.length = x'.length) (hne : x ≠ x')
    (hsum : modularSubsetSum p (gmSwapStepRatio p t g) x =
      modularSubsetSum p (gmSwapStepRatio p t g) x') :
    IsCollision (gmHash p hp t g) (gmSwapWord t x) (gmSwapWord t x') := by
  rw [isCollision_iff]
  exact ⟨fun h ↦ hne (gmSwapWord_injective ht h),
    (gmHash_gmSwapWord_eq_iff p hp ht g hlen).mpr hsum⟩

/-- **Direct Monico collision reduction for `Ĥ₂`** (via repaired Lemma 1, unconditional over all
`p > 3`, `t > 1`, `g`, `encode`, `c_rnd`):
any distinct equal-length bit vectors `x ≠ x'` solving `∑ x_j R^j = ∑ x'_j R^j` in `ZMod p`
yield a collision `(gmSwapWord t x, gmSwapWord t x')` for `Ĥ₂`. -/
theorem isCollision_gmHash2_gmSwapWord (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {x x' : List Bool} (hlen : x.length = x'.length) (hne : x ≠ x')
    (hsum : modularSubsetSum p (gmSwapStepRatio p t g) x =
      modularSubsetSum p (gmSwapStepRatio p t g) x') :
    IsCollision (gmHash2 p hp t g encode c_rnd) (gmSwapWord t x) (gmSwapWord t x') :=
  isCollision_gmHash2_of_isCollision_gmHash_of_dvd_length p hp t g encode c_rnd
    (isCollision_gmHash_gmSwapWord p hp ht g hlen hne hsum)
    (dvd_length_gmSwapWord ht x) (dvd_length_gmSwapWord ht x')

/-- **Existence of short (`O(t log p)`-bit) simultaneous collisions for `Ĥ` and `Ĥ₂`**:
For every prime `p > 3`, period `t > 1`, perturbation `g ∈ AffineGroup (ZMod p)`, and XOR-padding
parameters `encode`, `c_rnd`, there exist distinct messages `m ≠ m'` of exact length
`t * (Nat.log 2 p + 1)` forming a simultaneous collision for both `Ĥ` and `Ĥ₂`, obtained via the
Monico modular subset-sum map `gmSwapWord t`. -/
theorem exists_short_gmHash_gmHash2_collision (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool) :
    ∃ m m' : List Bool,
      m.length = t * (Nat.log 2 p + 1) ∧
      m'.length = t * (Nat.log 2 p + 1) ∧
      IsCollision (gmHash p hp t g) m m' ∧
      IsCollision (gmHash2 p hp t g encode c_rnd) m m' := by
  have : NeZero p := ⟨by omega⟩
  set n : ℕ := Nat.log 2 p + 1
  let f : (Fin n → Bool) → ZMod p :=
    fun v ↦ modularSubsetSum p (gmSwapStepRatio p t g) (List.ofFn v)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin n → Bool) := by
    rw [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  obtain ⟨v₁, v₂, hv_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hx_ne : List.ofFn v₁ ≠ List.ofFn v₂ := fun h ↦ hv_ne (List.ofFn_injective h)
  have hx_len : (List.ofFn v₁).length = (List.ofFn v₂).length := by
    simp
  refine ⟨gmSwapWord t (List.ofFn v₁), gmSwapWord t (List.ofFn v₂), ?_, ?_,
    isCollision_gmHash_gmSwapWord p hp ht g hx_len hx_ne hfeq,
    isCollision_gmHash2_gmSwapWord p hp ht g encode c_rnd hx_len hx_ne hfeq⟩
  · rw [length_gmSwapWord ht, List.length_ofFn]
  · rw [length_gmSwapWord ht, List.length_ofFn]

/-- **Main Theorem (splicing reduction form)** (Section 5, lines 307–354):
Given any `t`-divisible `Ĥ`-preimage `b'` of `g⁻¹` and any `H`-collision `(m, m')` with
`|m| ≡ |m'| (mod t)`, both `Ĥ` and `Ĥ₂` have collisions. -/
theorem ghaffariMostaghim_hasCollision_via_spliceEvery (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 0 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    {b' : List Bool} (hb'_dvd : t ∣ b'.length)
    (hb'_hash : gmHash p hp t g b' = g⁻¹)
    {m m' : List Bool} (hcol : IsCollision (ssGroupHash p hp) m m')
    (hmod : m.length % t = m'.length % t) :
    HasCollision (gmHash p hp t g) ∧ HasCollision (gmHash2 p hp t g encode c_rnd) := by
  rw [hasCollision_iff, hasCollision_iff]
  exact ⟨⟨spliceEvery t b' m, spliceEvery t b' m',
      isCollision_gmHash_spliceEvery p hp ht g hb'_dvd hb'_hash hcol⟩,
    ⟨spliceEvery t b' m, spliceEvery t b' m',
      isCollision_gmHash2_spliceEvery p hp ht g encode c_rnd hb'_dvd hb'_hash hcol hmod⟩⟩

/-- **Main Theorem (collision existence)** (Section 1, lines 115–116; Section 5, lines 307–354):
For every prime `p > 3`, period `t > 1`, perturbation `g ∈ AffineGroup (ZMod p)`, and XOR-padding
parameters `encode`, `c_rnd`, both `Ĥ` and `Ĥ₂` have collisions (realized in bit length
`t * (Nat.log 2 p + 1)` via `gmSwapWord` in `exists_short_gmHash_gmHash2_collision`). -/
theorem ghaffariMostaghim_hasCollision (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool) :
    HasCollision (gmHash p hp t g) ∧ HasCollision (gmHash2 p hp t g encode c_rnd) := by
  rw [hasCollision_iff, hasCollision_iff]
  obtain ⟨m, m', _, _, hgm, hgm2⟩ :=
    exists_short_gmHash_gmHash2_collision p hp ht g encode c_rnd
  exact ⟨⟨m, m', hgm⟩, ⟨m, m', hgm2⟩⟩

/-- **Main Theorem (mathematical non-collision-freeness of `Ĥ₂`)** (Section 5, lines 307–308):
The Ghaffari–Mostaghim hash function `Ĥ₂` is not collision-free (`¬ CollisionFree`) for any prime
`p > 3`, period `t > 1`, perturbation `g`, and XOR-padding parameters `encode`, `c_rnd`. -/
theorem ghaffariMostaghim_gmHash2_not_collisionFree (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool) :
    ¬ CollisionFree (gmHash2 p hp t g encode c_rnd) := by
  rw [collisionFree_iff, not_not]
  exact (ghaffariMostaghim_hasCollision p hp ht g encode c_rnd).2

end Papers.arxiv_2308_15765
