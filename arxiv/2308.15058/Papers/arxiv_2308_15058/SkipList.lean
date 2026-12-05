module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aljoscha Meyer, "Better Prefix
   Authentication", arXiv:2308.15058, https://arxiv.org/abs/2308.15058. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.RelIso.Basic
public import Papers.arxiv_2308_15058.LinkingScheme
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-`b` Skip List Linking Schemes (`SLLS_b`)

This module formalizes the unified base-`b` skip list linking scheme `SLLS_b` (`b ≥ 2`),
specializing to `SLLS_2` (Section 4, `main.tex:493-573`), `SLLS_3` (Section 5,
`main.tex:600-638`), and arbitrary integer bases `b ≥ 2` (`main.tex:681`), together with the
linear-size vertex and out-degree bounds (`main.tex:685`).

As documented in `README.md` (`## Formalization Notes`), we include the spine edges
`((b^k, k), (b^(k-1), k-1))` for `k ≥ 1` so that every vertebra `(b^t, t)` has its skip edge
pointing directly to `(b^(t-1), t-1)`, making `SLLS_2 \ ℕ` isomorphic to Buldas et al.'s
`G_{ls2} \ ℕ`, `SLLS_3 \ ℕ` isomorphic to Buldas–Laud's `G_{opt} \ ℕ`, and `SLLS_b` achieve
positional certificate size `b · ⌈log_b n⌉` for all `b ≥ 2` and `n ≥ 2`.

## Main definitions

* `Papers.arxiv_2308_15058.maxpow`: highest exponent `p` with `b ^ p ∣ n` (`main.tex:495`),
  implemented directly via Mathlib's `padicValNat`.
* `Papers.arxiv_2308_15058.SkipVertex` and `SllsVertex`: internal vertices `(n, k)` with
  `n ≥ 1` and `b ^ k ∣ n`, and full vertex set `SkipVertex b ⊕ ℕ+` (`main.tex:500, 605`).
* `Papers.arxiv_2308_15058.sllsInternalDigraph`, `sllsDigraph`, and `sllsLinkingScheme`:
  internal and full skip-list digraphs and `LinkingScheme` instance.
* `Papers.arxiv_2308_15058.SkipVertex.rankIso`: order isomorphism `SkipVertex b ≃o ℕ+`
  computing the longest-path vertex count to `(1, 0)` (`main.tex:519`).
* `Papers.arxiv_2308_15058.sllsAntimonotoneGraph`: the induced `AntimonotoneGraph` on `ℕ+`.
* `Papers.arxiv_2308_15058.prefixVertices`: finite vertex set of the prefix subgraph for a
  sequence of length `n` (`main.tex:685`).

## Main results

* `sllsInternal_relIso_antimonotone`: exact digraph isomorphism `RelIso` between
  `sllsInternalDigraph b hb` and `(sllsAntimonotoneGraph b hb).digraph`.
* `sllsInternal_longest_path_length`: the longest directed path from `v` to `(1, 0)` in
  `sllsInternalDigraph b hb` has exactly `(rankIso b hb v).val` vertices (`main.tex:519`).
* `vertebra_barrier`: no edge of `sllsInternalDigraph b hb` can jump strictly over a vertebra
  `(b ^ s, s)`.
* `sllsOut_card_le_two`: every vertex of `SLLS_b` has out-degree at most `2` (`main.tex:685`).
* `prefixVertices_card_le` and `slls_prefixVertices_card_lt_three_mul`: linear prefix-subgraph
  vertex bound (`≤ 2n + (n - 1) / (b - 1)`, hence `< 3n` for `SLLS_2` and `SLLS_3`,
  `main.tex:685`).
-/

public section

namespace Papers.arxiv_2308_15058

/-! ### `maxpow` via Mathlib's `padicValNat` / `multiplicity` -/

/-- The largest natural number `p` such that `b ^ p ∣ n` (`main.tex:495`), implemented directly
via Mathlib's `padicValNat b n` (which equals `multiplicity b n` for all `b, n : ℕ`). -/
@[expose] def maxpow (b n : ℕ) : ℕ :=
  padicValNat b n

/-- Characterization of `b ^ k ∣ n` via `maxpow b n` for any base `b ≥ 2` and `n > 0`. -/
theorem pow_dvd_iff_le_maxpow {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (k : ℕ) :
    b ^ k ∣ n ↔ k ≤ maxpow b n := by
  rw [maxpow, Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by omega) (Nat.ne_of_gt hn)

/-- For `b ≥ 2` and `n > 0`, `b ^ maxpow b n` divides `n`. -/
theorem pow_maxpow_dvd {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : b ^ maxpow b n ∣ n :=
  (pow_dvd_iff_le_maxpow hb hn (maxpow b n)).mpr (le_refl _)

/-- For `b ≥ 2` and `n > 0`, `b ^ (maxpow b n + 1)` does not divide `n`. -/
theorem not_pow_succ_maxpow_dvd {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ¬ b ^ (maxpow b n + 1) ∣ n := by
  rw [pow_dvd_iff_le_maxpow hb hn]
  omega

/-- Exact value of `maxpow b (b ^ k)` for `b ≥ 2`. -/
theorem maxpow_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : maxpow b (b ^ k) = k := by
  rw [maxpow, Nat.padicValNat_def]
  exact multiplicity_base_pow (by omega) k

/-- Uniqueness criterion for `maxpow b n`. -/
theorem maxpow_eq_of_dvd_of_not_dvd {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hdvd : b ^ k ∣ n) (hndvd : ¬ b ^ (k + 1) ∣ n) : maxpow b n = k := by
  have hle : k ≤ maxpow b n := (pow_dvd_iff_le_maxpow hb hn k).mp hdvd
  have hlt : ¬ k + 1 ≤ maxpow b n := fun h ↦ hndvd ((pow_dvd_iff_le_maxpow hb hn (k + 1)).mpr h)
  omega

/-- `maxpow b 1 = 0` for `b ≥ 2`. -/
theorem maxpow_one {b : ℕ} (hb : 2 ≤ b) : maxpow b 1 = 0 := by
  simpa using maxpow_pow hb 0

/-- For `b ≥ 2`, `b ^ (k + 1) ∣ L`, and `1 ≤ j < b`, the highest power of `b` dividing
`L + j * b ^ k` is exactly `k`. -/
theorem maxpow_add_mul_pow {b L j k : ℕ} (hb : 2 ≤ b) (hL : b ^ (k + 1) ∣ L)
    (hj1 : 1 ≤ j) (hjb : j < b) : maxpow b (L + j * b ^ k) = k := by
  have hpos : 0 < L + j * b ^ k := by
    have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
    have hmul : 0 < j * b ^ k := Nat.mul_pos (by omega) hpow
    omega
  apply maxpow_eq_of_dvd_of_not_dvd hb hpos
  · exact Nat.dvd_add (dvd_trans (pow_dvd_pow b (Nat.le_succ k)) hL) (dvd_mul_left (b ^ k) j)
  · intro hdiv
    have hdiv2 : b ^ (k + 1) ∣ j * b ^ k := (Nat.dvd_add_right hL).mp hdiv
    rw [pow_succ'] at hdiv2
    have hbdvd : b ∣ j := by
      rcases hdiv2 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpow : 0 < b ^ k := Nat.pow_pos (by omega)
      have hmul : j * b ^ k = (b * q) * b ^ k := by
        calc j * b ^ k = b * b ^ k * q := hq
          _ = b * q * b ^ k := by ring
      exact Nat.eq_of_mul_eq_mul_right hpow hmul
    have hle : b ≤ j := Nat.le_of_dvd (by omega) hbdvd
    omega

/-! ### Skip list vertices and lexicographic linear order -/

/-- An internal vertex `(n, k)` of the base-`b` skip list linking scheme (`main.tex:500, 605`),
satisfying `n ≥ 1` and `b ^ k ∣ n`. -/
@[ext]
structure SkipVertex (b : ℕ) where
  /-- Sequence position `n ∈ ℕ+`. -/
  pos : ℕ
  /-- Skip-list height/layer `k ∈ ℕ`. -/
  level : ℕ
  /-- Positivity of `pos`. -/
  pos_pos : 0 < pos
  /-- Divisibility invariant `b ^ level ∣ pos`. -/
  pow_dvd : b ^ level ∣ pos

/-- Decidable equality on `SkipVertex b`. -/
instance instDecidableEqSkipVertex (b : ℕ) : DecidableEq (SkipVertex b) :=
  fun u v ↦
    if h1 : u.pos = v.pos then
      if h2 : u.level = v.level then
        isTrue (SkipVertex.ext h1 h2)
      else
        isFalse (fun h ↦ h2 (congrArg SkipVertex.level h))
    else
      isFalse (fun h ↦ h1 (congrArg SkipVertex.pos h))

/-- Lexicographic linear order on `SkipVertex b` ordered by `(pos, level)`. -/
instance instLinearOrderSkipVertex (b : ℕ) : LinearOrder (SkipVertex b) where
  le u v := u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level ≤ v.level)
  lt u v := u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level < v.level)
  le_refl u := Or.inr ⟨rfl, le_refl _⟩
  le_trans u v w h1 h2 := by
    rcases h1 with h1 | ⟨hp1, hl1⟩ <;> rcases h2 with h2 | ⟨hp2, hl2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (hp2 ▸ h1)
    · exact Or.inl (hp1 ▸ h2)
    · exact Or.inr ⟨hp1.trans hp2, le_trans hl1 hl2⟩
  le_antisymm u v h1 h2 := by
    rcases h1 with h1 | ⟨hp1, hl1⟩ <;> rcases h2 with h2 | ⟨hp2, hl2⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (hp2 ▸ h1) (lt_irrefl _)
    · exact absurd (hp1 ▸ h2) (lt_irrefl _)
    · exact SkipVertex.ext hp1 (le_antisymm hl1 hl2)
  le_total u v := by
    rcases lt_trichotomy u.pos v.pos with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total u.level v.level with hl | hl
      · exact Or.inl (Or.inr ⟨h, hl⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hl⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge u v := by
    constructor
    · rintro (h | ⟨hp, hl⟩)
      · exact ⟨Or.inl h, fun h2 ↦ by rcases h2 with h2 | ⟨hp2, _⟩ <;> omega⟩
      · exact ⟨Or.inr ⟨hp, le_of_lt hl⟩, fun h2 ↦ by rcases h2 with h2 | ⟨_, hl2⟩ <;> omega⟩
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | ⟨hp, hl⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hp, lt_of_le_of_ne hl (fun heq ↦ h2 (Or.inr ⟨hp.symm, le_of_eq heq.symm⟩))⟩
  toDecidableLE u v :=
    inferInstanceAs (Decidable (u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level ≤ v.level)))
  toDecidableEq := instDecidableEqSkipVertex b
  toDecidableLT u v :=
    inferInstanceAs (Decidable (u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level < v.level)))

/-- Characterization of `≤` on `SkipVertex b`. -/
theorem SkipVertex.le_iff {b : ℕ} {u v : SkipVertex b} :
    u ≤ v ↔ u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level ≤ v.level) :=
  Iff.rfl

/-- Characterization of `<` on `SkipVertex b`. -/
theorem SkipVertex.lt_iff {b : ℕ} {u v : SkipVertex b} :
    u < v ↔ u.pos < v.pos ∨ (u.pos = v.pos ∧ u.level < v.level) :=
  Iff.rfl

/-- The level-0 internal vertex `(n, 0)` (the digest vertex of sink `n`). -/
def SkipVertex.base (b : ℕ) (n : ℕ+) : SkipVertex b where
  pos := n.val
  level := 0
  pos_pos := n.pos
  pow_dvd := by simp

/-- Position projection of `SkipVertex.base`. -/
@[simp] theorem SkipVertex.base_pos (b : ℕ) (n : ℕ+) : (SkipVertex.base b n).pos = n.val := by
  unfold SkipVertex.base; rfl

/-- Level projection of `SkipVertex.base`. -/
@[simp] theorem SkipVertex.base_level (b : ℕ) (n : ℕ+) : (SkipVertex.base b n).level = 0 := by
  unfold SkipVertex.base; rfl

/-- The topmost internal vertex `(n, maxpow b n)` at sequence position `n`. -/
def SkipVertex.top (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) : SkipVertex b where
  pos := n.val
  level := maxpow b n.val
  pos_pos := n.pos
  pow_dvd := pow_maxpow_dvd hb n.pos

/-- Position projection of `SkipVertex.top`. -/
@[simp] theorem SkipVertex.top_pos (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) :
    (SkipVertex.top b hb n).pos = n.val := by
  unfold SkipVertex.top; rfl

/-- Level projection of `SkipVertex.top`. -/
@[simp] theorem SkipVertex.top_level (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) :
    (SkipVertex.top b hb n).level = maxpow b n.val := by
  unfold SkipVertex.top; rfl

/-- The vertebra `(b ^ t, t)` of generation `t` (`main.tex:521, 537, 626`). -/
def SkipVertex.vertebra (b : ℕ) (hb : 2 ≤ b) (t : ℕ) : SkipVertex b where
  pos := b ^ t
  level := t
  pos_pos := Nat.pow_pos (by omega)
  pow_dvd := dvd_refl _

/-- Position projection of `SkipVertex.vertebra`. -/
@[simp] theorem SkipVertex.vertebra_pos (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    (SkipVertex.vertebra b hb t).pos = b ^ t := by
  unfold SkipVertex.vertebra; rfl

/-- Level projection of `SkipVertex.vertebra`. -/
@[simp] theorem SkipVertex.vertebra_level (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    (SkipVertex.vertebra b hb t).level = t := by
  unfold SkipVertex.vertebra; rfl

/-- Every internal vertex `(n, k)` has `k ≤ maxpow b n`. -/
theorem SkipVertex.level_le_maxpow {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) :
    v.level ≤ maxpow b v.pos :=
  (pow_dvd_iff_le_maxpow hb v.pos_pos v.level).mp v.pow_dvd

/-- Every internal vertex `(n, k)` satisfies `b ^ k ≤ n`. -/
theorem SkipVertex.pow_level_le_pos {b : ℕ} (v : SkipVertex b) : b ^ v.level ≤ v.pos :=
  Nat.le_of_dvd v.pos_pos v.pow_dvd

/-- Every internal vertex at position `n` is `≤ SkipVertex.top b hb n`. -/
theorem SkipVertex.le_top {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) :
    v ≤ SkipVertex.top b hb ⟨v.pos, v.pos_pos⟩ :=
  SkipVertex.le_iff.mpr (Or.inr ⟨rfl, v.level_le_maxpow hb⟩)

/-- Every internal vertex is `≥ (1, 0)`. -/
theorem SkipVertex.base_one_le {b : ℕ} (v : SkipVertex b) : SkipVertex.base b 1 ≤ v := by
  rw [SkipVertex.le_iff]
  have h1 : 1 ≤ v.pos := v.pos_pos
  rcases eq_or_lt_of_le h1 with heq | hlt
  · exact Or.inr ⟨heq, Nat.zero_le _⟩
  · exact Or.inl hlt

/-- The vertebra `(b ^ t, t)` equals `SkipVertex.top b hb ⟨b ^ t, _⟩`. -/
theorem SkipVertex.vertebra_eq_top {b : ℕ} (hb : 2 ≤ b) (t : ℕ) :
    SkipVertex.vertebra b hb t = SkipVertex.top b hb ⟨b ^ t, Nat.pow_pos (by omega)⟩ := by
  ext
  · rfl
  · exact (maxpow_pow hb t).symm

/-- Full vertex type of `SLLS_b`: internal vertices `SkipVertex b` disjointly united with
sinks `ℕ+` (`main.tex:500, 605`). -/
public abbrev SllsVertex (b : ℕ) : Type := SkipVertex b ⊕ ℕ+

/-! ### Out-neighbors, digraphs, and `LinkingScheme` instance for `SLLS_b` -/

/-- Internal predecessor `(n, k - 1)` of `(n, k)` when `k ≥ 1`, or `none` when `k = 0`. -/
def SkipVertex.predInternal? {b : ℕ} (v : SkipVertex b) : Option (SkipVertex b) :=
  if _ : 0 < v.level then
    some ⟨v.pos, v.level - 1, v.pos_pos,
      dvd_trans (pow_dvd_pow b (Nat.sub_le v.level 1)) v.pow_dvd⟩
  else
    none

/-- Semantic characterization of `SkipVertex.predInternal? = some w`. -/
theorem SkipVertex.predInternal?_eq_some_iff {b : ℕ} {v w : SkipVertex b} :
    v.predInternal? = some w ↔ 0 < v.level ∧ w.pos = v.pos ∧ w.level = v.level - 1 := by
  unfold predInternal?
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    constructor
    · intro heq; subst heq; exact ⟨rfl, rfl⟩
    · rintro ⟨hp, hl⟩; exact SkipVertex.ext hp.symm hl.symm
  · simp only [false_iff, not_and]
    intro hpos; exact absurd hpos h

/-- `v.predInternal? = none` iff `v.level = 0`. -/
theorem SkipVertex.predInternal?_eq_none_iff {b : ℕ} {v : SkipVertex b} :
    v.predInternal? = none ↔ v.level = 0 := by
  unfold predInternal?
  split_ifs with h
  · simp only [false_iff]; omega
  · simp only [true_iff]; omega

/-- Full predecessor/sink target of `(n, k)`: `(n, k - 1)` when `k ≥ 1`, or sink `n` when `k = 0`
(`main.tex:501`). -/
def SkipVertex.predTarget {b : ℕ} (v : SkipVertex b) : SllsVertex b :=
  match v.predInternal? with
  | some w => Sum.inl w
  | none => Sum.inr ⟨v.pos, v.pos_pos⟩

/-- `predTarget` equals `Sum.inl w` when `predInternal? = some w`. -/
theorem SkipVertex.predTarget_of_predInternal {b : ℕ} {v w : SkipVertex b}
    (h : v.predInternal? = some w) : v.predTarget = Sum.inl w := by
  unfold predTarget; rw [h]

/-- `predTarget` equals `Sum.inr ⟨v.pos, v.pos_pos⟩` when `v.level = 0`. -/
theorem SkipVertex.predTarget_of_level_zero {b : ℕ} {v : SkipVertex b} (h : v.level = 0) :
    v.predTarget = Sum.inr ⟨v.pos, v.pos_pos⟩ := by
  unfold predTarget
  rw [(SkipVertex.predInternal?_eq_none_iff).mpr h]

/-- `SkipVertex.predTarget` is injective across all internal vertices. -/
theorem SkipVertex.predTarget_injective (b : ℕ) :
    Function.Injective (SkipVertex.predTarget (b := b)) := by
  intro u v h
  unfold SkipVertex.predTarget SkipVertex.predInternal? at h
  split_ifs at h with hu hv
  · simp only [Sum.inl.injEq] at h
    have hpos : u.pos = v.pos := by simpa using congrArg SkipVertex.pos h
    have hlev : u.level - 1 = v.level - 1 := by simpa using congrArg SkipVertex.level h
    exact SkipVertex.ext hpos (by omega)
  · have hsub : (⟨u.pos, u.pos_pos⟩ : ℕ+) = ⟨v.pos, v.pos_pos⟩ := Sum.inr.inj h
    have hpos : u.pos = v.pos := congrArg Subtype.val hsub
    exact SkipVertex.ext hpos (by omega)

/-- Jump (skip) target of `(n, k)` in `SLLS_b` (`b ≥ 2`):
* if `n > b ^ k`, `(n - b ^ k, maxpow b (n - b ^ k))`;
* if `n = b ^ k` and `k ≥ 1` (spine edge), `(b ^ (k - 1), k - 1)`;
* if `(n, k) = (1, 0)`, `none`. -/
def SkipVertex.jumpTarget? {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) : Option (SkipVertex b) :=
  if h : b ^ v.level < v.pos then
    some (SkipVertex.top b hb ⟨v.pos - b ^ v.level, Nat.sub_pos_of_lt h⟩)
  else if _ : 0 < v.level then
    some (SkipVertex.vertebra b hb (v.level - 1))
  else
    none

/-- `(n, k)` has no jump edge iff `(n, k) = (1, 0)`. -/
theorem SkipVertex.jumpTarget?_eq_none_iff {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) :
    v.jumpTarget? hb = none ↔ v = SkipVertex.base b 1 := by
  unfold jumpTarget?
  split_ifs with h1 h2
  · simp only [false_iff]
    intro heq
    subst heq
    simp [SkipVertex.base] at h1
  · simp only [false_iff]
    intro heq
    subst heq
    simp [SkipVertex.base] at h2
  · simp only [true_iff]
    have hlev : v.level = 0 := by omega
    have hle : v.pos ≤ b ^ v.level := not_lt.mp h1
    rw [hlev, pow_zero] at hle
    have hpos : v.pos = 1 := le_antisymm hle v.pos_pos
    exact SkipVertex.ext hpos hlev

/-- When `v.pos = b ^ v.level` and `0 < v.level`, `v.jumpTarget? hb = some (vertebra (k - 1))`. -/
theorem SkipVertex.jumpTarget?_vertebra {b : ℕ} (hb : 2 ≤ b) (t : ℕ) :
    (SkipVertex.vertebra b hb (t + 1)).jumpTarget? hb = some (SkipVertex.vertebra b hb t) := by
  unfold jumpTarget?
  simp [SkipVertex.vertebra]

/-- When `b ^ v.level < v.pos`, `v.jumpTarget? hb` goes to
`(v.pos - b ^ v.level, maxpow b (v.pos - b ^ v.level))`. -/
theorem SkipVertex.jumpTarget?_of_pow_lt_iff {b : ℕ} (hb : 2 ≤ b) {v w : SkipVertex b}
    (h : b ^ v.level < v.pos) :
    v.jumpTarget? hb = some w ↔
      w.pos = v.pos - b ^ v.level ∧ w.level = maxpow b (v.pos - b ^ v.level) := by
  unfold jumpTarget?
  simp only [h, ↓reduceDIte, Option.some.injEq]
  constructor
  · intro heq; subst heq; exact ⟨rfl, rfl⟩
  · rintro ⟨hp, hl⟩; exact SkipVertex.ext hp.symm hl.symm

/-- When `v.pos = b ^ v.level` and `0 < v.level`, `v.jumpTarget? hb` goes to
`SkipVertex.vertebra b hb (v.level - 1)`. -/
theorem SkipVertex.jumpTarget?_of_pow_eq {b : ℕ} (hb : 2 ≤ b) {v : SkipVertex b}
    (heq : v.pos = b ^ v.level) (hk : 0 < v.level) :
    v.jumpTarget? hb = some (SkipVertex.vertebra b hb (v.level - 1)) := by
  unfold jumpTarget?
  have hnot : ¬ b ^ v.level < v.pos := by omega
  simp only [hnot, ↓reduceDIte, hk]

/-- Every internal predecessor strictly decreases the vertex in lexicographic order. -/
theorem SkipVertex.predInternal?_lt {b : ℕ} {u w : SkipVertex b}
    (h : u.predInternal? = some w) : w < u := by
  unfold predInternal? at h
  split_ifs at h with hu
  simp only [Option.some.injEq] at h
  subst h
  rw [SkipVertex.lt_iff]
  exact Or.inr ⟨rfl, by change u.level - 1 < u.level; omega⟩

/-- Every jump target strictly decreases `pos` (and hence the vertex in lexicographic order). -/
theorem SkipVertex.jumpTarget?_pos_lt {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : u.jumpTarget? hb = some w) : w.pos < u.pos := by
  unfold jumpTarget? at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    subst h
    change u.pos - b ^ u.level < u.pos
    have hpow : 0 < b ^ u.level := Nat.pow_pos (by omega)
    omega
  · simp only [Option.some.injEq] at h
    subst h
    change b ^ (u.level - 1) < u.pos
    have hle : b ^ u.level ≤ u.pos := u.pow_level_le_pos
    have hlt : b ^ (u.level - 1) < b ^ u.level :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    exact lt_of_lt_of_le hlt hle

/-- Every jump target strictly decreases the vertex in lexicographic order. -/
theorem SkipVertex.jumpTarget?_lt {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : u.jumpTarget? hb = some w) : w < u :=
  SkipVertex.lt_iff.mpr (Or.inl (SkipVertex.jumpTarget?_pos_lt hb h))

/-- Every jump target is a top vertex at its position (`w.level = maxpow b w.pos`). -/
theorem SkipVertex.jumpTarget?_level_eq_maxpow {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : u.jumpTarget? hb = some w) : w.level = maxpow b w.pos := by
  unfold jumpTarget? at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp only [Option.some.injEq] at h
    subst h
    exact (maxpow_pow hb (u.level - 1)).symm

/-- The internal digraph `G_{slls_b} \ ℕ` on `SkipVertex b` (`main.tex:517, 624`). -/
def sllsInternalDigraph (b : ℕ) (hb : 2 ≤ b) : Digraph (SkipVertex b) where
  Adj u w := u.predInternal? = some w ∨ u.jumpTarget? hb = some w

/-- Edge characterization for `sllsInternalDigraph`. -/
theorem sllsInternalDigraph_adj_iff (b : ℕ) (hb : 2 ≤ b) {u w : SkipVertex b} :
    (sllsInternalDigraph b hb).Adj u w ↔ u.predInternal? = some w ∨ u.jumpTarget? hb = some w :=
  Iff.rfl

/-- The full base-`b` skip list digraph `G_{slls_b}` on `SllsVertex b` (`main.tex:503, 609`). -/
def sllsDigraph (b : ℕ) (hb : 2 ≤ b) : Digraph (SllsVertex b) where
  Adj u w :=
    match u with
    | Sum.inl v => w = v.predTarget ∨ ∃ v', v.jumpTarget? hb = some v' ∧ w = Sum.inl v'
    | Sum.inr _ => False

/-- Edge characterization for `sllsDigraph` from an internal vertex. -/
theorem sllsDigraph_adj_inl_iff (b : ℕ) (hb : 2 ≤ b) (v : SkipVertex b) (w : SllsVertex b) :
    (sllsDigraph b hb).Adj (Sum.inl v) w ↔
      w = v.predTarget ∨ ∃ v', v.jumpTarget? hb = some v' ∧ w = Sum.inl v' :=
  Iff.rfl

/-- Sinks in `sllsDigraph` have no outgoing edges. -/
@[simp] theorem sllsDigraph_not_adj_inr (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) (w : SllsVertex b) :
    ¬ (sllsDigraph b hb).Adj (Sum.inr m) w :=
  id

/-- Finite out-neighbor `Finset` of each vertex in `sllsDigraph b hb`. -/
def sllsOut (b : ℕ) (hb : 2 ≤ b) : SllsVertex b → Finset (SllsVertex b)
  | Sum.inl v =>
    match v.jumpTarget? hb with
    | none => {v.predTarget}
    | some v' => {v.predTarget, Sum.inl v'}
  | Sum.inr _ => ∅

/-- `sllsOut b hb` enumerates the exact out-neighbors in `sllsDigraph b hb`. -/
theorem sllsDigraph_adj_iff_mem_out (b : ℕ) (hb : 2 ≤ b) (u w : SllsVertex b) :
    (sllsDigraph b hb).Adj u w ↔ w ∈ sllsOut b hb u := by
  cases u with
  | inr _ => simp [sllsDigraph, sllsOut]
  | inl v =>
    simp only [sllsDigraph, sllsOut]
    cases hj : v.jumpTarget? hb with
    | none => simp
    | some v' => simp

/-- Every vertex of `SLLS_b` has out-degree at most `2` (`main.tex:685`). -/
theorem sllsOut_card_le_two (b : ℕ) (hb : 2 ≤ b) (u : SllsVertex b) :
    (sllsOut b hb u).card ≤ 2 := by
  cases u with
  | inr _ => simp [sllsOut]
  | inl v =>
    simp only [sllsOut]
    cases v.jumpTarget? hb with
    | none => simp
    | some v' => exact Finset.card_le_two

/-- Every internal vertex `(n, k)` has out-degree 1 when `(n, k) = (1, 0)` and out-degree 2
otherwise. -/
theorem sllsOut_card_eq_two_of_ne_base_one (b : ℕ) (hb : 2 ≤ b) {v : SkipVertex b}
    (hv : v ≠ SkipVertex.base b 1) : (sllsOut b hb (Sum.inl v)).card = 2 := by
  have hjne : v.jumpTarget? hb ≠ none := by
    intro h
    exact hv ((SkipVertex.jumpTarget?_eq_none_iff hb v).mp h)
  cases hj : v.jumpTarget? hb with
  | none => exact absurd hj hjne
  | some v' =>
    simp only [sllsOut, hj]
    apply Finset.card_pair
    intro heq
    unfold SkipVertex.predTarget SkipVertex.predInternal? at heq
    split_ifs at heq with hlev
    simp only [Sum.inl.injEq] at heq
    have hpos : v.pos = v'.pos := by simpa using congrArg SkipVertex.pos heq
    exact ne_of_lt (SkipVertex.jumpTarget?_pos_lt hb hj) hpos.symm

/-- Restriction of `sllsDigraph b hb` to `Sum.inl` matches `sllsInternalDigraph b hb`. -/
theorem sllsDigraph_adj_inl_inl (b : ℕ) (hb : 2 ≤ b) (u w : SkipVertex b) :
    (sllsDigraph b hb).Adj (Sum.inl u) (Sum.inl w) ↔ (sllsInternalDigraph b hb).Adj u w := by
  simp only [sllsDigraph, sllsInternalDigraph]
  constructor
  · rintro (hp | ⟨v', hj, hEq⟩)
    · left
      unfold SkipVertex.predTarget at hp
      cases hpi : u.predInternal? with
      | none => rw [hpi] at hp; exact absurd hp Sum.inl_ne_inr
      | some p => rw [hpi] at hp; exact congrArg some (Sum.inl.inj hp).symm
    · right
      exact (Sum.inl.inj hEq) ▸ hj
  · rintro (hp | hj)
    · left
      unfold SkipVertex.predTarget
      rw [hp]
    · right
      exact ⟨w, hj, rfl⟩

/-! ### Linear rank order isomorphism `SkipVertex b ≃o ℕ+` and longest-path length -/

/-- Number of internal vertices `(m, k)` in `SLLS_b` with `1 ≤ m ≤ n`. -/
def prefixInternalCount (b n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (1 + maxpow b (j + 1))

/-- Recurrence for `prefixInternalCount`. -/
theorem prefixInternalCount_succ (b n : ℕ) :
    prefixInternalCount b (n + 1) = prefixInternalCount b n + (1 + maxpow b (n + 1)) :=
  Finset.sum_range_succ (fun j ↦ 1 + maxpow b (j + 1)) n

/-- `prefixInternalCount b 0 = 0`. -/
theorem prefixInternalCount_zero (b : ℕ) : prefixInternalCount b 0 = 0 :=
  Finset.sum_range_zero _

/-- Monotonicity of `prefixInternalCount b`. -/
theorem prefixInternalCount_mono (b : ℕ) {m n : ℕ} (h : m ≤ n) :
    prefixInternalCount b m ≤ prefixInternalCount b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, prefixInternalCount_succ]
    omega

/-- The 1-based linear rank of an internal vertex `(n, k)` in lexicographic order
(`main.tex:519`). -/
def SkipVertex.rankVal {b : ℕ} (v : SkipVertex b) : ℕ :=
  prefixInternalCount b (v.pos - 1) + v.level + 1

/-- Formula for `SkipVertex.rankVal` in terms of `prefixInternalCount` and `level`. -/
theorem SkipVertex.rankVal_eq {b : ℕ} (v : SkipVertex b) :
    v.rankVal = prefixInternalCount b (v.pos - 1) + v.level + 1 := by
  unfold SkipVertex.rankVal
  rfl

/-- Positivity of `rankVal`. -/
theorem SkipVertex.rankVal_pos {b : ℕ} (v : SkipVertex b) : 0 < v.rankVal :=
  Nat.succ_pos _

/-- `rankVal` of `(1, 0)` is `1`. -/
theorem SkipVertex.rankVal_base_one (b : ℕ) : (SkipVertex.base b 1).rankVal = 1 := by
  simp [SkipVertex.rankVal, SkipVertex.base, prefixInternalCount_zero]

/-- `rankVal` is strictly monotone for the lexicographic order on `SkipVertex b`. -/
theorem SkipVertex.rankVal_strictMono {b : ℕ} (hb : 2 ≤ b) :
    StrictMono (SkipVertex.rankVal (b := b)) := by
  intro u v huv
  rw [SkipVertex.lt_iff] at huv
  unfold SkipVertex.rankVal
  rcases huv with hpos | ⟨hpos, hlev⟩
  · have hu_le : u.level ≤ maxpow b u.pos := u.level_le_maxpow hb
    have hsucc : prefixInternalCount b u.pos =
        prefixInternalCount b (u.pos - 1) + (1 + maxpow b u.pos) := by
      have hu1 : u.pos - 1 + 1 = u.pos := Nat.sub_add_cancel u.pos_pos
      have h := prefixInternalCount_succ b (u.pos - 1)
      rwa [hu1] at h
    have hmono : prefixInternalCount b u.pos ≤ prefixInternalCount b (v.pos - 1) :=
      prefixInternalCount_mono b (by omega)
    omega
  · rw [hpos]
    omega

/-- Internal predecessor decreases `rankVal` by exactly `1`. -/
theorem SkipVertex.rankVal_predInternal {b : ℕ} {u w : SkipVertex b}
    (h : u.predInternal? = some w) : w.rankVal + 1 = u.rankVal := by
  unfold predInternal? at h
  split_ifs at h with hu
  simp only [Option.some.injEq] at h
  subst h
  simp only [SkipVertex.rankVal]
  omega

/-- When `u.level = 0` and `1 < u.pos`, `u.jumpTarget? hb` decreases `rankVal` by exactly `1`. -/
theorem SkipVertex.rankVal_jump_level_zero {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (hlev : u.level = 0) (hpos : 1 < u.pos) (h : u.jumpTarget? hb = some w) :
    w.rankVal + 1 = u.rankVal := by
  unfold jumpTarget? at h
  have hlt : b ^ u.level < u.pos := by rw [hlev, pow_zero]; exact hpos
  simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
  have hwpos : w.pos = u.pos - 1 := by
    have := congrArg SkipVertex.pos h
    simpa [SkipVertex.top, hlev] using this.symm
  have hwlev : w.level = maxpow b (u.pos - 1) := by
    have := congrArg SkipVertex.level h
    simpa [SkipVertex.top, hlev] using this.symm
  simp only [SkipVertex.rankVal, hwpos, hwlev, hlev]
  have hprev : u.pos - 1 = (u.pos - 1 - 1) + 1 := by omega
  have hrec := prefixInternalCount_succ b (u.pos - 1 - 1)
  rw [← hprev] at hrec
  omega

/-- Every positive integer `m : ℕ+` is the `rankVal` of some internal vertex `v : SkipVertex b`. -/
private theorem exists_skipVertex_rankVal {b : ℕ} (hb : 2 ≤ b) (m : ℕ+) :
    ∃ v : SkipVertex b, v.rankVal = m.val := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m.val = k + 1 := ⟨m.val - 1, (Nat.sub_add_cancel m.pos).symm⟩
  induction k generalizing m with
  | zero =>
    exact ⟨SkipVertex.base b 1, by rw [SkipVertex.rankVal_base_one, hk]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih ⟨k + 1, Nat.succ_pos k⟩ rfl
    have hv' : v.rankVal = k + 1 := hv
    by_cases htop : v.level < maxpow b v.pos
    · refine ⟨⟨v.pos, v.level + 1, v.pos_pos,
        (pow_dvd_iff_le_maxpow hb v.pos_pos (v.level + 1)).mpr (by omega)⟩, ?_⟩
      simp only [SkipVertex.rankVal] at hv' ⊢
      omega
    · have heq : v.level = maxpow b v.pos := le_antisymm (v.level_le_maxpow hb) (not_lt.mp htop)
      refine ⟨SkipVertex.base b ⟨v.pos + 1, Nat.succ_pos v.pos⟩, ?_⟩
      have hpos : (SkipVertex.base b ⟨v.pos + 1, Nat.succ_pos v.pos⟩).pos = v.pos + 1 := rfl
      have hlev : (SkipVertex.base b ⟨v.pos + 1, Nat.succ_pos v.pos⟩).level = 0 := rfl
      simp only [SkipVertex.rankVal, hpos, hlev, Nat.add_sub_cancel] at hv' ⊢
      have hsucc : prefixInternalCount b v.pos =
          prefixInternalCount b (v.pos - 1) + (1 + maxpow b v.pos) := by
        have hv1 : v.pos - 1 + 1 = v.pos := Nat.sub_add_cancel v.pos_pos
        have h := prefixInternalCount_succ b (v.pos - 1)
        rwa [hv1] at h
      omega

/-- The order isomorphism `SkipVertex b ≃o ℕ+` sending each internal vertex `(n, k)` to its
1-based linear rank (equivalently, the number of vertices on the longest path to `(1, 0)`,
`main.tex:519`). -/
noncomputable def SkipVertex.rankIso (b : ℕ) (hb : 2 ≤ b) : SkipVertex b ≃o ℕ+ :=
  let f : SkipVertex b → ℕ+ := fun v ↦ ⟨v.rankVal, v.rankVal_pos⟩
  have hsm : StrictMono f := fun _ _ h ↦ SkipVertex.rankVal_strictMono hb h
  have hsurj : Function.Surjective f := fun m ↦ by
    obtain ⟨v, hv⟩ := exists_skipVertex_rankVal hb m
    exact ⟨v, PNat.eq hv⟩
  { toEquiv := Equiv.ofBijective f ⟨hsm.injective, hsurj⟩
    map_rel_iff' := hsm.le_iff_le }

/-- Underlying value of `SkipVertex.rankIso`. -/
theorem SkipVertex.rankIso_val {b : ℕ} (hb : 2 ≤ b) (v : SkipVertex b) :
    (SkipVertex.rankIso b hb v).val = v.rankVal := by
  unfold SkipVertex.rankIso
  rfl

/-- `rankIso` sends `(1, 0)` to `1`. -/
theorem SkipVertex.rankIso_base_one (b : ℕ) (hb : 2 ≤ b) :
    SkipVertex.rankIso b hb (SkipVertex.base b 1) = 1 :=
  PNat.eq (by rw [SkipVertex.rankIso_val, SkipVertex.rankVal_base_one, PNat.one_coe])

/-- Every internal edge of `sllsInternalDigraph b hb` strictly decreases `rankIso`. -/
theorem sllsInternal_adj_rank_lt {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : (sllsInternalDigraph b hb).Adj u w) :
    SkipVertex.rankIso b hb w < SkipVertex.rankIso b hb u := by
  apply (SkipVertex.rankIso b hb).strictMono
  rcases h with hp | hj
  · exact SkipVertex.predInternal?_lt hp
  · exact SkipVertex.jumpTarget?_lt hb hj

/-- Strictly decreasing measure on `SllsVertex b` (0 on sinks, `rankVal` on internal vertices). -/
def sllsMeasure {b : ℕ} : SllsVertex b → ℕ
  | Sum.inl v => v.rankVal
  | Sum.inr _ => 0

/-- Every edge of `sllsDigraph b hb` strictly decreases `sllsMeasure`. -/
theorem sllsMeasure_lt {b : ℕ} (hb : 2 ≤ b) {u w : SllsVertex b}
    (h : (sllsDigraph b hb).Adj u w) : sllsMeasure w < sllsMeasure u := by
  cases u with
  | inr _ => exact False.elim h
  | inl v =>
    rcases h with rfl | ⟨v', hj, rfl⟩
    · unfold SkipVertex.predTarget
      cases hp : v.predInternal? with
      | none => exact v.rankVal_pos
      | some p =>
        exact SkipVertex.rankVal_strictMono hb (SkipVertex.predInternal?_lt hp)
    · exact SkipVertex.rankVal_strictMono hb (SkipVertex.jumpTarget?_lt hb hj)

/-- Helper descending chain from `(n, k)` down to `(n, 0)` inside `sllsDigraph b hb`. -/
private def verticalChain {b : ℕ} (n : ℕ+) (k : ℕ) (hk : b ^ k ∣ n.val) :
    List (SllsVertex b) :=
  match k with
  | 0 => [Sum.inl (SkipVertex.base b n)]
  | k' + 1 =>
    Sum.inl ⟨n.val, k' + 1, n.pos, hk⟩ ::
      verticalChain n k' (dvd_trans (pow_dvd_pow b (Nat.le_succ k')) hk)

private theorem verticalChain_isDipath {b : ℕ} (hb : 2 ≤ b) (n : ℕ+) (k : ℕ)
    (hk : b ^ k ∣ n.val) :
    (sllsDigraph b hb).IsDipath
      (Sum.inl ⟨n.val, k, n.pos, hk⟩) (Sum.inl (SkipVertex.base b n))
      (verticalChain n k hk) := by
  induction k with
  | zero => exact isDipath_singleton (sllsDigraph b hb) (Sum.inl (SkipVertex.base b n))
  | succ k ih =>
    simp only [verticalChain]
    let u : SkipVertex b := ⟨n.val, k + 1, n.pos, hk⟩
    let w : SkipVertex b := ⟨n.val, k, n.pos, dvd_trans (pow_dvd_pow b (Nat.le_succ k)) hk⟩
    have hadj : (sllsDigraph b hb).Adj (Sum.inl u) (Sum.inl w) := by
      left
      simp [SkipVertex.predTarget, SkipVertex.predInternal?, u, w]
    refine isDipath_cons hadj (ih _) ?_
    intro hmem
    have hlt : ∀ j (hj : b ^ j ∣ n.val) (x : SllsVertex b),
        x ∈ verticalChain n j hj →
          sllsMeasure x ≤ (⟨n.val, j, n.pos, hj⟩ : SkipVertex b).rankVal := by
      intro j
      induction j with
      | zero =>
        intro hj x hx
        simp only [verticalChain, List.mem_singleton] at hx
        subst hx
        exact le_refl _
      | succ j ihj =>
        intro hj x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_refl _
        · exact le_trans (ihj _ x hx') (by simp [SkipVertex.rankVal])
    have hbnd := hlt k _ (Sum.inl u) hmem
    simp only [sllsMeasure, SkipVertex.rankVal, u] at hbnd
    omega

/-- The base-`b` skip list linking scheme `SLLS_b` (`b ≥ 2`) satisfies all axioms of a
`LinkingScheme` (`main.tex:458, 499-504, 604-610`). -/
def sllsLinkingScheme (b : ℕ) (hb : 2 ≤ b) : LinkingScheme (SllsVertex b) where
  graph := sllsDigraph b hb
  acyclic := isAcyclic_of_measure sllsMeasure (fun _ _ h ↦ sllsMeasure_lt hb h)
  sink := ⟨Sum.inr, Sum.inr_injective⟩
  sink_no_out _ _ h := h
  nonSink_has_out v hv := by
    cases v with
    | inl u => exact ⟨u.predTarget, Or.inl rfl⟩
    | inr n => exact absurd rfl (hv n)
  digestVertex n := Sum.inl (SkipVertex.base b n)
  adj_sink_iff u n := by
    cases u with
    | inr m => simp [sllsDigraph]
    | inl v =>
      simp only [sllsDigraph, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, or_false, Sum.inl.injEq]
      unfold SkipVertex.predTarget SkipVertex.predInternal?
      split_ifs with hlev
      · simp only [false_iff]
        intro h
        have h0 : v.level = 0 := by simpa [SkipVertex.base] using congrArg SkipVertex.level h
        omega
      · constructor
        · intro h
          have hsub : n = ⟨v.pos, v.pos_pos⟩ := Sum.inr.inj h
          have hpos : v.pos = n.val := (congrArg Subtype.val hsub).symm
          have h0 : (SkipVertex.base b n).level = 0 := rfl
          exact SkipVertex.ext hpos (by omega)
        · intro h
          subst h
          rfl
  step_reachable n := by
    let topN := SkipVertex.top b hb n
    have hadj : (sllsDigraph b hb).Adj (Sum.inl (SkipVertex.base b (n + 1))) (Sum.inl topN) := by
      right
      refine ⟨topN, ?_, rfl⟩
      unfold SkipVertex.jumpTarget?
      have hlt : b ^ 0 < (n + 1 : ℕ+).val := by
        rw [pow_zero, PNat.add_coe, PNat.one_coe]
        have := n.pos
        omega
      simp only [SkipVertex.base, hlt, ↓reduceDIte, Option.some.injEq]
      ext
      · simp [topN, SkipVertex.top, PNat.add_coe]
      · simp [topN, SkipVertex.top, PNat.add_coe]
    have hvert := verticalChain_isDipath hb n (maxpow b n.val) (pow_maxpow_dvd hb n.pos)
    refine ⟨Sum.inl (SkipVertex.base b (n + 1)) ::
      verticalChain n (maxpow b n.val) (pow_maxpow_dvd hb n.pos), ?_⟩
    refine isDipath_cons hadj hvert ?_
    intro hmem
    have hlt : ∀ j (hj : b ^ j ∣ n.val) (x : SllsVertex b),
        x ∈ verticalChain n j hj → sllsMeasure x ≤ topN.rankVal := by
      intro j
      induction j with
      | zero =>
        intro hj x hx
        simp only [verticalChain, List.mem_singleton] at hx
        subst hx
        exact (SkipVertex.rankVal_strictMono hb).monotone (SkipVertex.le_top hb _)
      | succ j ihj =>
        intro hj x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (SkipVertex.rankVal_strictMono hb).monotone (SkipVertex.le_top hb _)
        · exact ihj _ x hx'
    have hle := hlt _ _ _ hmem
    have hstrict := sllsMeasure_lt hb hadj
    exact not_lt_of_ge hle hstrict

/-- Underlying digraph of `sllsLinkingScheme b hb`. -/
@[simp] theorem sllsLinkingScheme_graph (b : ℕ) (hb : 2 ≤ b) :
    (sllsLinkingScheme b hb).graph = sllsDigraph b hb := by
  unfold sllsLinkingScheme; rfl

/-- Digest vertex of `sllsLinkingScheme b hb`. -/
@[simp] theorem sllsLinkingScheme_digestVertex (b : ℕ) (hb : 2 ≤ b) (n : ℕ+) :
    (sllsLinkingScheme b hb).digestVertex n = Sum.inl (SkipVertex.base b n) := by
  unfold sllsLinkingScheme; rfl

/-- Every vertex `u ≠ (1, 0)` has an internal out-neighbor of rank `rankIso u - 1`. -/
theorem sllsInternal_adj_rank_pred {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    (hu : 1 < SkipVertex.rankIso b hb u)
    (hw : SkipVertex.rankIso b hb w = SkipVertex.rankIso b hb u - 1) :
    (sllsInternalDigraph b hb).Adj u w := by
  have hval : w.rankVal + 1 = u.rankVal := by
    have h1 : (SkipVertex.rankIso b hb w).val = (SkipVertex.rankIso b hb u - 1 : ℕ+).val :=
      congrArg Subtype.val hw
    rw [SkipVertex.rankIso_val, PNat.sub_coe] at h1
    simp only [hu, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val] at h1
    have hgt : 1 < u.rankVal := hu
    omega
  by_cases hlev : 0 < u.level
  · cases hp : u.predInternal? with
    | none =>
      unfold SkipVertex.predInternal? at hp
      simp [hlev] at hp
    | some p =>
      have hpval := SkipVertex.rankVal_predInternal hp
      have hpeq : p = w :=
        (SkipVertex.rankVal_strictMono hb).injective (by omega)
      exact Or.inl (hpeq ▸ hp)
  · have hlev0 : u.level = 0 := by omega
    have hpos : 1 < u.pos := by
      by_contra hnot
      have hpos1 : u.pos = 1 := le_antisymm (not_lt.mp hnot) u.pos_pos
      have hueq : u = SkipVertex.base b 1 := SkipVertex.ext hpos1 hlev0
      have hr : SkipVertex.rankIso b hb u = 1 := hueq ▸ SkipVertex.rankIso_base_one b hb
      exact ne_of_gt hu hr
    cases hj : u.jumpTarget? hb with
    | none =>
      have hueq := (SkipVertex.jumpTarget?_eq_none_iff hb u).mp hj
      have hr : SkipVertex.rankIso b hb u = 1 := hueq ▸ SkipVertex.rankIso_base_one b hb
      exact absurd hr (ne_of_gt hu)
    | some j =>
      have hjval := SkipVertex.rankVal_jump_level_zero hb hlev0 hpos hj
      have hjeq : j = w :=
        (SkipVertex.rankVal_strictMono hb).injective (by omega)
      exact Or.inr (hjeq ▸ hj)

/-- Longest-path vertex count theorem (`main.tex:519`): in `sllsInternalDigraph b hb`, there is a
directed path from `v` to `(1, 0)` of length `(SkipVertex.rankIso b hb v).val`, and every directed
path from `v` to `(1, 0)` has length at most `(SkipVertex.rankIso b hb v).val`. -/
theorem sllsInternal_longest_path_length (b : ℕ) (hb : 2 ≤ b) (v : SkipVertex b) :
    (∃ p, (sllsInternalDigraph b hb).IsDipath v (SkipVertex.base b 1) p ∧
        p.length = (SkipVertex.rankIso b hb v).val) ∧
    (∀ q, (sllsInternalDigraph b hb).IsDipath v (SkipVertex.base b 1) q →
        q.length ≤ (SkipVertex.rankIso b hb v).val) := by
  constructor
  · induction hr : (SkipVertex.rankIso b hb v).val using Nat.strong_induction_on generalizing v with
    | ind m ih =>
      by_cases hv1 : SkipVertex.rankIso b hb v = 1
      · have hveq : v = SkipVertex.base b 1 :=
          (SkipVertex.rankIso b hb).injective (hv1.trans (SkipVertex.rankIso_base_one b hb).symm)
        subst hveq
        refine ⟨[SkipVertex.base b 1], isDipath_singleton _ _, ?_⟩
        rw [← hr, hv1]
        rfl
      · have hgt : 1 < SkipVertex.rankIso b hb v := lt_of_le_of_ne one_le (Ne.symm hv1)
        let w := (SkipVertex.rankIso b hb).symm (SkipVertex.rankIso b hb v - 1)
        have hwr : SkipVertex.rankIso b hb w = SkipVertex.rankIso b hb v - 1 :=
          (SkipVertex.rankIso b hb).apply_symm_apply _
        have hadj : (sllsInternalDigraph b hb).Adj v w := sllsInternal_adj_rank_pred hb hgt hwr
        have hwlt : (SkipVertex.rankIso b hb w).val < m := hr ▸ sllsInternal_adj_rank_lt hb hadj
        obtain ⟨p, hp, hplen⟩ := ih (SkipVertex.rankIso b hb w).val hwlt w rfl
        refine ⟨v :: p, isDipath_cons hadj hp ?_, ?_⟩
        · intro hmem
          have hle : ∀ x ∈ p, SkipVertex.rankIso b hb x ≤ SkipVertex.rankIso b hb w := by
            have hlt_pw : p.Pairwise (fun a c ↦
                SkipVertex.rankIso b hb c < SkipVertex.rankIso b hb a) :=
              (hp.2.2.2.imp (fun _ _ h ↦ sllsInternal_adj_rank_lt hb h)).pairwise
            cases p with
            | nil => exact absurd rfl (isDipath_ne_nil hp)
            | cons a as =>
              have haw : a = w := Option.some.inj hp.2.1
              subst haw
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_refl _
              · exact le_of_lt ((List.pairwise_cons.mp hlt_pw).1 x hx')
          exact not_lt_of_ge (hle v hmem) (sllsInternal_adj_rank_lt hb hadj)
        · rw [List.length_cons, hplen, hwr, PNat.sub_coe]
          simp only [hgt, ↓reduceIte, PNat.one_coe]
          have h1 : 1 < (SkipVertex.rankIso b hb v).val := hgt
          omega
  · intro q hq
    induction q generalizing v with
    | nil => exact absurd rfl (isDipath_ne_nil hq)
    | cons a rest ih =>
      cases rest with
      | nil => exact (SkipVertex.rankIso b hb v).pos
      | cons c cs =>
        rw [isDipath_cons_cons_iff] at hq
        rcases hq with ⟨hva, _, hac, hrest⟩
        subst hva
        have hlt := sllsInternal_adj_rank_lt hb hac
        have hrec := ih c hrest
        simp only [List.length_cons] at hrec ⊢
        have hlt' : (SkipVertex.rankIso b hb c).val < (SkipVertex.rankIso b hb v).val := hlt
        omega

/-! ### Non-crossing antimonotonicity and vertebra barrier of `SLLS_b` -/

/-- Non-crossing (antimonotonicity) of jump edges in `SLLS_b` for every base `b ≥ 2`: whenever
`u' < v < u` with `u.jumpTarget? hb = some u'` and `v.jumpTarget? hb = some v'`, we have
`u' ≤ v'`. -/
theorem slls_nonCrossing {b : ℕ} (hb : 2 ≤ b) {u u' v v' : SkipVertex b}
    (hu : u.jumpTarget? hb = some u') (hv : v.jumpTarget? hb = some v')
    (h1 : u' < v) (h2 : v < u) : u' ≤ v' := by
  have hu'_pos_lt : u'.pos < v.pos := by
    rw [SkipVertex.lt_iff] at h1
    rcases h1 with hlt | ⟨heq, hlev⟩
    · exact hlt
    · have htop : u'.level = maxpow b u'.pos := SkipVertex.jumpTarget?_level_eq_maxpow hb hu
      have hvle : v.level ≤ maxpow b v.pos := v.level_le_maxpow hb
      rw [← heq] at hvle
      omega
  have hv_pos_le : v.pos ≤ u.pos := by
    rw [SkipVertex.lt_iff] at h2
    rcases h2 with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  suffices hpos : u'.pos ≤ v'.pos by
    rw [SkipVertex.le_iff]
    rcases eq_or_lt_of_le hpos with heq | hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [SkipVertex.jumpTarget?_level_eq_maxpow hb hu,
        SkipVertex.jumpTarget?_level_eq_maxpow hb hv, heq]
    · exact Or.inl hlt
  unfold SkipVertex.jumpTarget? at hu
  split_ifs at hu with hu_gt hu_kpos
  · simp only [Option.some.injEq] at hu
    have hu'_pos : u'.pos = u.pos - b ^ u.level := by rw [← hu]; rfl
    have hv_lev_lt : v.level < u.level := by
      rcases eq_or_lt_of_le hv_pos_le with hveq | hvlt
      · rw [SkipVertex.lt_iff] at h2
        rcases h2 with hlt | ⟨_, hlev⟩
        · omega
        · exact hlev
      · by_contra hnot
        have hge : u.level ≤ v.level := not_lt.mp hnot
        have hdvd_v : b ^ u.level ∣ v.pos := dvd_trans (pow_dvd_pow b hge) v.pow_dvd
        have hdvd_diff : b ^ u.level ∣ u.pos - v.pos := Nat.dvd_sub u.pow_dvd hdvd_v
        have hdiff_ge : b ^ u.level ≤ u.pos - v.pos := Nat.le_of_dvd (by omega) hdvd_diff
        omega
    have hdvd_u' : b ^ v.level ∣ u'.pos := by
      rw [hu'_pos]
      exact Nat.dvd_sub (dvd_trans (pow_dvd_pow b (le_of_lt hv_lev_lt)) u.pow_dvd)
        (pow_dvd_pow b (le_of_lt hv_lev_lt))
    have hdiff_ge : b ^ v.level ≤ v.pos - u'.pos :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub v.pow_dvd hdvd_u')
    have hv_gt : b ^ v.level < v.pos := by
      have := u'.pos_pos
      omega
    unfold SkipVertex.jumpTarget? at hv
    simp only [hv_gt, ↓reduceDIte, Option.some.injEq] at hv
    have hv'_pos : v'.pos = v.pos - b ^ v.level := by rw [← hv]; rfl
    omega
  · simp only [Option.some.injEq] at hu
    have hu_eq : u.pos = b ^ u.level := le_antisymm (not_lt.mp hu_gt) u.pow_level_le_pos
    have hu'_pos : u'.pos = b ^ (u.level - 1) := by rw [← hu]; rfl
    have hv_lev_le : v.level ≤ u.level - 1 := by
      rcases eq_or_lt_of_le hv_pos_le with hveq | hvlt
      · rw [SkipVertex.lt_iff] at h2
        rcases h2 with hlt | ⟨_, hlev⟩
        · omega
        · omega
      · by_contra hnot
        have hge : u.level ≤ v.level := by omega
        have hle : b ^ u.level ≤ v.pos :=
          le_trans (Nat.pow_le_pow_right (by omega) hge) v.pow_level_le_pos
        omega
    have hdvd_u' : b ^ v.level ∣ u'.pos := by
      rw [hu'_pos]
      exact pow_dvd_pow b hv_lev_le
    have hdiff_ge : b ^ v.level ≤ v.pos - u'.pos :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub v.pow_dvd hdvd_u')
    have hv_gt : b ^ v.level < v.pos := by
      have := u'.pos_pos
      omega
    unfold SkipVertex.jumpTarget? at hv
    simp only [hv_gt, ↓reduceDIte, Option.some.injEq] at hv
    have hv'_pos : v'.pos = v.pos - b ^ v.level := by rw [← hv]; rfl
    omega

/-- Vertebra barrier lemma: no edge of `sllsInternalDigraph b hb` can jump strictly over any
vertebra `(b ^ s, s)`. That is, if `u → w` and `(b ^ s, s) < u`, then `(b ^ s, s) ≤ w`. -/
theorem vertebra_barrier {b : ℕ} (hb : 2 ≤ b) (s : ℕ) {u w : SkipVertex b}
    (hadj : (sllsInternalDigraph b hb).Adj u w) (hu : SkipVertex.vertebra b hb s < u) :
    SkipVertex.vertebra b hb s ≤ w := by
  have hu_pos_gt : b ^ s < u.pos := by
    rw [SkipVertex.lt_iff] at hu
    rcases hu with hlt | ⟨heq, hlev⟩
    · exact hlt
    · have hle : u.level ≤ maxpow b u.pos := u.level_le_maxpow hb
      change b ^ s = u.pos at heq
      rw [← heq, maxpow_pow hb s] at hle
      change s < u.level at hlev
      omega
  rcases hadj with hp | hj
  · unfold SkipVertex.predInternal? at hp
    split_ifs at hp with hlev
    simp only [Option.some.injEq] at hp
    subst hp
    exact SkipVertex.le_iff.mpr (Or.inl hu_pos_gt)
  · suffices hpos : b ^ s ≤ w.pos by
      rw [SkipVertex.le_iff]
      rcases eq_or_lt_of_le hpos with heq | hlt
      · refine Or.inr ⟨heq, ?_⟩
        rw [SkipVertex.jumpTarget?_level_eq_maxpow hb hj, ← heq, maxpow_pow hb s]
        exact le_refl _
      · exact Or.inl hlt
    unfold SkipVertex.jumpTarget? at hj
    split_ifs at hj with hgt hk
    · simp only [Option.some.injEq] at hj
      subst hj
      change b ^ s ≤ u.pos - b ^ u.level
      by_cases hle : u.level ≤ s
      · have hdvd_bs : b ^ u.level ∣ b ^ s := pow_dvd_pow b hle
        have hdvd_diff : b ^ u.level ∣ u.pos - b ^ s := Nat.dvd_sub u.pow_dvd hdvd_bs
        have hdiff_ge : b ^ u.level ≤ u.pos - b ^ s := Nat.le_of_dvd (by omega) hdvd_diff
        omega
      · have hs_lt : s < u.level := not_le.mp hle
        have hpow_ge : b ^ s ≤ b ^ u.level := Nat.pow_le_pow_right (by omega) (le_of_lt hs_lt)
        have hdvd_diff : b ^ u.level ∣ u.pos - b ^ u.level := Nat.dvd_sub u.pow_dvd (dvd_refl _)
        have hdiff_ge : b ^ u.level ≤ u.pos - b ^ u.level := Nat.le_of_dvd (by omega) hdvd_diff
        exact le_trans hpow_ge hdiff_ge
    · simp only [Option.some.injEq] at hj
      subst hj
      change b ^ s ≤ b ^ (u.level - 1)
      have hu_eq : u.pos = b ^ u.level := le_antisymm (not_lt.mp hgt) u.pow_level_le_pos
      have hs_lt : s < u.level := by
        by_contra hnot
        have hge : b ^ u.level ≤ b ^ s := Nat.pow_le_pow_right (by omega) (not_lt.mp hnot)
        omega
      exact Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Induced `AntimonotoneGraph` and `RelIso` for `SLLS_b` -/

/-- Jump function on `ℕ+` induced by `sllsInternalDigraph b hb` via `rankIso b hb`. -/
noncomputable def sllsJumpPNat (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) : ℕ+ :=
  match ((SkipVertex.rankIso b hb).symm m).jumpTarget? hb with
  | some w => SkipVertex.rankIso b hb w
  | none => 1

/-- The `AntimonotoneGraph` on `ℕ+` corresponding to `sllsInternalDigraph b hb` (`b ≥ 2`). -/
noncomputable def sllsAntimonotoneGraph (b : ℕ) (hb : 2 ≤ b) : AntimonotoneGraph where
  jump := sllsJumpPNat b hb
  jump_lt m hm := by
    unfold sllsJumpPNat
    generalize hv_def : (SkipVertex.rankIso b hb).symm m = v
    have hv_ne : v ≠ SkipVertex.base b 1 := by
      intro heq
      have h1 : m = 1 := by
        calc m = SkipVertex.rankIso b hb v := by
              rw [← hv_def]; exact ((SkipVertex.rankIso b hb).apply_symm_apply m).symm
          _ = SkipVertex.rankIso b hb (SkipVertex.base b 1) := by rw [heq]
          _ = 1 := SkipVertex.rankIso_base_one b hb
      exact ne_of_gt hm h1
    cases hj : v.jumpTarget? hb with
    | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb v).mp hj) hv_ne
    | some w =>
      have hlt : SkipVertex.rankIso b hb w < SkipVertex.rankIso b hb v :=
        (SkipVertex.rankIso b hb).strictMono (SkipVertex.jumpTarget?_lt hb hj)
      rw [← hv_def, (SkipVertex.rankIso b hb).apply_symm_apply] at hlt
      exact hlt
  nonCrossing m₁ m₂ h1 h2 := by
    unfold sllsJumpPNat at h1 ⊢
    generalize hu_def : (SkipVertex.rankIso b hb).symm m₁ = u at h1 ⊢
    generalize hv_def : (SkipVertex.rankIso b hb).symm m₂ = v
    have hv_ne : v ≠ SkipVertex.base b 1 := by
      intro heq
      have hm2 : m₂ = 1 := by
        calc m₂ = SkipVertex.rankIso b hb v := by
              rw [← hv_def]; exact ((SkipVertex.rankIso b hb).apply_symm_apply m₂).symm
          _ = 1 := heq ▸ SkipVertex.rankIso_base_one b hb
      have hgt1 : 1 < m₂ := lt_of_le_of_lt one_le h1
      exact ne_of_gt hgt1 hm2
    cases hju : u.jumpTarget? hb with
    | none =>
      simp only [hju] at h1 ⊢
      exact one_le
    | some u' =>
      simp only [hju] at h1 ⊢
      cases hjv : v.jumpTarget? hb with
      | none => exact absurd ((SkipVertex.jumpTarget?_eq_none_iff hb v).mp hjv) hv_ne
      | some v' =>
        have hlt1 : u' < v := by
          have : SkipVertex.rankIso b hb u' < SkipVertex.rankIso b hb v := by
            rw [← hv_def, (SkipVertex.rankIso b hb).apply_symm_apply]
            exact h1
          exact (SkipVertex.rankIso b hb).lt_iff_lt.mp this
        have hlt2 : v < u := by
          rw [← hu_def, ← hv_def]
          exact (SkipVertex.rankIso b hb).symm.strictMono h2
        exact (SkipVertex.rankIso b hb).monotone (slls_nonCrossing hb hju hjv hlt1 hlt2)

/-- Evaluation of `(sllsAntimonotoneGraph b hb).jump`. -/
@[simp] theorem sllsAntimonotoneGraph_jump (b : ℕ) (hb : 2 ≤ b) (m : ℕ+) :
    (sllsAntimonotoneGraph b hb).jump m = sllsJumpPNat b hb m := by
  unfold sllsAntimonotoneGraph
  rfl

/-- `sllsJumpPNat b hb 1 = 1`. -/
@[simp] theorem sllsJumpPNat_one (b : ℕ) (hb : 2 ≤ b) : sllsJumpPNat b hb 1 = 1 := by
  unfold sllsJumpPNat
  have hsymm : (SkipVertex.rankIso b hb).symm 1 = SkipVertex.base b 1 := by
    rw [← SkipVertex.rankIso_base_one b hb]
    exact (SkipVertex.rankIso b hb).symm_apply_apply _
  rw [hsymm, (SkipVertex.jumpTarget?_eq_none_iff hb _).mpr rfl]

/-- Evaluation of `(sllsAntimonotoneGraph b hb).jump` at `rankIso v`. -/
theorem sllsAntimonotoneGraph_jump_rankIso (b : ℕ) (hb : 2 ≤ b) {v w : SkipVertex b}
    (h : v.jumpTarget? hb = some w) :
    (sllsAntimonotoneGraph b hb).jump (SkipVertex.rankIso b hb v) =
      SkipVertex.rankIso b hb w := by
  simp [sllsAntimonotoneGraph, sllsJumpPNat, h]

/-- Exact digraph isomorphism `RelIso` between `sllsInternalDigraph b hb` and
`(sllsAntimonotoneGraph b hb).digraph` (`main.tex:517, 624`). -/
noncomputable def sllsInternal_relIso_antimonotone (b : ℕ) (hb : 2 ≤ b) :
    (sllsInternalDigraph b hb).Adj ≃r (sllsAntimonotoneGraph b hb).digraph.Adj where
  toEquiv := (SkipVertex.rankIso b hb).toEquiv
  map_rel_iff' {u w} := by
    change (sllsAntimonotoneGraph b hb).digraph.Adj
        (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w) ↔
      (sllsInternalDigraph b hb).Adj u w
    rw [AntimonotoneGraph.digraph_adj_iff]
    constructor
    · rintro ⟨hu1, hpred | hjump⟩
      · exact sllsInternal_adj_rank_pred hb hu1 hpred
      · simp only [sllsAntimonotoneGraph, sllsJumpPNat, OrderIso.symm_apply_apply] at hjump
        cases hj : u.jumpTarget? hb with
        | none =>
          have hueq := (SkipVertex.jumpTarget?_eq_none_iff hb u).mp hj
          have hr1 : SkipVertex.rankIso b hb u = 1 := hueq ▸ SkipVertex.rankIso_base_one b hb
          exact absurd hr1 (ne_of_gt hu1)
        | some u' =>
          rw [hj] at hjump
          have hweq : w = u' := (SkipVertex.rankIso b hb).injective hjump
          exact Or.inr (hweq ▸ hj)
    · intro hadj
      have hu1 : 1 < SkipVertex.rankIso b hb u :=
        lt_of_le_of_lt one_le (sllsInternal_adj_rank_lt hb hadj)
      refine ⟨hu1, ?_⟩
      rcases hadj with hp | hj
      · left
        apply PNat.eq
        rw [SkipVertex.rankIso_val, PNat.sub_coe]
        simp only [hu1, ↓reduceIte, PNat.one_coe, SkipVertex.rankIso_val]
        have := SkipVertex.rankVal_predInternal hp
        omega
      · right
        simp only [sllsAntimonotoneGraph, sllsJumpPNat, OrderIso.symm_apply_apply, hj]

/-- Underlying map of `sllsInternal_relIso_antimonotone` is `SkipVertex.rankIso`. -/
@[simp] theorem sllsInternal_relIso_antimonotone_apply (b : ℕ) (hb : 2 ≤ b) (v : SkipVertex b) :
    sllsInternal_relIso_antimonotone b hb v = SkipVertex.rankIso b hb v := by
  unfold sllsInternal_relIso_antimonotone
  rfl

/-- Every dipath in `sllsDigraph b hb` between two internal vertices stays entirely inside
internal vertices (`Sum.inl`). -/
theorem sllsDigraph_dipath_internal {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b}
    {p : List (SllsVertex b)} (hp : (sllsDigraph b hb).IsDipath (Sum.inl u) (Sum.inl w) p) :
    ∃ q : List (SkipVertex b), p = q.map Sum.inl ∧ (sllsInternalDigraph b hb).IsDipath u w q := by
  induction p generalizing u with
  | nil => exact absurd rfl (isDipath_ne_nil hp)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h1 : a = Sum.inl u := Option.some.inj hp.2.1
      have h2 : a = Sum.inl w := Option.some.inj hp.2.2.1
      have huw : u = w := Sum.inl.inj (h1.symm.trans h2)
      subst huw
      exact ⟨[u], by rw [h1]; rfl, isDipath_singleton _ _⟩
    | cons c cs =>
      rw [isDipath_cons_cons_iff] at hp
      rcases hp with ⟨ha, hnotmem, hac, hrest⟩
      subst ha
      cases c with
      | inr s =>
        cases cs with
        | nil =>
          have := Option.some.inj hrest.2.2.1
          exact absurd this Sum.inr_ne_inl
        | cons d ds =>
          rw [isDipath_cons_cons_iff] at hrest
          exact False.elim hrest.2.2.1
      | inl v =>
        have huv : (sllsInternalDigraph b hb).Adj u v :=
          (sllsDigraph_adj_inl_inl b hb u v).mp hac
        obtain ⟨q, hqmap, hqdip⟩ := ih hrest
        refine ⟨u :: q, by rw [List.map_cons, hqmap], isDipath_cons huv hqdip ?_⟩
        intro huq
        exact hnotmem (hqmap ▸ List.mem_map_of_mem huq)

/-- Lifting an internal dipath in `sllsInternalDigraph b hb` to `sllsDigraph b hb`. -/
theorem sllsInternal_dipath_lift {b : ℕ} (hb : 2 ≤ b) {u w : SkipVertex b} {q : List (SkipVertex b)}
    (hq : (sllsInternalDigraph b hb).IsDipath u w q) :
    (sllsDigraph b hb).IsDipath (Sum.inl u) (Sum.inl w) (q.map Sum.inl) := by
  rcases hq with ⟨hnodup, hhead, hlast, hchain⟩
  refine ⟨hnodup.map Sum.inl_injective, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhead]; rfl
  · rw [List.getLast?_map, hlast]; rfl
  · rw [List.isChain_map]
    exact hchain.imp (fun _ _ h ↦ (sllsDigraph_adj_inl_inl b hb _ _).mpr h)

/-- Transporting a dipath along a `RelIso` `G.Adj ≃r H.Adj`. -/
theorem isDipath_map_relIso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (e : G.Adj ≃r H.Adj) {u w : V} {p : List V} (hp : G.IsDipath u w p) :
    H.IsDipath (e u) (e w) (p.map e) := by
  rcases hp with ⟨hnodup, hhead, hlast, hchain⟩
  refine ⟨hnodup.map e.injective, ?_, ?_, ?_⟩
  · rw [List.head?_map, hhead]; rfl
  · rw [List.getLast?_map, hlast]; rfl
  · rw [List.isChain_map]
    exact hchain.imp (fun _ _ h ↦ e.map_rel_iff.mpr h)

/-- The canonical unique shortest dipath in `sllsInternalDigraph b hb` between `u` and `w`
(`w ≤ u`), obtained via `AntimonotoneGraph.greedyPath`. -/
noncomputable def sllsShortestPath (b : ℕ) (hb : 2 ≤ b) (u w : SkipVertex b) :
    List (SkipVertex b) :=
  ((sllsAntimonotoneGraph b hb).greedyPath
    (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w)).map (SkipVertex.rankIso b hb).symm

/-- Equational characterization of `sllsShortestPath` in terms of `greedyPath`. -/
theorem sllsShortestPath_eq_map (b : ℕ) (hb : 2 ≤ b) (u w : SkipVertex b) :
    sllsShortestPath b hb u w =
      ((sllsAntimonotoneGraph b hb).greedyPath
        (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w)).map
          (SkipVertex.rankIso b hb).symm := by
  unfold sllsShortestPath; rfl

/-- `sllsShortestPath b hb u w` is the unique shortest directed path from `u` to `w` in
`sllsInternalDigraph b hb` whenever `w ≤ u`. -/
theorem sllsShortestPath_isShortestDipath (b : ℕ) (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : w ≤ u) :
    IsShortestDipath (sllsInternalDigraph b hb) u w (sllsShortestPath b hb u w) := by
  let e := sllsInternal_relIso_antimonotone b hb
  have hr : SkipVertex.rankIso b hb w ≤ SkipVertex.rankIso b hb u :=
    (SkipVertex.rankIso b hb).monotone h
  have hdip := isDipath_map_relIso e.symm ((sllsAntimonotoneGraph b hb).greedyPath_isDipath hr)
  have heu : e.symm (SkipVertex.rankIso b hb u) = u := (SkipVertex.rankIso b hb).symm_apply_apply u
  have hew : e.symm (SkipVertex.rankIso b hb w) = w := (SkipVertex.rankIso b hb).symm_apply_apply w
  rw [heu, hew] at hdip
  refine ⟨hdip, ?_⟩
  intro q hq
  have hq' := isDipath_map_relIso e hq
  have hlen := ((sllsAntimonotoneGraph b hb).greedyPath_isShortestDipath hr).2 (q.map e) hq'
  simpa [sllsShortestPath] using hlen

/-- Uniqueness of shortest directed paths in `sllsInternalDigraph b hb`. -/
theorem sllsInternal_isShortestDipath_unique (b : ℕ) (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : w ≤ u) {p : List (SkipVertex b)} (hp : IsShortestDipath (sllsInternalDigraph b hb) u w p) :
    p = sllsShortestPath b hb u w := by
  let e := sllsInternal_relIso_antimonotone b hb
  have hr : SkipVertex.rankIso b hb w ≤ SkipVertex.rankIso b hb u :=
    (SkipVertex.rankIso b hb).monotone h
  have hpe : IsShortestDipath (sllsAntimonotoneGraph b hb).digraph
      (SkipVertex.rankIso b hb u) (SkipVertex.rankIso b hb w) (p.map e) := by
    refine ⟨isDipath_map_relIso e hp.1, ?_⟩
    intro q hq
    have hq' := isDipath_map_relIso e.symm hq
    have heu : e.symm (SkipVertex.rankIso b hb u) = u :=
      (SkipVertex.rankIso b hb).symm_apply_apply u
    have hew : e.symm (SkipVertex.rankIso b hb w) = w :=
      (SkipVertex.rankIso b hb).symm_apply_apply w
    rw [heu, hew] at hq'
    simpa using hp.2 (q.map e.symm) hq'
  have heq := (sllsAntimonotoneGraph b hb).isShortestDipath_eq_greedyPath hr hpe
  calc p = (p.map e).map e.symm := by
        rw [List.map_map]
        simp
    _ = sllsShortestPath b hb u w := by rw [heq]; rfl

/-- Lifted shortest path optimality in the full digraph `sllsDigraph b hb` between internal
vertices `u` and `w` (`w ≤ u`). -/
theorem sllsShortestPath_lift_isShortestDipath (b : ℕ) (hb : 2 ≤ b) {u w : SkipVertex b}
    (h : w ≤ u) :
    IsShortestDipath (sllsDigraph b hb) (Sum.inl u) (Sum.inl w)
      ((sllsShortestPath b hb u w).map Sum.inl) := by
  have hsp := sllsShortestPath_isShortestDipath b hb h
  refine ⟨sllsInternal_dipath_lift hb hsp.1, ?_⟩
  intro q hq
  obtain ⟨q', rfl, hq'⟩ := sllsDigraph_dipath_internal hb hq
  simpa using hsp.2 q' hq'

/-! ### Prefix-subgraph vertex count and linear graph size (`main.tex:685`) -/

/-- Exact double-counting identity (Legendre's formula for `maxpow b`):
`∑_{j=1}^n maxpow b j = ∑_{k=1}^{Nat.log b n} (n / b ^ k)`. -/
theorem sum_maxpow_eq_sum_div (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.range n, maxpow b (j + 1) =
      ∑ k ∈ Finset.range (Nat.log b n), n / b ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlog_le : Nat.log b n ≤ Nat.log b (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    have hzero : ∀ k, Nat.log b n ≤ k → n / b ^ (k + 1) = 0 := by
      intro k hk
      apply Nat.div_eq_of_lt
      have h1 : n < b ^ (Nat.log b n + 1) := Nat.lt_pow_succ_log_self (by omega) n
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hih_ext : ∑ k ∈ Finset.range (Nat.log b n), n / b ^ (k + 1) =
        ∑ k ∈ Finset.range (Nat.log b (n + 1)), n / b ^ (k + 1) := by
      apply Finset.sum_subset (Finset.range_mono hlog_le)
      intro k _ hnot
      rw [Finset.mem_range] at hnot
      exact hzero k (not_lt.mp hnot)
    rw [Finset.sum_range_succ, ih, hih_ext]
    have hstep : ∀ k : ℕ, (n + 1) / b ^ (k + 1) =
        n / b ^ (k + 1) + if b ^ (k + 1) ∣ n + 1 then 1 else 0 := by
      intro k
      rw [Nat.succ_div]
    have hsum_step : ∑ k ∈ Finset.range (Nat.log b (n + 1)), (n + 1) / b ^ (k + 1) =
        (∑ k ∈ Finset.range (Nat.log b (n + 1)), n / b ^ (k + 1)) +
        ∑ k ∈ Finset.range (Nat.log b (n + 1)), if b ^ (k + 1) ∣ n + 1 then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ ↦ hstep k)
    rw [hsum_step]
    congr 1
    have hmp_le : maxpow b (n + 1) ≤ Nat.log b (n + 1) := by
      apply Nat.le_log_of_pow_le (by omega)
      exact Nat.le_of_dvd (Nat.succ_pos n) (pow_maxpow_dvd hb (Nat.succ_pos n))
    have hfilter :
        (Finset.range (Nat.log b (n + 1))).filter (fun k ↦ b ^ (k + 1) ∣ n + 1) =
          Finset.range (maxpow b (n + 1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, pow_dvd_iff_le_maxpow hb (Nat.succ_pos n),
        Nat.succ_eq_add_one]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul, mul_one]
    rfl

/-- Sharp telescoping bound: for all `b ≥ 2` and `n ≥ 1`,
`(b - 1) * ∑_{j=1}^n maxpow b j ≤ n - 1`. -/
theorem mul_sum_maxpow_le (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (b - 1) * ∑ j ∈ Finset.range n, maxpow b (j + 1) ≤ n - 1 := by
  rw [sum_maxpow_eq_sum_div b hb n]
  set K := Nat.log b n
  have hterm : ∀ k : ℕ, (b - 1) * (n / b ^ (k + 1)) + n / b ^ (k + 1) ≤ n / b ^ k := by
    intro k
    have h1 : (b - 1) * (n / b ^ (k + 1)) + n / b ^ (k + 1) = b * (n / b ^ (k + 1)) := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * (n / b ^ (k + 1)) + n / b ^ (k + 1)
          = (b - 1 + 1) * (n / b ^ (k + 1)) := by ring
        _ = b * (n / b ^ (k + 1)) := by rw [this]
    rw [h1, pow_succ, ← Nat.div_div_eq_div_mul, mul_comm]
    exact Nat.div_mul_le_self (n / b ^ k) b
  have htele : ∀ m : ℕ,
      (b - 1) * (∑ k ∈ Finset.range m, n / b ^ (k + 1)) + n / b ^ m ≤ n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hm := hterm m
      omega
  have hK := htele K
  have hdivK : 1 ≤ n / b ^ K := by
    have hle : b ^ K ≤ n := Nat.pow_log_le_self b (by omega)
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by simpa using hle)
  omega

/-- The finite vertex set of the prefix subgraph of `SLLS_b` for a sequence of length `n`:
sinks `1, …, n` together with all internal vertices `(m, k)` with `1 ≤ m ≤ n` and `b ^ k ∣ m`
(`main.tex:685`). -/
def prefixVertices (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : Finset (SllsVertex b) :=
  ((Finset.range n).image (fun i ↦ Sum.inr ⟨i + 1, Nat.succ_pos i⟩)) ∪
  (Finset.range n).biUnion (fun i ↦
    (Finset.range (1 + maxpow b (i + 1))).attach.image (fun ⟨k, hk⟩ ↦
      Sum.inl ⟨i + 1, k, Nat.succ_pos i,
        (pow_dvd_iff_le_maxpow hb (Nat.succ_pos i) k).mpr
          (by
            have hmem := Finset.mem_range.mp hk
            rw [Nat.succ_eq_add_one]
            omega)⟩))

/-- Exact vertex count of `prefixVertices b hb n`. -/
theorem prefixVertices_card (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (prefixVertices b hb n).card = n + prefixInternalCount b n := by
  unfold prefixVertices prefixInternalCount
  rw [Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.card_image_of_injective]
      · exact Finset.card_range n
      · intro i j hij
        exact Nat.succ.inj (congrArg Subtype.val (Sum.inr.inj hij))
    · rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro ⟨k₁, _⟩ ⟨k₂, _⟩ h
          have hlev : k₁ = k₂ := congrArg SkipVertex.level (Sum.inl.inj h)
          exact Subtype.ext hlev
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxi hxj
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxi hxj
        rcases hxi with ⟨_, _, rfl⟩
        rcases hxj with ⟨_, _, hEq⟩
        exact hij (Nat.succ.inj (congrArg SkipVertex.pos (Sum.inl.inj hEq)).symm)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, hEq⟩
    exact Sum.inl_ne_inr hEq

/-- General linear vertex-count bound for `SLLS_b` (`b ≥ 2`, `n ≥ 1`):
`|V(prefix_n)| ≤ 2n + (n - 1) / (b - 1)`. -/
theorem prefixVertices_card_le (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (prefixVertices b hb n).card ≤ 2 * n + (n - 1) / (b - 1) := by
  rw [prefixVertices_card]
  unfold prefixInternalCount
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  simp only [nsmul_eq_mul, mul_one]
  have hmul := mul_sum_maxpow_le b hb hn
  have hdiv : ∑ j ∈ Finset.range n, maxpow b (j + 1) ≤ (n - 1) / (b - 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
  linarith

/-- Linear vertex-count bound for `SLLS_2` and `SLLS_3` (`main.tex:685`): the prefix subgraph for
a sequence of length `n ≥ 1` has strictly fewer than `3n` vertices (in particular at most `3n`). -/
theorem slls_prefixVertices_card_lt_three_mul (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (prefixVertices b hb n).card < 3 * n := by
  have hle := prefixVertices_card_le b hb hn
  have hdiv : (n - 1) / (b - 1) ≤ n - 1 := Nat.div_le_self (n - 1) (b - 1)
  omega

end Papers.arxiv_2308_15058
