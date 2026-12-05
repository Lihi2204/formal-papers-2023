module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ait Sadi Nassima and Chemlal Rezki,
"Dynamical properties of a cellular automaton model of language shift in Algeria",
arXiv:2304.01229 (v1), https://arxiv.org/abs/2304.01229. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.Dynamics.SymbolicDynamics.Cocycle

/-!
# Cellular Automaton Model of Language Shift and Dynamical Properties

This module formalizes the two-dimensional four-state cellular automaton model of language shift on
`(ℤ × ℤ) → Fin 4` studied by Ait Sadi and Chemlal (`arXiv:2304.01229v1`), together with the Von
Neumann and Moore neighborhoods of Section 2.1, the periodic-point notions of Section 2, the
Moore-neighborhood sums and local transition rule of Section 3, the dynamical properties of
Section 3.1 (surjectivity and absence of strictly periodic points), and the sharp parameter
characterizations of when the automaton admits infinitely many fixed points and when it admits
strictly temporally periodic points.

Each cell state `a : Fin 4` encodes a binary pair `(m, n) ∈ Fin 2 × Fin 2` via `p = n + 2 * m`,
where `m = a.1 / 2` indicates use of Arabic (`1`) versus Amazigh (`0`) and
`n = a.1 - 2 * (a.1 / 2) = a.1 % 2` indicates use of English (`1`) versus French (`0`). At each
lattice site `p : ℤ × ℤ`, the Moore neighborhood sums `sigmaZero x p` and `sigmaOne x p` count how
many cells in the `3 × 3` box around `p` have `m = 1` and `n = 1`, respectively, and the global
transition map `languageShiftCA Pz Pe` switches each `0` bit to `1` once the corresponding
neighborhood count reaches the threshold `Pz` or `Pe`.

## Main declarations

* `langStateEncode`, `langStateEquiv`, `arabicBit`, `englishBit`: binary encoding
  `(m, n) ↦ n + 2 * m` between `Fin 2 × Fin 2` and `Fin 4` and its bit projections.
* `z2VonNeumann`, `sigmaZero`, `sigmaOne`: the `5`-cell Von Neumann neighborhood
  `z2VonNeumann ⊆ z2Box 1` and Moore neighborhood bit sums around `p : ℤ × ℤ`, with `z2Box 1` sum
  reformulations and sharp upper bounds (`≤ 9`, and `≤ 8` when the center bit is `0`).
* `languageShiftStep`, `languageShiftLocalRule`, `languageShiftCA`: pointwise step rule, local
  block rule on `z2Box 1 → Fin 4`, and global cellular automaton on `(ℤ × ℤ) → Fin 4`, identified as
  a `slidingBlockCode` (`languageShiftCA_eq_slidingBlockCode`), hence continuous
  (`continuous_languageShiftCA`) and shift-equivariant (`languageShiftCA_shift`).
* `transposeZ2Config`, `swapLangState`, `swapLangConfig`, `LangBitwiseLe`, `allZeroConfig`,
  `allThreeConfig`: coordinate transpose symmetry, bit-swap parameter duality exchanging
  `(Pz, Pe)` with `(Pe, Pz)`, pointwise and pairwise bitwise monotonicity, and constant reference
  configurations.
* `IsPeriodicOfPeriod`, `IsStrictlyPeriodic`, `IsUltimatelyPeriodic`, `IsSpatiallyPeriodic`,
  `IsStrictlyTemporallyPeriodic`: minimal-period, strictly periodic (`p ≥ 2`), ultimately
  periodic, spatially periodic, and literal strictly temporally periodic points
  (`(∃ p, IsPeriodicOfPeriod F p x) ∧ ¬ IsSpatiallyPeriodic x`).
* `languageShiftCA_nine_nine_apply`, `isFixedPt_languageShiftCA_nine_nine`: every configuration is
  a fixed point at `(Pz, Pe) = (9, 9)`.
* `ringThreeConfig`, `not_exists_languageShiftCA_eq_ringThreeConfig_of_lt_nine`,
  `not_surjective_languageShiftCA`, `surjective_languageShiftCA_iff`: the `3 × 3` ring
  configuration with `0` at the center and `3` on the Chebyshev unit sphere has no preimage
  whenever `Pz ≤ 8`, characterizing surjectivity on `0 ≤ Pz, Pe ≤ 9` by `(Pz, Pe) = (9, 9)`.
* `isFixedPt_of_isPeriodicPt_languageShiftCA`, `not_isStrictlyPeriodic_languageShiftCA`,
  `not_exists_isStrictlyPeriodic_languageShiftCA`,
  `not_isStrictlyPeriodic_and_not_isSpatiallyPeriodic_languageShiftCA`,
  `isStrictlyTemporallyPeriodic_languageShiftCA_iff`: every periodic point of positive period is a
  fixed point, so no strictly periodic point of minimal period `p ≥ 2` exists, and strict temporal
  periodicity reduces to fixed points that are not spatially periodic.
* `fixedPoints_languageShiftCA_zero_zero`, `finite_fixedPoints_languageShiftCA_of_le_one`,
  `not_isStrictlyTemporallyPeriodic_languageShiftCA_of_le_one`, `singleThreeOneConfig`,
  `isFixedPt_singleThreeOneConfig_of_two_le`, `not_isSpatiallyPeriodic_singleThreeOneConfig`,
  `isStrictlyTemporallyPeriodic_singleThreeOneConfig_of_two_le`,
  `exists_isStrictlyTemporallyPeriodic_languageShiftCA_iff`,
  `infinite_fixedPoints_languageShiftCA_of_two_le`, `infinite_fixedPoints_languageShiftCA_iff`:
  single-site `3`-over-`1` configurations and sharp characterizations (`2 ≤ Pz ∨ 2 ≤ Pe`) of when
  `languageShiftCA Pz Pe` admits infinitely many fixed points and when it admits strictly
  temporally periodic points.

## Source correspondence

* `arXiv:2304.01229v1`, Section 2.1, Figures 1–2 (`\label{fig:Neumann neighboor}`, l. 228–246):
  `z2VonNeumann`, `card_z2VonNeumann`,
  `z2VonNeumann_subset_z2Box_one`, `card_z2Box_one`.
* `arXiv:2304.01229v1`, Section 2.1 (l. 263–269): `IsPeriodicOfPeriod`, `IsStrictlyPeriodic`,
  `IsUltimatelyPeriodic`, `IsSpatiallyPeriodic`, `IsStrictlyTemporallyPeriodic`,
  `isStrictlyTemporallyPeriodic_iff_exists_pos`.
* `arXiv:2304.01229v1`, Section 3, Table 1 (`\label{tab:my_label}`, l. 350–384):
  `langStateEncode`, `langStateEquiv`, `arabicBit`, `englishBit`.
* `arXiv:2304.01229v1`, Section 3, Notation 3 (l. 387–408): `sigmaZero`, `sigmaOne`.
* `arXiv:2304.01229v1`, Section 3, Figure 3 (`\label{fig:my_label}`, l. 411–429):
  `languageShiftStep`, `languageShiftLocalRule`, `languageShiftCA`.
* `arXiv:2304.01229v1`, Section 3.1, Proposition 4 (l. 436–467):
  `languageShiftCA_nine_nine_apply`, `isFixedPt_languageShiftCA_nine_nine`.
* `arXiv:2304.01229v1`, Section 3.1, Proposition 5 (l. 469–568): `ringThreeConfig`,
  `not_exists_languageShiftCA_eq_ringThreeConfig_of_lt_nine`, `not_surjective_languageShiftCA`,
  `surjective_languageShiftCA_iff`.
* `arXiv:2304.01229v1`, Section 3.1, Proposition 6 and Figure 4 (`\label{1}`, l. 570–602):
  `isFixedPt_of_isPeriodicPt_languageShiftCA`, `not_isStrictlyPeriodic_languageShiftCA`,
  `not_exists_isStrictlyPeriodic_languageShiftCA`,
  `not_isStrictlyPeriodic_and_not_isSpatiallyPeriodic_languageShiftCA`.
* `arXiv:2304.01229v1`, Section 3.2 (l. 618): `fixedPoints_languageShiftCA_zero_zero`,
  `finite_fixedPoints_languageShiftCA_of_le_one`, `singleThreeOneConfig`,
  `isFixedPt_singleThreeOneConfig_of_two_le`, `infinite_fixedPoints_languageShiftCA_of_two_le`,
  `infinite_fixedPoints_languageShiftCA_iff`.
* `arXiv:2304.01229v1`, Section 4 (l. 806–808): `isStrictlyTemporallyPeriodic_languageShiftCA_iff`,
  `not_isStrictlyTemporallyPeriodic_languageShiftCA_of_le_one`,
  `not_isSpatiallyPeriodic_singleThreeOneConfig`,
  `isStrictlyTemporallyPeriodic_singleThreeOneConfig_of_two_le`,
  `exists_isStrictlyTemporallyPeriodic_languageShiftCA_iff`.

## Formalization Notes

* `arXiv:2304.01229v1`, Section 3.2 (l. 618): the introductory prose statement that the
  cellular automaton $K$ admits infinitely many fixed points requires at least one threshold
  parameter to be at least `2` (`2 ≤ Pz ∨ 2 ≤ Pe`, proved in
  `infinite_fixedPoints_languageShiftCA_iff`). When `Pz ≤ 1` and `Pe ≤ 1`, every fixed point of
  `languageShiftCA Pz Pe` is spatially constant, so `Function.fixedPoints (languageShiftCA Pz Pe)`
  is finite with at most four elements (`finite_fixedPoints_languageShiftCA_of_le_one`), and at
  `(Pz, Pe) = (0, 0)` the constant configuration `allThreeConfig` is the unique fixed point
  (`fixedPoints_languageShiftCA_zero_zero`).
* `arXiv:2304.01229v1`, Section 4 (l. 806–808): the concluding summary states that the
  cellular automaton has no strictly temporally periodic points for any values of `Pz` and `Pe`.
  Proposition 6 in Section 3.1 (l. 570–602) establishes that no configuration has minimal temporal
  period `p ≥ 2` (`not_isStrictlyPeriodic_languageShiftCA`,
  `not_isStrictlyPeriodic_and_not_isSpatiallyPeriodic_languageShiftCA`). Under the Section 2.1
  definition of strictly temporally periodic points (l. 267–269, configurations periodic under `F`
  without being spatially periodic under `shift`, formalized literally in
  `IsStrictlyTemporallyPeriodic`), every fixed point has minimal temporal period `p = 1`, so
  `IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) x` holds if and only if `x` is a fixed
  point that is not spatially periodic (`isStrictlyTemporallyPeriodic_languageShiftCA_iff`). Thus
  strictly temporally periodic points are absent when `Pz ≤ 1` and `Pe ≤ 1`
  (`not_isStrictlyTemporallyPeriodic_languageShiftCA_of_le_one`), whereas whenever
  `2 ≤ Pz ∨ 2 ≤ Pe` (including `(Pz, Pe) = (9, 9)`) spatially non-periodic fixed points such as
  `singleThreeOneConfig 0` (or `swapLangConfig (singleThreeOneConfig 0)`) are strictly temporally
  periodic (`isStrictlyTemporallyPeriodic_singleThreeOneConfig_of_two_le`,
  `exists_isStrictlyTemporallyPeriodic_languageShiftCA_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01229

open SymbolicDynamics.FullShift

/-! ### Binary state encoding on `Fin 4` -/

/-- Encode a binary language-state pair `(m, n) ∈ Fin 2 × Fin 2` as `n + 2 * m` in `Fin 4`, where
`m` is the Arabic/Amazigh bit and `n` is the English/French bit. -/
def langStateEncode (m n : Fin 2) : Fin 4 :=
  ⟨n.1 + 2 * m.1, by omega⟩

/-- Definitional expansion of `langStateEncode`. -/
theorem langStateEncode_def (m n : Fin 2) :
    langStateEncode m n = ⟨n.1 + 2 * m.1, by omega⟩ := rfl

@[simp, grind =]
theorem val_langStateEncode (m n : Fin 2) :
    (langStateEncode m n).1 = n.1 + 2 * m.1 := rfl

@[simp, grind =]
theorem langStateEncode_zero_zero : langStateEncode 0 0 = 0 := rfl

@[simp, grind =]
theorem langStateEncode_zero_one : langStateEncode 0 1 = 1 := rfl

@[simp, grind =]
theorem langStateEncode_one_zero : langStateEncode 1 0 = 2 := rfl

@[simp, grind =]
theorem langStateEncode_one_one : langStateEncode 1 1 = 3 := rfl

/-- High-order binary bit `a.1 / 2` of a state `a : Fin 4` (`0` for Amazigh, `1` for Arabic). -/
def arabicBit (a : Fin 4) : ℕ :=
  a.1 / 2

/-- Definitional expansion of `arabicBit`. -/
theorem arabicBit_def (a : Fin 4) : arabicBit a = a.1 / 2 := rfl

/-- Low-order binary bit `a.1 - 2 * (a.1 / 2)` of a state `a : Fin 4` (`0` for French, `1` for
English). -/
def englishBit (a : Fin 4) : ℕ :=
  a.1 - 2 * (a.1 / 2)

/-- Definitional expansion of `englishBit`. -/
theorem englishBit_def (a : Fin 4) : englishBit a = a.1 - 2 * (a.1 / 2) := rfl

/-- The low-order bit `a.1 - 2 * (a.1 / 2)` coincides with `a.1 % 2`. -/
theorem englishBit_eq_mod (a : Fin 4) : englishBit a = a.1 % 2 := by
  rw [englishBit_def]
  omega

/-- The high-order bit `arabicBit a` of `a : Fin 4` is at most `1`. -/
theorem arabicBit_le_one (a : Fin 4) : arabicBit a ≤ 1 := by
  rw [arabicBit_def]
  omega

/-- The low-order bit `englishBit a` of `a : Fin 4` is at most `1`. -/
theorem englishBit_le_one (a : Fin 4) : englishBit a ≤ 1 := by
  rw [englishBit_eq_mod]
  omega

/-- Binary decomposition `a.1 = englishBit a + 2 * arabicBit a` for every `a : Fin 4`. -/
theorem val_eq_englishBit_add_two_mul_arabicBit (a : Fin 4) :
    a.1 = englishBit a + 2 * arabicBit a := by
  rw [englishBit_def, arabicBit_def]
  omega

@[simp, grind =]
theorem arabicBit_zero : arabicBit 0 = 0 := rfl

@[simp, grind =]
theorem arabicBit_one : arabicBit 1 = 0 := rfl

@[simp, grind =]
theorem arabicBit_two : arabicBit 2 = 1 := rfl

@[simp, grind =]
theorem arabicBit_three : arabicBit 3 = 1 := rfl

@[simp, grind =]
theorem arabicBit_langStateEncode (m n : Fin 2) :
    arabicBit (langStateEncode m n) = m.1 := by
  rw [arabicBit_def, val_langStateEncode]
  omega

@[simp, grind =]
theorem englishBit_zero : englishBit 0 = 0 := rfl

@[simp, grind =]
theorem englishBit_one : englishBit 1 = 1 := rfl

@[simp, grind =]
theorem englishBit_two : englishBit 2 = 0 := rfl

@[simp, grind =]
theorem englishBit_three : englishBit 3 = 1 := rfl

@[simp, grind =]
theorem englishBit_langStateEncode (m n : Fin 2) :
    englishBit (langStateEncode m n) = n.1 := by
  rw [englishBit_eq_mod, val_langStateEncode]
  omega

private lemma ext_div_two_mod_two {a b : Fin 4} (hdiv : a.1 / 2 = b.1 / 2)
    (hmod : a.1 % 2 = b.1 % 2) : a = b :=
  Fin.ext (by omega)

/-- Two states in `Fin 4` are equal when their `arabicBit` and `englishBit` projections agree. -/
theorem ext_arabicBit_englishBit {a b : Fin 4} (ha : arabicBit a = arabicBit b)
    (he : englishBit a = englishBit b) : a = b := by
  rw [arabicBit_def, arabicBit_def] at ha
  rw [englishBit_eq_mod, englishBit_eq_mod] at he
  exact ext_div_two_mod_two ha he

/-- Equivalence `Fin 2 × Fin 2 ≃ Fin 4` sending `(m, n)` to `langStateEncode m n` and decoding
`p : Fin 4` as `(p.1 / 2, p.1 % 2)`. -/
def langStateEquiv : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := langStateEncode p.1 p.2
  invFun p := (⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, by omega⟩)
  left_inv := fun ⟨m, n⟩ ↦ by
    ext <;> simp only [val_langStateEncode] <;> omega
  right_inv p := Fin.ext (by simp only [val_langStateEncode]; omega)

/-- Definitional expansion of `langStateEquiv`. -/
theorem langStateEquiv_def :
    langStateEquiv =
      { toFun := fun p ↦ langStateEncode p.1 p.2
        invFun := fun p ↦ (⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, by omega⟩)
        left_inv := langStateEquiv.left_inv
        right_inv := langStateEquiv.right_inv } := rfl

@[simp, grind =]
theorem langStateEquiv_apply (p : Fin 2 × Fin 2) :
    langStateEquiv p = langStateEncode p.1 p.2 := rfl

@[simp, grind =]
theorem langStateEquiv_symm_apply (p : Fin 4) :
    langStateEquiv.symm p = (⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, by omega⟩) := rfl

/-! ### Von Neumann and Moore neighborhoods and bit sums `sigmaZero`, `sigmaOne` -/

/-- Two-dimensional Von Neumann neighborhood `{(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}` of the
origin in `ℤ × ℤ`. -/
def z2VonNeumann : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Definitional expansion of `z2VonNeumann`. -/
theorem z2VonNeumann_def :
    z2VonNeumann = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)} := rfl

@[simp, grind =]
theorem mem_z2VonNeumann_iff {p : ℤ × ℤ} :
    p ∈ z2VonNeumann ↔ p.1.natAbs + p.2.natAbs ≤ 1 := by
  rcases p with ⟨a, b⟩
  simp only [z2VonNeumann_def, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- The two-dimensional Von Neumann neighborhood `z2VonNeumann` has cardinality `5`. -/
@[simp]
theorem card_z2VonNeumann : z2VonNeumann.card = 5 := by decide

/-- The Von Neumann neighborhood `z2VonNeumann` is contained in the unit Moore neighborhood
`z2Box 1`. -/
theorem z2VonNeumann_subset_z2Box_one : z2VonNeumann ⊆ z2Box 1 := by
  intro p hp
  rw [mem_z2VonNeumann_iff] at hp
  rw [mem_z2Box_iff_max_natAbs]
  omega

/-- Sum of high-order bits `(x (p.1 + r, p.2 + s)).1 / 2` over `r, s ∈ [-1, 1]` around `p : ℤ × ℤ`.
-/
def sigmaZero (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) : ℕ :=
  ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1, (x (p.1 + r, p.2 + s)).1 / 2

/-- Definitional expansion of `sigmaZero`. -/
theorem sigmaZero_def (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero x p =
      ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1, (x (p.1 + r, p.2 + s)).1 / 2 :=
  rfl

/-- Sum of low-order bits `(x (p.1 + r, p.2 + s)).1 - 2 * ((x (p.1 + r, p.2 + s)).1 / 2)` over
`r, s ∈ [-1, 1]` around `p : ℤ × ℤ`. -/
def sigmaOne (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) : ℕ :=
  ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1,
    ((x (p.1 + r, p.2 + s)).1 - 2 * ((x (p.1 + r, p.2 + s)).1 / 2))

/-- Definitional expansion of `sigmaOne`. -/
theorem sigmaOne_def (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne x p =
      ∑ r ∈ Finset.Icc (-1 : ℤ) 1, ∑ s ∈ Finset.Icc (-1 : ℤ) 1,
        ((x (p.1 + r, p.2 + s)).1 - 2 * ((x (p.1 + r, p.2 + s)).1 / 2)) :=
  rfl

/-- Reformulation of `sigmaZero x p` as a single sum over the centered `3 × 3` Moore box
`z2Box 1`. -/
theorem sigmaZero_eq_sum_z2Box (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero x p = ∑ u ∈ z2Box 1, (x (p + u)).1 / 2 := by
  rw [sigmaZero_def, z2Box_def, Nat.cast_one, Finset.sum_product]
  rfl

/-- Reformulation of `sigmaOne x p` as a single sum of `(x (p + u)).1 % 2` over `z2Box 1`. -/
theorem sigmaOne_eq_sum_z2Box (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne x p = ∑ u ∈ z2Box 1, (x (p + u)).1 % 2 := by
  rw [sigmaOne_def, z2Box_def, Nat.cast_one, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  change (x (p.1 + r, p.2 + s)).1 - 2 * ((x (p.1 + r, p.2 + s)).1 / 2) =
    (x (p.1 + r, p.2 + s)).1 % 2
  omega

/-- Reformulation of `sigmaZero x p` in terms of `arabicBit` over `z2Box 1`. -/
theorem sigmaZero_eq_sum_arabicBit (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero x p = ∑ u ∈ z2Box 1, arabicBit (x (p + u)) :=
  sigmaZero_eq_sum_z2Box x p

/-- Reformulation of `sigmaOne x p` in terms of `englishBit` over `z2Box 1`. -/
theorem sigmaOne_eq_sum_englishBit (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne x p = ∑ u ∈ z2Box 1, englishBit (x (p + u)) := by
  rw [sigmaOne_eq_sum_z2Box]
  exact Finset.sum_congr rfl fun u _ ↦ (englishBit_eq_mod (x (p + u))).symm

/-- The unit Moore neighborhood `z2Box 1 = [-1, 1] × [-1, 1]` has cardinality `9`. -/
@[simp]
theorem card_z2Box_one : (z2Box 1).card = 9 := by
  rw [z2Box_def, Finset.card_product, Nat.cast_one, Int.card_Icc]
  rfl

private lemma card_z2Box_one_erase_zero : ((z2Box 1).erase 0).card = 8 := by
  rw [Finset.card_erase_of_mem (zero_mem_z2Box 1), card_z2Box_one]

/-- Every Moore neighborhood sum `sigmaZero x p` is at most `9`. -/
theorem sigmaZero_le_nine (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) : sigmaZero x p ≤ 9 := by
  rw [sigmaZero_eq_sum_z2Box]
  exact (Finset.sum_le_card_nsmul (z2Box 1) _ 1 fun u _ ↦ by omega).trans (by simp)

/-- Every Moore neighborhood sum `sigmaOne x p` is at most `9`. -/
theorem sigmaOne_le_nine (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) : sigmaOne x p ≤ 9 := by
  rw [sigmaOne_eq_sum_z2Box]
  exact (Finset.sum_le_card_nsmul (z2Box 1) _ 1 fun u _ ↦ by omega).trans (by simp)

/-- When the center cell has high-order bit `(x p).1 / 2 = 0`, `sigmaZero x p` is at most `8`. -/
theorem sigmaZero_le_eight_of_div_two_eq_zero {x : (ℤ × ℤ) → Fin 4} {p : ℤ × ℤ}
    (h : (x p).1 / 2 = 0) : sigmaZero x p ≤ 8 := by
  rw [sigmaZero_eq_sum_z2Box, ← Finset.add_sum_erase _ _ (zero_mem_z2Box 1), add_zero, h, zero_add]
  exact (Finset.sum_le_card_nsmul ((z2Box 1).erase 0) _ 1 fun u _ ↦ by omega).trans
    (by rw [card_z2Box_one_erase_zero, smul_eq_mul, mul_one])

/-- When the center cell has low-order bit `(x p).1 % 2 = 0`, `sigmaOne x p` is at most `8`. -/
theorem sigmaOne_le_eight_of_mod_two_eq_zero {x : (ℤ × ℤ) → Fin 4} {p : ℤ × ℤ}
    (h : (x p).1 % 2 = 0) : sigmaOne x p ≤ 8 := by
  rw [sigmaOne_eq_sum_z2Box, ← Finset.add_sum_erase _ _ (zero_mem_z2Box 1), add_zero, h, zero_add]
  exact (Finset.sum_le_card_nsmul ((z2Box 1).erase 0) _ 1 fun u _ ↦ by omega).trans
    (by rw [card_z2Box_one_erase_zero, smul_eq_mul, mul_one])

@[simp, grind =]
theorem sigmaZero_shift (v : ℤ × ℤ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero (shift v x) p = sigmaZero x (v + p) := by
  simp only [sigmaZero_eq_sum_z2Box, shift_apply, add_assoc]

@[simp, grind =]
theorem sigmaOne_shift (v : ℤ × ℤ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne (shift v x) p = sigmaOne x (v + p) := by
  simp only [sigmaOne_eq_sum_z2Box, shift_apply, add_assoc]

/-! ### Pointwise step rule, local block rule, and global cellular automaton -/

/-- Pointwise state-transition function of the language-shift cellular automaton with thresholds
`Pz` and `Pe`, current state `cur : Fin 4`, and Moore neighborhood bit sums `s0` and `s1`. -/
def languageShiftStep (Pz Pe : ℕ) (cur : Fin 4) (s0 s1 : ℕ) : Fin 4 :=
  if cur = 0 then
    if s0 < Pz then (if s1 < Pe then 0 else 1) else (if s1 < Pe then 2 else 3)
  else if cur = 1 then
    if s0 < Pz then 1 else 3
  else if cur = 2 then
    if s1 < Pe then 2 else 3
  else
    3

/-- Definitional expansion of `languageShiftStep`. -/
theorem languageShiftStep_def (Pz Pe : ℕ) (cur : Fin 4) (s0 s1 : ℕ) :
    languageShiftStep Pz Pe cur s0 s1 =
      if cur = 0 then
        if s0 < Pz then (if s1 < Pe then 0 else 1) else (if s1 < Pe then 2 else 3)
      else if cur = 1 then
        if s0 < Pz then 1 else 3
      else if cur = 2 then
        if s1 < Pe then 2 else 3
      else
        3 :=
  rfl

@[simp, grind =]
theorem languageShiftStep_zero (Pz Pe s0 s1 : ℕ) :
    languageShiftStep Pz Pe 0 s0 s1 =
      if s0 < Pz then (if s1 < Pe then 0 else 1) else (if s1 < Pe then 2 else 3) :=
  rfl

@[simp, grind =]
theorem languageShiftStep_one (Pz Pe s0 s1 : ℕ) :
    languageShiftStep Pz Pe 1 s0 s1 = if s0 < Pz then 1 else 3 := rfl

@[simp, grind =]
theorem languageShiftStep_two (Pz Pe s0 s1 : ℕ) :
    languageShiftStep Pz Pe 2 s0 s1 = if s1 < Pe then 2 else 3 := rfl

@[simp, grind =]
theorem languageShiftStep_three (Pz Pe s0 s1 : ℕ) :
    languageShiftStep Pz Pe 3 s0 s1 = 3 := rfl

/-- Exact high-order bit formula for `languageShiftStep`: the Arabic bit is `1` if and only if it
was already `1` or `Pz ≤ s0`. -/
theorem div_two_languageShiftStep (Pz Pe : ℕ) (cur : Fin 4) (s0 s1 : ℕ) :
    (languageShiftStep Pz Pe cur s0 s1).1 / 2 = if cur.1 / 2 = 1 ∨ Pz ≤ s0 then 1 else 0 := by
  rw [languageShiftStep_def]
  fin_cases cur <;> split_ifs <;> simp_all <;> omega

/-- Exact low-order bit formula for `languageShiftStep`: the English bit is `1` if and only if it
was already `1` or `Pe ≤ s1`. -/
theorem mod_two_languageShiftStep (Pz Pe : ℕ) (cur : Fin 4) (s0 s1 : ℕ) :
    (languageShiftStep Pz Pe cur s0 s1).1 % 2 = if cur.1 % 2 = 1 ∨ Pe ≤ s1 then 1 else 0 := by
  rw [languageShiftStep_def]
  fin_cases cur <;> split_ifs <;> simp_all <;> omega

/-- Global two-dimensional language-shift cellular automaton `K : ((ℤ × ℤ) → Fin 4) →
((ℤ × ℤ) → Fin 4)` with threshold parameters `Pz` and `Pe`. -/
def languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) : (ℤ × ℤ) → Fin 4 :=
  fun p ↦ languageShiftStep Pz Pe (x p) (sigmaZero x p) (sigmaOne x p)

/-- Definitional expansion of `languageShiftCA`. -/
theorem languageShiftCA_def (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    languageShiftCA Pz Pe x =
      fun p ↦ languageShiftStep Pz Pe (x p) (sigmaZero x p) (sigmaOne x p) :=
  rfl

@[simp, grind =]
theorem languageShiftCA_apply (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    languageShiftCA Pz Pe x p = languageShiftStep Pz Pe (x p) (sigmaZero x p) (sigmaOne x p) :=
  rfl

/-- High-order bit characterization of `languageShiftCA Pz Pe x p`. -/
theorem div_two_languageShiftCA_apply (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (languageShiftCA Pz Pe x p).1 / 2 =
      if (x p).1 / 2 = 1 ∨ Pz ≤ sigmaZero x p then 1 else 0 :=
  div_two_languageShiftStep Pz Pe (x p) (sigmaZero x p) (sigmaOne x p)

/-- Low-order bit characterization of `languageShiftCA Pz Pe x p`. -/
theorem mod_two_languageShiftCA_apply (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (languageShiftCA Pz Pe x p).1 % 2 =
      if (x p).1 % 2 = 1 ∨ Pe ≤ sigmaOne x p then 1 else 0 :=
  mod_two_languageShiftStep Pz Pe (x p) (sigmaZero x p) (sigmaOne x p)

/-- Local sliding-block rule on the unit Moore box `z2Box 1 → Fin 4` inducing `languageShiftCA`. -/
def languageShiftLocalRule (Pz Pe : ℕ) (w : z2Box 1 → Fin 4) : Fin 4 :=
  languageShiftStep Pz Pe (w ⟨0, zero_mem_z2Box 1⟩)
    (∑ u : z2Box 1, (w u).1 / 2)
    (∑ u : z2Box 1, (w u).1 % 2)

/-- Definitional expansion of `languageShiftLocalRule`. -/
theorem languageShiftLocalRule_def (Pz Pe : ℕ) (w : z2Box 1 → Fin 4) :
    languageShiftLocalRule Pz Pe w =
      languageShiftStep Pz Pe (w ⟨0, zero_mem_z2Box 1⟩)
        (∑ u : z2Box 1, (w u).1 / 2)
        (∑ u : z2Box 1, (w u).1 % 2) :=
  rfl

/-- The global map `languageShiftCA Pz Pe` coincides with the global sliding-block code on
`z2Box 1` defined by `languageShiftLocalRule Pz Pe`. -/
theorem languageShiftCA_eq_slidingBlockCode (Pz Pe : ℕ) :
    languageShiftCA Pz Pe = slidingBlockCode (z2Box 1) (languageShiftLocalRule Pz Pe) := by
  funext x p
  rw [languageShiftCA_apply, slidingBlockCode_apply, languageShiftLocalRule_def,
    sigmaZero_eq_sum_z2Box, sigmaOne_eq_sum_z2Box, add_zero,
    Finset.sum_coe_sort (z2Box 1) (fun u ↦ (x (p + u)).1 / 2),
    Finset.sum_coe_sort (z2Box 1) (fun u ↦ (x (p + u)).1 % 2)]

/-- The cellular automaton `languageShiftCA Pz Pe` is continuous with respect to the product
topology on `(ℤ × ℤ) → Fin 4`. -/
@[fun_prop]
theorem continuous_languageShiftCA (Pz Pe : ℕ) : Continuous (languageShiftCA Pz Pe) := by
  rw [languageShiftCA_eq_slidingBlockCode]
  exact continuous_slidingBlockCode_of_discrete (z2Box 1) (languageShiftLocalRule Pz Pe)

/-- The cellular automaton `languageShiftCA Pz Pe` commutes with every translation `shift v` on
`ℤ × ℤ`. -/
theorem languageShiftCA_shift (Pz Pe : ℕ) (v : ℤ × ℤ) (x : (ℤ × ℤ) → Fin 4) :
    languageShiftCA Pz Pe (shift v x) = shift v (languageShiftCA Pz Pe x) := by
  rw [languageShiftCA_eq_slidingBlockCode, slidingBlockCode_shift]

/-- Every iterate `(languageShiftCA Pz Pe)^[n]` commutes with every translation `shift v`. -/
theorem languageShiftCA_iterate_shift (Pz Pe n : ℕ) (v : ℤ × ℤ) (x : (ℤ × ℤ) → Fin 4) :
    (languageShiftCA Pz Pe)^[n] (shift v x) = shift v ((languageShiftCA Pz Pe)^[n] x) :=
  Function.Commute.iterate_left (fun y ↦ languageShiftCA_shift Pz Pe v y) n x

/-! ### Symmetries, monotonicity, and constant configurations -/

/-- Coordinate-transpose involution `(i, j) ↦ (j, i)` on `ℤ × ℤ` configurations. -/
def transposeZ2Config {A : Type*} (x : (ℤ × ℤ) → A) : (ℤ × ℤ) → A :=
  fun p ↦ x (p.2, p.1)

/-- Definitional expansion of `transposeZ2Config`. -/
theorem transposeZ2Config_def {A : Type*} (x : (ℤ × ℤ) → A) :
    transposeZ2Config x = fun p ↦ x (p.2, p.1) := rfl

@[simp, grind =]
theorem transposeZ2Config_apply {A : Type*} (x : (ℤ × ℤ) → A) (p : ℤ × ℤ) :
    transposeZ2Config x p = x (p.2, p.1) := rfl

@[simp, grind =]
theorem transposeZ2Config_transposeZ2Config {A : Type*} (x : (ℤ × ℤ) → A) :
    transposeZ2Config (transposeZ2Config x) = x := rfl

@[simp, grind =]
theorem sigmaZero_transposeZ2Config (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero (transposeZ2Config x) p = sigmaZero x (p.2, p.1) := by
  rw [sigmaZero_def, sigmaZero_def, Finset.sum_comm]
  rfl

@[simp, grind =]
theorem sigmaOne_transposeZ2Config (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne (transposeZ2Config x) p = sigmaOne x (p.2, p.1) := by
  rw [sigmaOne_def, sigmaOne_def, Finset.sum_comm]
  rfl

/-- `languageShiftCA Pz Pe` commutes with coordinate transposition `transposeZ2Config`. -/
theorem languageShiftCA_transposeZ2Config (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    languageShiftCA Pz Pe (transposeZ2Config x) =
      transposeZ2Config (languageShiftCA Pz Pe x) := by
  ext p
  simp only [languageShiftCA_apply, transposeZ2Config_apply, sigmaZero_transposeZ2Config,
    sigmaOne_transposeZ2Config]

/-- Every iterate `(languageShiftCA Pz Pe)^[n]` commutes with `transposeZ2Config`. -/
theorem languageShiftCA_iterate_transposeZ2Config (Pz Pe n : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    (languageShiftCA Pz Pe)^[n] (transposeZ2Config x) =
      transposeZ2Config ((languageShiftCA Pz Pe)^[n] x) :=
  Function.Commute.iterate_left (languageShiftCA_transposeZ2Config Pz Pe) n x

/-- Involution on `Fin 4` exchanging the two binary bits (`0 ↦ 0`, `1 ↦ 2`, `2 ↦ 1`, `3 ↦ 3`). -/
def swapLangState (a : Fin 4) : Fin 4 :=
  ⟨a.1 / 2 + 2 * (a.1 % 2), by omega⟩

/-- Definitional expansion of `swapLangState`. -/
theorem swapLangState_def (a : Fin 4) :
    swapLangState a = ⟨a.1 / 2 + 2 * (a.1 % 2), by omega⟩ := rfl

@[simp, grind =]
theorem swapLangState_zero : swapLangState 0 = 0 := rfl

@[simp, grind =]
theorem swapLangState_one : swapLangState 1 = 2 := rfl

@[simp, grind =]
theorem swapLangState_two : swapLangState 2 = 1 := rfl

@[simp, grind =]
theorem swapLangState_three : swapLangState 3 = 3 := rfl

@[simp, grind =]
theorem swapLangState_swapLangState (a : Fin 4) : swapLangState (swapLangState a) = a := by
  fin_cases a <;> rfl

/-- High-order bit of `swapLangState a` equals the low-order bit `a.1 % 2`. -/
theorem div_two_swapLangState (a : Fin 4) : (swapLangState a).1 / 2 = a.1 % 2 := by
  fin_cases a <;> rfl

/-- Low-order bit of `swapLangState a` equals the high-order bit `a.1 / 2`. -/
theorem mod_two_swapLangState (a : Fin 4) : (swapLangState a).1 % 2 = a.1 / 2 := by
  fin_cases a <;> rfl

/-- Pointwise bit-swap involution on configurations `x : (ℤ × ℤ) → Fin 4`. -/
def swapLangConfig (x : (ℤ × ℤ) → Fin 4) : (ℤ × ℤ) → Fin 4 :=
  fun p ↦ swapLangState (x p)

/-- Definitional expansion of `swapLangConfig`. -/
theorem swapLangConfig_def (x : (ℤ × ℤ) → Fin 4) :
    swapLangConfig x = fun p ↦ swapLangState (x p) := rfl

@[simp, grind =]
theorem swapLangConfig_apply (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    swapLangConfig x p = swapLangState (x p) := rfl

@[simp, grind =]
theorem swapLangConfig_swapLangConfig (x : (ℤ × ℤ) → Fin 4) :
    swapLangConfig (swapLangConfig x) = x := by
  ext p
  simp

/-- `swapLangConfig` is an involution on `(ℤ × ℤ) → Fin 4`. -/
theorem involutive_swapLangConfig : Function.Involutive swapLangConfig :=
  swapLangConfig_swapLangConfig

@[simp, grind =]
theorem sigmaZero_swapLangConfig (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaZero (swapLangConfig x) p = sigmaOne x p := by
  simp only [sigmaZero_eq_sum_z2Box, sigmaOne_eq_sum_z2Box, swapLangConfig_apply,
    div_two_swapLangState]

@[simp, grind =]
theorem sigmaOne_swapLangConfig (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    sigmaOne (swapLangConfig x) p = sigmaZero x p := by
  simp only [sigmaOne_eq_sum_z2Box, sigmaZero_eq_sum_z2Box, swapLangConfig_apply,
    mod_two_swapLangState]

/-- `swapLangState` intertwines `languageShiftStep Pz Pe` with `languageShiftStep Pe Pz` and
exchanges the neighborhood bit counts `s0` and `s1`. -/
theorem swapLangState_languageShiftStep (Pz Pe : ℕ) (cur : Fin 4) (s0 s1 : ℕ) :
    swapLangState (languageShiftStep Pz Pe cur s0 s1) =
      languageShiftStep Pe Pz (swapLangState cur) s1 s0 := by
  apply ext_div_two_mod_two
  · rw [div_two_swapLangState, mod_two_languageShiftStep, div_two_languageShiftStep,
      div_two_swapLangState]
  · rw [mod_two_swapLangState, div_two_languageShiftStep, mod_two_languageShiftStep,
      mod_two_swapLangState]

/-- Bit-swap duality: applying `swapLangConfig` conjugates `languageShiftCA Pz Pe` to
`languageShiftCA Pe Pz`. -/
theorem swapLangConfig_languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    swapLangConfig (languageShiftCA Pz Pe x) = languageShiftCA Pe Pz (swapLangConfig x) := by
  ext p
  simp only [swapLangConfig_apply, languageShiftCA_apply, swapLangState_languageShiftStep,
    sigmaZero_swapLangConfig, sigmaOne_swapLangConfig]

/-- Iterated bit-swap duality for `(languageShiftCA Pz Pe)^[n]`. -/
theorem swapLangConfig_languageShiftCA_iterate (Pz Pe n : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    swapLangConfig ((languageShiftCA Pz Pe)^[n] x) =
      (languageShiftCA Pe Pz)^[n] (swapLangConfig x) :=
  Function.Semiconj.iterate_right (swapLangConfig_languageShiftCA Pz Pe) n x

/-- The high-order bit `(x p).1 / 2` is nondecreasing along one step of `languageShiftCA`. -/
theorem div_two_le_languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 / 2 ≤ (languageShiftCA Pz Pe x p).1 / 2 := by
  rw [div_two_languageShiftCA_apply]
  split_ifs with h <;> omega

/-- The low-order bit `(x p).1 % 2` is nondecreasing along one step of `languageShiftCA`. -/
theorem mod_two_le_languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 % 2 ≤ (languageShiftCA Pz Pe x p).1 % 2 := by
  rw [mod_two_languageShiftCA_apply]
  split_ifs with h <;> omega

/-- The numerical state `(x p).1` is nondecreasing along one step of `languageShiftCA`. -/
theorem val_le_languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 ≤ (languageShiftCA Pz Pe x p).1 := by
  have hdiv := div_two_le_languageShiftCA Pz Pe x p
  have hmod := mod_two_le_languageShiftCA Pz Pe x p
  omega

/-- The high-order bit `(x p).1 / 2` is nondecreasing along all iterates of `languageShiftCA`. -/
theorem div_two_le_languageShiftCA_iterate (Pz Pe n : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 / 2 ≤ ((languageShiftCA Pz Pe)^[n] x p).1 / 2 := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (div_two_le_languageShiftCA Pz Pe x p).trans (ih (languageShiftCA Pz Pe x))

/-- The low-order bit `(x p).1 % 2` is nondecreasing along all iterates of `languageShiftCA`. -/
theorem mod_two_le_languageShiftCA_iterate (Pz Pe n : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 % 2 ≤ ((languageShiftCA Pz Pe)^[n] x p).1 % 2 := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (mod_two_le_languageShiftCA Pz Pe x p).trans (ih (languageShiftCA Pz Pe x))

/-- The numerical state `(x p).1` is nondecreasing along all iterates of `languageShiftCA`. -/
theorem val_le_languageShiftCA_iterate (Pz Pe n : ℕ) (x : (ℤ × ℤ) → Fin 4) (p : ℤ × ℤ) :
    (x p).1 ≤ ((languageShiftCA Pz Pe)^[n] x p).1 := by
  have hdiv := div_two_le_languageShiftCA_iterate Pz Pe n x p
  have hmod := mod_two_le_languageShiftCA_iterate Pz Pe n x p
  omega

/-- Pointwise bitwise partial order on configurations `(ℤ × ℤ) → Fin 4`: `LangBitwiseLe x y` holds
when both binary bits of `x p` are at most the corresponding bits of `y p` at every `p : ℤ × ℤ`. -/
def LangBitwiseLe (x y : (ℤ × ℤ) → Fin 4) : Prop :=
  ∀ p, (x p).1 / 2 ≤ (y p).1 / 2 ∧ (x p).1 % 2 ≤ (y p).1 % 2

/-- Definitional expansion of `LangBitwiseLe`. -/
theorem langBitwiseLe_def (x y : (ℤ × ℤ) → Fin 4) :
    LangBitwiseLe x y = ∀ p, (x p).1 / 2 ≤ (y p).1 / 2 ∧ (x p).1 % 2 ≤ (y p).1 % 2 := rfl

@[simp, grind =]
theorem langBitwiseLe_iff {x y : (ℤ × ℤ) → Fin 4} :
    LangBitwiseLe x y ↔ ∀ p, (x p).1 / 2 ≤ (y p).1 / 2 ∧ (x p).1 % 2 ≤ (y p).1 % 2 :=
  Iff.rfl

/-- Reflexivity of `LangBitwiseLe`. -/
theorem LangBitwiseLe.refl (x : (ℤ × ℤ) → Fin 4) : LangBitwiseLe x x :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Transitivity of `LangBitwiseLe`. -/
theorem LangBitwiseLe.trans {x y z : (ℤ × ℤ) → Fin 4} (hxy : LangBitwiseLe x y)
    (hyz : LangBitwiseLe y z) : LangBitwiseLe x z :=
  fun p ↦ ⟨(hxy p).1.trans (hyz p).1, (hxy p).2.trans (hyz p).2⟩

/-- Antisymmetry of `LangBitwiseLe`. -/
theorem LangBitwiseLe.antisymm {x y : (ℤ × ℤ) → Fin 4} (hxy : LangBitwiseLe x y)
    (hyx : LangBitwiseLe y x) : x = y := by
  ext p
  have h1 := le_antisymm (hxy p).1 (hyx p).1
  have h2 := le_antisymm (hxy p).2 (hyx p).2
  omega

/-- `sigmaZero` is monotone with respect to `LangBitwiseLe`. -/
theorem LangBitwiseLe.sigmaZero_le {x y : (ℤ × ℤ) → Fin 4} (h : LangBitwiseLe x y)
    (p : ℤ × ℤ) : sigmaZero x p ≤ sigmaZero y p := by
  rw [sigmaZero_eq_sum_z2Box, sigmaZero_eq_sum_z2Box]
  exact Finset.sum_le_sum fun u _ ↦ (h (p + u)).1

/-- `sigmaOne` is monotone with respect to `LangBitwiseLe`. -/
theorem LangBitwiseLe.sigmaOne_le {x y : (ℤ × ℤ) → Fin 4} (h : LangBitwiseLe x y)
    (p : ℤ × ℤ) : sigmaOne x p ≤ sigmaOne y p := by
  rw [sigmaOne_eq_sum_z2Box, sigmaOne_eq_sum_z2Box]
  exact Finset.sum_le_sum fun u _ ↦ (h (p + u)).2

/-- Joint monotonicity of `languageShiftCA` in configurations (`LangBitwiseLe x y`) and
anti-monotonicity in pressure thresholds (`Pz' ≤ Pz`, `Pe' ≤ Pe`). -/
theorem LangBitwiseLe.languageShiftCA_of_le {Pz Pz' Pe Pe' : ℕ} {x y : (ℤ × ℤ) → Fin 4}
    (hPz : Pz' ≤ Pz) (hPe : Pe' ≤ Pe) (hxy : LangBitwiseLe x y) :
    LangBitwiseLe (languageShiftCA Pz Pe x) (languageShiftCA Pz' Pe' y) := by
  intro p
  obtain ⟨hdiv_xy, hmod_xy⟩ := hxy p
  have hs0 := hxy.sigmaZero_le p
  have hs1 := hxy.sigmaOne_le p
  refine ⟨?_, ?_⟩
  · rw [div_two_languageShiftCA_apply, div_two_languageShiftCA_apply]
    split_ifs <;> omega
  · rw [mod_two_languageShiftCA_apply, mod_two_languageShiftCA_apply]
    split_ifs <;> omega

/-- Parameter anti-monotonicity of `languageShiftCA`: smaller threshold parameters `Pz' ≤ Pz` and
`Pe' ≤ Pe` produce bitwise larger or equal next-step configurations. -/
theorem langBitwiseLe_languageShiftCA_of_le {Pz Pz' Pe Pe' : ℕ} (hPz : Pz' ≤ Pz) (hPe : Pe' ≤ Pe)
    (x : (ℤ × ℤ) → Fin 4) :
    LangBitwiseLe (languageShiftCA Pz Pe x) (languageShiftCA Pz' Pe' x) :=
  (LangBitwiseLe.refl x).languageShiftCA_of_le hPz hPe

/-- `languageShiftCA Pz Pe` preserves the bitwise partial order `LangBitwiseLe`. -/
theorem LangBitwiseLe.languageShiftCA (Pz Pe : ℕ) {x y : (ℤ × ℤ) → Fin 4}
    (h : LangBitwiseLe x y) :
    LangBitwiseLe (languageShiftCA Pz Pe x) (languageShiftCA Pz Pe y) :=
  h.languageShiftCA_of_le le_rfl le_rfl

/-- Every iterate `(languageShiftCA Pz Pe)^[n]` preserves `LangBitwiseLe`. -/
theorem LangBitwiseLe.languageShiftCA_iterate (Pz Pe n : ℕ) {x y : (ℤ × ℤ) → Fin 4}
    (h : LangBitwiseLe x y) :
    LangBitwiseLe ((arxiv_2304_01229.languageShiftCA Pz Pe)^[n] x)
      ((arxiv_2304_01229.languageShiftCA Pz Pe)^[n] y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.languageShiftCA Pz Pe)

/-- State `3` is absorbing at any coordinate `p` under one step of `languageShiftCA Pz Pe`. -/
theorem languageShiftCA_apply_of_eq_three (Pz Pe : ℕ) {x : (ℤ × ℤ) → Fin 4} {p : ℤ × ℤ}
    (h : x p = 3) : languageShiftCA Pz Pe x p = 3 := by
  rw [languageShiftCA_apply, h, languageShiftStep_three]

/-- State `3` is absorbing at any coordinate `p` under all iterates of `languageShiftCA Pz Pe`. -/
theorem languageShiftCA_iterate_apply_of_eq_three (Pz Pe n : ℕ) {x : (ℤ × ℤ) → Fin 4}
    {p : ℤ × ℤ} (h : x p = 3) : (languageShiftCA Pz Pe)^[n] x p = 3 := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (languageShiftCA_apply_of_eq_three Pz Pe h)

/-- The spatially constant configuration equal to `0` everywhere on `ℤ × ℤ`. -/
def allZeroConfig : (ℤ × ℤ) → Fin 4 :=
  fun _ ↦ 0

/-- Definitional expansion of `allZeroConfig`. -/
theorem allZeroConfig_def : allZeroConfig = fun _ ↦ (0 : Fin 4) := rfl

@[simp, grind =]
theorem allZeroConfig_apply (p : ℤ × ℤ) : allZeroConfig p = 0 := rfl

/-- The spatially constant configuration `3^(ℤ × ℤ)` equal to `3` everywhere on `ℤ × ℤ`. -/
def allThreeConfig : (ℤ × ℤ) → Fin 4 :=
  fun _ ↦ 3

/-- Definitional expansion of `allThreeConfig`. -/
theorem allThreeConfig_def : allThreeConfig = fun _ ↦ (3 : Fin 4) := rfl

@[simp, grind =]
theorem allThreeConfig_apply (p : ℤ × ℤ) : allThreeConfig p = 3 := rfl

/-- `allThreeConfig` is fixed by `languageShiftCA Pz Pe` for all threshold parameters `Pz, Pe`. -/
theorem isFixedPt_allThreeConfig (Pz Pe : ℕ) :
    Function.IsFixedPt (languageShiftCA Pz Pe) allThreeConfig :=
  funext fun p ↦ languageShiftCA_apply_of_eq_three Pz Pe (allThreeConfig_apply p)

/-! ### Periodic, spatially periodic, and strictly temporally periodic points -/

/-- A point `x : X` has minimal period `p` under `F : X → X` when `0 < p`, `F^[p] x = x`, and
`F^[i] x ≠ x` for every `0 < i < p`. -/
def IsPeriodicOfPeriod {X : Type*} (F : X → X) (p : ℕ) (x : X) : Prop :=
  0 < p ∧ F^[p] x = x ∧ ∀ i : ℕ, 0 < i → i < p → F^[i] x ≠ x

/-- Definitional expansion of `IsPeriodicOfPeriod`. -/
theorem isPeriodicOfPeriod_def {X : Type*} (F : X → X) (p : ℕ) (x : X) :
    IsPeriodicOfPeriod F p x =
      (0 < p ∧ F^[p] x = x ∧ ∀ i : ℕ, 0 < i → i < p → F^[i] x ≠ x) :=
  rfl

@[simp, grind =]
theorem isPeriodicOfPeriod_iff {X : Type*} {F : X → X} {p : ℕ} {x : X} :
    IsPeriodicOfPeriod F p x ↔
      0 < p ∧ F^[p] x = x ∧ ∀ i : ℕ, 0 < i → i < p → F^[i] x ≠ x :=
  Iff.rfl

/-- Every point of minimal period `p` is a periodic point of period `p`. -/
theorem IsPeriodicOfPeriod.isPeriodicPt {X : Type*} {F : X → X} {p : ℕ} {x : X}
    (h : IsPeriodicOfPeriod F p x) : Function.IsPeriodicPt F p x :=
  h.2.1

/-- A point `x : X` is strictly periodic under `F : X → X` if it has minimal period `p ≥ 2` (that
is, it is periodic of positive period and is not a fixed point). -/
def IsStrictlyPeriodic {X : Type*} (F : X → X) (x : X) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ IsPeriodicOfPeriod F p x

/-- Definitional expansion of `IsStrictlyPeriodic`. -/
theorem isStrictlyPeriodic_def {X : Type*} (F : X → X) (x : X) :
    IsStrictlyPeriodic F x = ∃ p : ℕ, 2 ≤ p ∧ IsPeriodicOfPeriod F p x := rfl

/-- Characterization of `IsStrictlyPeriodic F x` without minimal-period selection: `x` has some
positive period `p` with `F^[p] x = x` and `F x ≠ x`. -/
@[simp, grind =]
theorem isStrictlyPeriodic_iff {X : Type*} {F : X → X} {x : X} :
    IsStrictlyPeriodic F x ↔ ∃ p : ℕ, 0 < p ∧ F^[p] x = x ∧ F x ≠ x := by
  rw [isStrictlyPeriodic_def]
  refine ⟨fun ⟨p, hp2, hp0, hfp, hmin⟩ ↦ ⟨p, hp0, hfp, hmin 1 zero_lt_one (by omega)⟩, ?_⟩
  rintro ⟨p, hp0, hfp, hfx⟩
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ F^[n] x = x := ⟨p, hp0, hfp⟩
  obtain ⟨hq0, hfq⟩ := Nat.find_spec hex
  have hq_ne_one : Nat.find hex ≠ 1 := fun h1 ↦ hfx (by rwa [h1, Function.iterate_one] at hfq)
  exact ⟨Nat.find hex, by omega, hq0, hfq, fun i hi0 hiq hfi ↦ Nat.find_min hex hiq ⟨hi0, hfi⟩⟩

/-- A point `x : X` is ultimately periodic under `F : X → X` if some forward iterate `F^[m] x` has
a positive minimal period `p`. -/
def IsUltimatelyPeriodic {X : Type*} (F : X → X) (x : X) : Prop :=
  ∃ m p : ℕ, IsPeriodicOfPeriod F p (F^[m] x)

/-- Definitional expansion of `IsUltimatelyPeriodic`. -/
theorem isUltimatelyPeriodic_def {X : Type*} (F : X → X) (x : X) :
    IsUltimatelyPeriodic F x = ∃ m p : ℕ, IsPeriodicOfPeriod F p (F^[m] x) := rfl

@[simp, grind =]
theorem isUltimatelyPeriodic_iff {X : Type*} {F : X → X} {x : X} :
    IsUltimatelyPeriodic F x ↔ ∃ m p : ℕ, IsPeriodicOfPeriod F p (F^[m] x) := Iff.rfl

/-- A two-dimensional configuration `x : (ℤ × ℤ) → A` is spatially periodic if it is invariant
under some nonzero translation `shift v`. -/
def IsSpatiallyPeriodic {A : Type*} (x : (ℤ × ℤ) → A) : Prop :=
  ∃ v : ℤ × ℤ, v ≠ 0 ∧ shift v x = x

/-- Definitional expansion of `IsSpatiallyPeriodic`. -/
theorem isSpatiallyPeriodic_def {A : Type*} (x : (ℤ × ℤ) → A) :
    IsSpatiallyPeriodic x = ∃ v : ℤ × ℤ, v ≠ 0 ∧ shift v x = x := rfl

@[simp, grind =]
theorem isSpatiallyPeriodic_iff {A : Type*} {x : (ℤ × ℤ) → A} :
    IsSpatiallyPeriodic x ↔ ∃ v : ℤ × ℤ, v ≠ 0 ∧ shift v x = x := Iff.rfl

/-- A configuration `x : (ℤ × ℤ) → A` is strictly temporally periodic under `F` if it has some
positive minimal period under `F` without being spatially periodic under `shift`. -/
def IsStrictlyTemporallyPeriodic {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A))
    (x : (ℤ × ℤ) → A) : Prop :=
  (∃ p : ℕ, IsPeriodicOfPeriod F p x) ∧ ¬ IsSpatiallyPeriodic x

/-- Definitional expansion of `IsStrictlyTemporallyPeriodic`. -/
theorem isStrictlyTemporallyPeriodic_def {A : Type*} (F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A))
    (x : (ℤ × ℤ) → A) :
    IsStrictlyTemporallyPeriodic F x =
      ((∃ p : ℕ, IsPeriodicOfPeriod F p x) ∧ ¬ IsSpatiallyPeriodic x) :=
  rfl

@[simp, grind =]
theorem isStrictlyTemporallyPeriodic_iff {A : Type*} {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)}
    {x : (ℤ × ℤ) → A} :
    IsStrictlyTemporallyPeriodic F x ↔
      (∃ p : ℕ, IsPeriodicOfPeriod F p x) ∧ ¬ IsSpatiallyPeriodic x :=
  Iff.rfl

/-- Characterization of `IsStrictlyTemporallyPeriodic F x` without minimal-period selection: `x`
satisfies `F^[p] x = x` for some `0 < p` and is not spatially periodic under `shift`. -/
theorem isStrictlyTemporallyPeriodic_iff_exists_pos {A : Type*}
    {F : ((ℤ × ℤ) → A) → ((ℤ × ℤ) → A)} {x : (ℤ × ℤ) → A} :
    IsStrictlyTemporallyPeriodic F x ↔
      (∃ p : ℕ, 0 < p ∧ F^[p] x = x) ∧ ¬ IsSpatiallyPeriodic x := by
  rw [isStrictlyTemporallyPeriodic_iff]
  refine and_congr_left' ⟨fun ⟨p, hp0, hfp, _⟩ ↦ ⟨p, hp0, hfp⟩, fun hex ↦ ?_⟩
  classical
  obtain ⟨hq0, hfq⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, hq0, hfq, fun i hi0 hiq hfi ↦ Nat.find_min hex hiq ⟨hi0, hfi⟩⟩

/-! ### Dynamical properties: fixed points at `(9, 9)`, non-surjectivity, and periodicity -/

/-- At threshold parameters `(Pz, Pe) = (9, 9)`, `languageShiftCA 9 9` acts as the identity on all
configurations. -/
@[simp]
theorem languageShiftCA_nine_nine_apply (x : (ℤ × ℤ) → Fin 4) :
    languageShiftCA 9 9 x = x := by
  funext p
  apply ext_div_two_mod_two
  · rw [div_two_languageShiftCA_apply]
    rcases Nat.eq_zero_or_pos ((x p).1 / 2) with h0 | hpos
    · have hle := sigmaZero_le_eight_of_div_two_eq_zero h0
      split_ifs <;> omega
    · have h1 : (x p).1 / 2 = 1 := by omega
      simp [h1]
  · rw [mod_two_languageShiftCA_apply]
    rcases Nat.eq_zero_or_pos ((x p).1 % 2) with h0 | hpos
    · have hle := sigmaOne_le_eight_of_mod_two_eq_zero h0
      split_ifs <;> omega
    · have h1 : (x p).1 % 2 = 1 := by omega
      simp [h1]

/-- Every configuration `x : (ℤ × ℤ) → Fin 4` is a fixed point of `languageShiftCA 9 9`. -/
theorem isFixedPt_languageShiftCA_nine_nine (x : (ℤ × ℤ) → Fin 4) :
    Function.IsFixedPt (languageShiftCA 9 9) x :=
  languageShiftCA_nine_nine_apply x

/-- Configuration on `ℤ × ℤ` equal to `3` on the Chebyshev unit ring `max |i| |j| = 1` and `0`
everywhere else (including `(0, 0)`). -/
def ringThreeConfig : (ℤ × ℤ) → Fin 4 :=
  fun p ↦ if max p.1.natAbs p.2.natAbs = 1 then 3 else 0

/-- Definitional expansion of `ringThreeConfig`. -/
theorem ringThreeConfig_def :
    ringThreeConfig = fun p : ℤ × ℤ ↦ if max p.1.natAbs p.2.natAbs = 1 then (3 : Fin 4) else 0 :=
  rfl

@[simp, grind =]
theorem ringThreeConfig_apply (p : ℤ × ℤ) :
    ringThreeConfig p = if max p.1.natAbs p.2.natAbs = 1 then 3 else 0 := rfl

@[simp, grind =]
theorem swapLangConfig_ringThreeConfig : swapLangConfig ringThreeConfig = ringThreeConfig := by
  ext p
  simp only [swapLangConfig_apply, ringThreeConfig_apply]
  split_ifs <;> rfl

/-- Whenever `Pz ≤ 8`, the configuration `ringThreeConfig` has no preimage under
`languageShiftCA Pz Pe` for any value of `Pe : ℕ`. -/
theorem not_exists_languageShiftCA_eq_ringThreeConfig_of_lt_nine {Pz Pe : ℕ} (hPz : Pz ≤ 8) :
    ¬ ∃ x, languageShiftCA Pz Pe x = ringThreeConfig := by
  rintro ⟨x, hx⟩
  have hzero_cell : ∀ q : ℤ × ℤ, ringThreeConfig q = 0 →
      (x q).1 / 2 = 0 ∧ sigmaZero x q < Pz := fun q hq0 ↦ by
    have hstep0 : (languageShiftCA Pz Pe x q).1 / 2 = 0 := by rw [hx, hq0]; rfl
    rw [div_two_languageShiftCA_apply] at hstep0
    split_ifs at hstep0 with hcond
    exact ⟨by omega, by omega⟩
  obtain ⟨hx00, hsig00_lt⟩ := hzero_cell 0 (by simp)
  have hx_ext : ∀ q : ℤ × ℤ, q ∉ z2Box 1 → (x q).1 / 2 = 0 := fun q hq ↦ by
    rw [mem_z2Box_iff_max_natAbs] at hq
    have hne1 : max q.1.natAbs q.2.natAbs ≠ 1 := by omega
    exact (hzero_cell q (by simp [hne1])).1
  let R : Finset (ℤ × ℤ) := (z2Box 1).erase 0
  let S : Finset (ℤ × ℤ) := R.filter fun q ↦ (x q).1 / 2 = 1
  have hmem_S : ∀ q : ℤ × ℤ, (x q).1 / 2 = 1 → q ∈ S := fun q hq1 ↦ by
    have hq_ne : q ≠ 0 := fun h ↦ by rw [h, hx00] at hq1; omega
    have hq_box : q ∈ z2Box 1 := by by_contra hnot; have := hx_ext q hnot; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq_ne, hq_box⟩, hq1⟩
  have hbit_ite : ∀ w : ℤ × ℤ, (x w).1 / 2 = if w ∈ S then 1 else 0 := fun w ↦ by
    split_ifs with hw
    · exact (Finset.mem_filter.mp hw).2
    · have hw_ne : (x w).1 / 2 ≠ 1 := fun h1 ↦ hw (hmem_S w h1); omega
  have hS_sub_box : S ⊆ z2Box 1 :=
    (Finset.filter_subset _ R).trans (Finset.erase_subset 0 (z2Box 1))
  have hsig00_eq : sigmaZero x 0 = S.card := by
    rw [sigmaZero_eq_sum_z2Box]; simp_rw [zero_add, hbit_ite]
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hS_sub_box]
  have hS_card_lt : S.card < R.card := by rw [card_z2Box_one_erase_zero, ← hsig00_eq]; omega
  obtain ⟨q₀, hq₀R, hq₀S⟩ := Finset.not_subset.mp fun hsub ↦
    (not_le_of_gt hS_card_lt) (Finset.card_le_card hsub)
  obtain ⟨hq₀_ne, hq₀_box⟩ := Finset.mem_erase.mp hq₀R
  have hq₀_norm : max q₀.1.natAbs q₀.2.natAbs = 1 := by
    have hle1 := mem_z2Box_iff_max_natAbs.mp hq₀_box
    have hne0 : max q₀.1.natAbs q₀.2.natAbs ≠ 0 := fun h0 ↦
      hq₀_ne (Prod.ext (by change q₀.1 = 0; omega) (by change q₀.2 = 0; omega))
    omega
  have hq₀_div1 : (languageShiftCA Pz Pe x q₀).1 / 2 = 1 := by
    rw [hx, show ringThreeConfig q₀ = 3 by simp [hq₀_norm]]; rfl
  rw [div_two_languageShiftCA_apply] at hq₀_div1
  have hq₀_x0 : (x q₀).1 / 2 = 0 := by simp [hbit_ite, hq₀S]
  have hPz_le_q₀ : Pz ≤ sigmaZero x q₀ := by split_ifs at hq₀_div1 with hcond; omega
  let N : Finset (ℤ × ℤ) := (z2Box 1).map ⟨fun u ↦ q₀ + u, add_right_injective q₀⟩
  have hsig_q₀_le : sigmaZero x q₀ ≤ S.card := by
    have heq_map : sigmaZero x q₀ = ∑ w ∈ N, (x w).1 / 2 := by
      rw [sigmaZero_eq_sum_z2Box, Finset.sum_map]; rfl
    rw [heq_map]; simp_rw [hbit_ite]; rw [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_le_card fun w hw ↦ (Finset.mem_filter.mp hw).2
  omega

/-- For any threshold parameters `Pz, Pe ≤ 9` with `(Pz, Pe) ≠ (9, 9)`, the cellular automaton
`languageShiftCA Pz Pe` is not surjective. -/
theorem not_surjective_languageShiftCA {Pz Pe : ℕ} (hPz : Pz ≤ 9) (hPe : Pe ≤ 9)
    (hne : (Pz, Pe) ≠ (9, 9)) : ¬ Function.Surjective (languageShiftCA Pz Pe) := by
  intro hsurj
  rcases le_or_gt Pz 8 with hPz8 | hPz9
  · obtain ⟨x, hx⟩ := hsurj ringThreeConfig
    exact not_exists_languageShiftCA_eq_ringThreeConfig_of_lt_nine hPz8 ⟨x, hx⟩
  · have hPe8 : Pe ≤ 8 := by
      have : Pz = 9 := by omega
      subst this
      have : Pe ≠ 9 := fun h ↦ hne (by rw [h])
      omega
    obtain ⟨x, hx⟩ := hsurj ringThreeConfig
    have hswap : languageShiftCA Pe Pz (swapLangConfig x) = ringThreeConfig := by
      rw [← swapLangConfig_languageShiftCA, hx, swapLangConfig_ringThreeConfig]
    exact not_exists_languageShiftCA_eq_ringThreeConfig_of_lt_nine hPe8 ⟨swapLangConfig x, hswap⟩

/-- On the parameter range `Pz ≤ 9` and `Pe ≤ 9`, `languageShiftCA Pz Pe` is surjective if and only
if `Pz = 9 ∧ Pe = 9`. -/
theorem surjective_languageShiftCA_iff {Pz Pe : ℕ} (hPz : Pz ≤ 9) (hPe : Pe ≤ 9) :
    Function.Surjective (languageShiftCA Pz Pe) ↔ Pz = 9 ∧ Pe = 9 := by
  refine ⟨fun hsurj ↦ ?_, ?_⟩
  · by_contra hnot
    exact not_surjective_languageShiftCA hPz hPe (fun h ↦ hnot ⟨Prod.mk.inj h |>.1,
      Prod.mk.inj h |>.2⟩) hsurj
  · rintro ⟨rfl, rfl⟩ y
    exact ⟨y, languageShiftCA_nine_nine_apply y⟩

/-- Every periodic point of `languageShiftCA Pz Pe` of positive period `p > 0` is a fixed point. -/
theorem isFixedPt_of_isPeriodicPt_languageShiftCA {Pz Pe p : ℕ} {x : (ℤ × ℤ) → Fin 4}
    (hp : 0 < p) (hx : Function.IsPeriodicPt (languageShiftCA Pz Pe) p x) :
    Function.IsFixedPt (languageShiftCA Pz Pe) x := by
  ext q
  have hle1 : (x q).1 ≤ (languageShiftCA Pz Pe x q).1 :=
    val_le_languageShiftCA Pz Pe x q
  have hle2 : (languageShiftCA Pz Pe x q).1 ≤ (x q).1 := by
    have hit := val_le_languageShiftCA_iterate Pz Pe (p - 1) (languageShiftCA Pz Pe x) q
    have hp_eq : (p - 1).succ = p := by omega
    rw [← Function.iterate_succ_apply, hp_eq, hx.eq] at hit
    exact hit
  exact le_antisymm hle2 hle1

/-- No configuration `x : (ℤ × ℤ) → Fin 4` is strictly periodic under `languageShiftCA Pz Pe`. -/
theorem not_isStrictlyPeriodic_languageShiftCA (Pz Pe : ℕ) (x : (ℤ × ℤ) → Fin 4) :
    ¬ IsStrictlyPeriodic (languageShiftCA Pz Pe) x := by
  rw [isStrictlyPeriodic_iff]
  rintro ⟨p, hp0, hfp, hfx⟩
  exact hfx (isFixedPt_of_isPeriodicPt_languageShiftCA hp0 hfp)

/-- For all parameters `Pz ≤ 9` and `Pe ≤ 9`, `languageShiftCA Pz Pe` admits no strictly periodic
point. -/
theorem not_exists_isStrictlyPeriodic_languageShiftCA {Pz Pe : ℕ} (hPz : Pz ≤ 9) (hPe : Pe ≤ 9) :
    ¬ ∃ x : (ℤ × ℤ) → Fin 4, IsStrictlyPeriodic (languageShiftCA Pz Pe) x := by
  rintro ⟨x, hx⟩
  rw [isStrictlyPeriodic_iff] at hx
  obtain ⟨p, hp0, hfp, hfx⟩ := hx
  have hstep : LangBitwiseLe x (languageShiftCA Pz Pe x) := by
    simpa only [languageShiftCA_nine_nine_apply] using
      langBitwiseLe_languageShiftCA_of_le hPz hPe x
  have hret : LangBitwiseLe (languageShiftCA Pz Pe x) x := by
    have hit : LangBitwiseLe (languageShiftCA Pz Pe x)
        ((languageShiftCA Pz Pe)^[p - 1] (languageShiftCA Pz Pe x)) := by
      clear hfp hfx
      induction p - 1 with
      | zero => exact LangBitwiseLe.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (by
          simpa only [languageShiftCA_nine_nine_apply] using
            langBitwiseLe_languageShiftCA_of_le hPz hPe _)
    have hp_eq : (p - 1).succ = p := by omega
    rwa [← Function.iterate_succ_apply, hp_eq, hfp] at hit
  exact hfx (hret.antisymm hstep)

/-- No configuration `x : (ℤ × ℤ) → Fin 4` is both strictly periodic (minimal period `p ≥ 2`)
under `languageShiftCA Pz Pe` and spatially non-periodic. -/
theorem not_isStrictlyPeriodic_and_not_isSpatiallyPeriodic_languageShiftCA (Pz Pe : ℕ)
    (x : (ℤ × ℤ) → Fin 4) :
    ¬ (IsStrictlyPeriodic (languageShiftCA Pz Pe) x ∧ ¬ IsSpatiallyPeriodic x) :=
  fun h ↦ not_isStrictlyPeriodic_languageShiftCA Pz Pe x h.1

/-- Because every periodic point of `languageShiftCA Pz Pe` of positive period is a fixed point,
`IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) x` holds if and only if `x` is a fixed point
of `languageShiftCA Pz Pe` that is not spatially periodic. -/
theorem isStrictlyTemporallyPeriodic_languageShiftCA_iff {Pz Pe : ℕ} {x : (ℤ × ℤ) → Fin 4} :
    IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) x ↔
      Function.IsFixedPt (languageShiftCA Pz Pe) x ∧ ¬ IsSpatiallyPeriodic x := by
  rw [isStrictlyTemporallyPeriodic_iff]
  refine and_congr_left' ⟨fun ⟨p, hp0, hfp, _⟩ ↦
    isFixedPt_of_isPeriodicPt_languageShiftCA hp0 hfp, fun hx ↦ ?_⟩
  exact ⟨1, zero_lt_one, by simpa using hx.eq, fun i hi0 hi1 ↦ by omega⟩

/-! ### Sharp fixed-point and strict temporal periodicity classifications -/

/-- At `(Pz, Pe) = (0, 0)`, one step of `languageShiftCA 0 0` sends every configuration to
`allThreeConfig`. -/
@[simp]
theorem languageShiftCA_zero_zero_apply (x : (ℤ × ℤ) → Fin 4) :
    languageShiftCA 0 0 x = allThreeConfig := by
  funext p
  apply ext_div_two_mod_two
  · rw [div_two_languageShiftCA_apply]
    simp
  · rw [mod_two_languageShiftCA_apply]
    simp

/-- At `(Pz, Pe) = (0, 0)`, `allThreeConfig` is the unique fixed point of `languageShiftCA 0 0`. -/
theorem fixedPoints_languageShiftCA_zero_zero :
    Function.fixedPoints (languageShiftCA 0 0) = {allThreeConfig} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, languageShiftCA_zero_zero_apply,
    Set.mem_singleton_iff]
  exact eq_comm

private lemma int_prop_of_step {P : ℤ → Prop} {a : ℤ}
    (hstep : ∀ k : ℤ, P k → P (k + 1) ∧ P (k - 1)) (ha : P a) (b : ℤ) : P b := by
  have hpos : ∀ n : ℕ, P (a + n) := fun n ↦ by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; exact (hstep (a + n) ih).1
  have hneg : ∀ n : ℕ, P (a - n) := fun n ↦ by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]; exact (hstep (a - n) ih).2
  rcases le_or_gt a b with hle | hgt
  · rw [show b = a + (b - a).natAbs by omega]; exact hpos (b - a).natAbs
  · rw [show b = a - (a - b).natAbs by omega]; exact hneg (a - b).natAbs

private lemma z2_bit_const_of_spread {b : (ℤ × ℤ) → ℕ} (hle : ∀ p, b p ≤ 1)
    (hspread : ∀ p, b p = 1 → ∀ u ∈ z2Box 1, b (p + u) = 1) (p : ℤ × ℤ) :
    b p = b (0, 0) := by
  have hall_of_one : ∀ q, b q = 1 → ∀ r, b r = 1 := fun q hq r ↦ by
    have hrow : b (r.1, q.2) = 1 :=
      int_prop_of_step (P := fun k ↦ b (k, q.2) = 1)
        (fun k hk ↦
          ⟨by simpa [Prod.mk_add_mk] using hspread (k, q.2) hk (1, 0) (by simp),
           by simpa [Prod.mk_add_mk, sub_eq_add_neg] using hspread (k, q.2) hk (-1, 0) (by simp)⟩)
        hq r.1
    exact int_prop_of_step (P := fun k ↦ b (r.1, k) = 1)
      (fun k hk ↦
        ⟨by simpa [Prod.mk_add_mk] using hspread (r.1, k) hk (0, 1) (by simp),
         by simpa [Prod.mk_add_mk, sub_eq_add_neg] using hspread (r.1, k) hk (0, -1) (by simp)⟩)
      hrow r.2
  rcases Nat.eq_zero_or_pos (b (0, 0)) with h0 | hpos
  · rw [h0]; by_contra hp_ne
    have hp1 : b p = 1 := by have := hle p; omega
    have := hall_of_one p hp1 (0, 0); omega
  · have h01 : b (0, 0) = 1 := by have := hle (0, 0); omega
    rw [h01, hall_of_one (0, 0) h01 p]

private lemma div_two_const_of_isFixedPt_of_le_one {Pz Pe : ℕ} (hPz : Pz ≤ 1)
    {x : (ℤ × ℤ) → Fin 4} (hx : Function.IsFixedPt (languageShiftCA Pz Pe) x) (p : ℤ × ℤ) :
    (x p).1 / 2 = (x (0, 0)).1 / 2 := by
  refine z2_bit_const_of_spread (b := fun q ↦ (x q).1 / 2) (fun q ↦ by omega)
    (fun q hq u hu ↦ ?_) p
  have hneg_u : -u ∈ z2Box 1 := by
    rw [mem_z2Box_iff] at hu ⊢
    simpa using hu
  have hle_sum : 1 ≤ sigmaZero x (q + u) := by
    rw [sigmaZero_eq_sum_z2Box]
    have hterm : 1 ≤ (x ((q + u) + (-u))).1 / 2 := by simp [hq]
    exact hterm.trans (Finset.single_le_sum
      (f := fun v ↦ (x ((q + u) + v)).1 / 2) (fun _ _ ↦ Nat.zero_le _) hneg_u)
  have hstep : (languageShiftCA Pz Pe x (q + u)).1 / 2 = 1 := by
    rw [div_two_languageShiftCA_apply]
    have hcond : Pz ≤ sigmaZero x (q + u) := hPz.trans hle_sum
    simp [hcond]
  rwa [hx.eq] at hstep

private lemma eq_apply_zero_of_isFixedPt_of_le_one {Pz Pe : ℕ} (hPz : Pz ≤ 1) (hPe : Pe ≤ 1)
    {x : (ℤ × ℤ) → Fin 4} (hx : Function.IsFixedPt (languageShiftCA Pz Pe) x) (p : ℤ × ℤ) :
    x p = x (0, 0) := by
  have hswap_fix : Function.IsFixedPt (languageShiftCA Pe Pz) (swapLangConfig x) := by
    rw [Function.IsFixedPt, ← swapLangConfig_languageShiftCA, hx.eq]
  apply ext_div_two_mod_two
  · exact div_two_const_of_isFixedPt_of_le_one hPz hx p
  · simpa only [swapLangConfig_apply, div_two_swapLangState] using
      div_two_const_of_isFixedPt_of_le_one hPe hswap_fix p

/-- Whenever `Pz ≤ 1` and `Pe ≤ 1`, `languageShiftCA Pz Pe` has only finitely many fixed points
(every fixed point is spatially constant, so there are at most `4` fixed points). -/
theorem finite_fixedPoints_languageShiftCA_of_le_one {Pz Pe : ℕ} (hPz : Pz ≤ 1) (hPe : Pe ≤ 1) :
    (Function.fixedPoints (languageShiftCA Pz Pe)).Finite :=
  (Set.finite_range (Function.const (ℤ × ℤ) : Fin 4 → (ℤ × ℤ) → Fin 4)).subset fun x hx ↦
    ⟨x (0, 0), funext fun p ↦ (eq_apply_zero_of_isFixedPt_of_le_one hPz hPe hx p).symm⟩

/-- Whenever `Pz ≤ 1` and `Pe ≤ 1`, no configuration `x : (ℤ × ℤ) → Fin 4` is strictly temporally
periodic under `languageShiftCA Pz Pe` (every fixed point is spatially constant and hence invariant
under `shift (1, 0)`). -/
theorem not_isStrictlyTemporallyPeriodic_languageShiftCA_of_le_one {Pz Pe : ℕ} (hPz : Pz ≤ 1)
    (hPe : Pe ≤ 1) (x : (ℤ × ℤ) → Fin 4) :
    ¬ IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) x := by
  rw [isStrictlyTemporallyPeriodic_languageShiftCA_iff]
  rintro ⟨hx, hnot_sp⟩
  refine hnot_sp ⟨(1, 0), by decide, funext fun p ↦ ?_⟩
  rw [shift_apply, eq_apply_zero_of_isFixedPt_of_le_one hPz hPe hx ((1, 0) + p),
    eq_apply_zero_of_isFixedPt_of_le_one hPz hPe hx p]

/-- Configuration on `ℤ × ℤ` equal to `3` at `((k : ℤ), 0)` and `1` at every other lattice site. -/
def singleThreeOneConfig (k : ℕ) : (ℤ × ℤ) → Fin 4 :=
  fun p ↦ if p = ((k : ℤ), 0) then 3 else 1

/-- Definitional expansion of `singleThreeOneConfig`. -/
theorem singleThreeOneConfig_def (k : ℕ) :
    singleThreeOneConfig k = fun p : ℤ × ℤ ↦ if p = ((k : ℤ), 0) then (3 : Fin 4) else 1 :=
  rfl

@[simp, grind =]
theorem singleThreeOneConfig_apply (k : ℕ) (p : ℤ × ℤ) :
    singleThreeOneConfig k p = if p = ((k : ℤ), 0) then 3 else 1 := rfl

/-- Whenever `2 ≤ Pz`, `singleThreeOneConfig k` is a fixed point of `languageShiftCA Pz Pe` for
every `Pe : ℕ` and `k : ℕ`. -/
theorem isFixedPt_singleThreeOneConfig_of_two_le {Pz Pe : ℕ} (hPz : 2 ≤ Pz) (k : ℕ) :
    Function.IsFixedPt (languageShiftCA Pz Pe) (singleThreeOneConfig k) := by
  funext p
  by_cases hp : p = ((k : ℤ), 0)
  · have h3 : singleThreeOneConfig k p = 3 := by simp [hp]
    rw [languageShiftCA_apply_of_eq_three Pz Pe h3, h3]
  · have h1 : singleThreeOneConfig k p = 1 := by simp [hp]
    have hsig_le : sigmaZero (singleThreeOneConfig k) p ≤ 1 := by
      rw [sigmaZero_eq_sum_z2Box]
      have hterm : ∀ u : ℤ × ℤ, (singleThreeOneConfig k (p + u)).1 / 2 =
          if u = ((k : ℤ), 0) - p then 1 else 0 := fun u ↦ by
        simp only [singleThreeOneConfig_apply, eq_sub_iff_add_eq']
        split_ifs <;> rfl
      simp_rw [hterm]; rw [Finset.sum_ite_eq']; split_ifs <;> omega
    have hlt : sigmaZero (singleThreeOneConfig k) p < Pz := lt_of_le_of_lt hsig_le hPz
    rw [languageShiftCA_apply, h1, languageShiftStep_one]
    simp [hlt]

/-- The single-site configuration `singleThreeOneConfig k` is not spatially periodic under
`shift`. -/
theorem not_isSpatiallyPeriodic_singleThreeOneConfig (k : ℕ) :
    ¬ IsSpatiallyPeriodic (singleThreeOneConfig k) := by
  rintro ⟨v, hv_ne, hv_eq⟩
  have hval := congrFun hv_eq ((k : ℤ), 0)
  have hne : v + ((k : ℤ), 0) ≠ ((k : ℤ), 0) := fun h ↦
    hv_ne (add_right_cancel (h.trans (zero_add _).symm))
  rw [shift_apply] at hval
  simp only [singleThreeOneConfig_apply, hne, ↓reduceIte] at hval
  revert hval
  decide

/-- Whenever `2 ≤ Pz`, `singleThreeOneConfig k` is strictly temporally periodic under
`languageShiftCA Pz Pe` for every `Pe : ℕ` and `k : ℕ`. -/
theorem isStrictlyTemporallyPeriodic_singleThreeOneConfig_of_two_le {Pz Pe : ℕ} (hPz : 2 ≤ Pz)
    (k : ℕ) :
    IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) (singleThreeOneConfig k) :=
  isStrictlyTemporallyPeriodic_languageShiftCA_iff.mpr
    ⟨isFixedPt_singleThreeOneConfig_of_two_le hPz k,
      not_isSpatiallyPeriodic_singleThreeOneConfig k⟩

/-- Sharp parameter classification of strictly temporally periodic points: `languageShiftCA Pz Pe`
admits a strictly temporally periodic configuration if and only if `2 ≤ Pz ∨ 2 ≤ Pe`. -/
theorem exists_isStrictlyTemporallyPeriodic_languageShiftCA_iff (Pz Pe : ℕ) :
    (∃ x : (ℤ × ℤ) → Fin 4, IsStrictlyTemporallyPeriodic (languageShiftCA Pz Pe) x) ↔
      2 ≤ Pz ∨ 2 ≤ Pe := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    exact not_isStrictlyTemporallyPeriodic_languageShiftCA_of_le_one (by omega) (by omega) x hx
  · rcases h with hPz | hPe
    · exact ⟨singleThreeOneConfig 0,
        isStrictlyTemporallyPeriodic_singleThreeOneConfig_of_two_le hPz 0⟩
    · refine ⟨swapLangConfig (singleThreeOneConfig 0),
        isStrictlyTemporallyPeriodic_languageShiftCA_iff.mpr ⟨?_, ?_⟩⟩
      · change languageShiftCA Pz Pe (swapLangConfig (singleThreeOneConfig 0)) = _
        rw [← swapLangConfig_languageShiftCA,
          (isFixedPt_singleThreeOneConfig_of_two_le (Pe := Pz) hPe 0).eq]
      · rintro ⟨v, hv_ne, hv_eq⟩
        refine not_isSpatiallyPeriodic_singleThreeOneConfig 0 ⟨v, hv_ne, ?_⟩
        have hv' : swapLangConfig (shift v (swapLangConfig (singleThreeOneConfig 0))) =
            swapLangConfig (swapLangConfig (singleThreeOneConfig 0)) :=
          congrArg swapLangConfig hv_eq
        simpa only [show swapLangConfig (shift v (swapLangConfig (singleThreeOneConfig 0))) =
          shift v (swapLangConfig (swapLangConfig (singleThreeOneConfig 0))) from rfl,
          swapLangConfig_swapLangConfig] using hv'

private lemma injective_singleThreeOneConfig : Function.Injective singleThreeOneConfig := by
  intro k₁ k₂ h
  have hk := congrFun h ((k₁ : ℤ), 0)
  simp only [singleThreeOneConfig_apply, ↓reduceIte, Prod.mk.injEq, and_true] at hk
  split_ifs at hk with heq
  · exact Nat.cast_injective heq
  · exfalso; revert hk; decide

/-- Whenever `2 ≤ Pz ∨ 2 ≤ Pe`, `languageShiftCA Pz Pe` admits infinitely many fixed points. -/
theorem infinite_fixedPoints_languageShiftCA_of_two_le {Pz Pe : ℕ} (h : 2 ≤ Pz ∨ 2 ≤ Pe) :
    (Function.fixedPoints (languageShiftCA Pz Pe)).Infinite := by
  rcases h with hPz | hPe
  · exact Set.infinite_of_injective_forall_mem injective_singleThreeOneConfig
      (isFixedPt_singleThreeOneConfig_of_two_le hPz)
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k ↦ swapLangConfig (singleThreeOneConfig k))
      (involutive_swapLangConfig.injective.comp injective_singleThreeOneConfig) fun k ↦ ?_
    change languageShiftCA Pz Pe (swapLangConfig (singleThreeOneConfig k)) = _
    rw [← swapLangConfig_languageShiftCA,
      (isFixedPt_singleThreeOneConfig_of_two_le (Pe := Pz) hPe k).eq]

/-- Sharp characterization of infinite fixed-point sets: `Function.fixedPoints (languageShiftCA Pz
Pe)` is infinite if and only if `2 ≤ Pz ∨ 2 ≤ Pe`. -/
theorem infinite_fixedPoints_languageShiftCA_iff (Pz Pe : ℕ) :
    (Function.fixedPoints (languageShiftCA Pz Pe)).Infinite ↔ 2 ≤ Pz ∨ 2 ≤ Pe := by
  refine ⟨fun hinf ↦ ?_, infinite_fixedPoints_languageShiftCA_of_two_le⟩
  by_contra hnot
  exact hinf (finite_fixedPoints_languageShiftCA_of_le_one (by omega) (by omega))

end Papers.arxiv_2304_01229
