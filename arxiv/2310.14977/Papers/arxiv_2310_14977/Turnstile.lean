module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Generalized Turnstile Models, PCSA, $F$-PCSA, and Finite-Field Uniform Idempotence

This module formalizes Section 1 of Dingyu Wang, *Probabilistic Counting in Generalized Turnstile
Models* (`arXiv:2310.14977`):

* Vector norms `hammingNorm` ($\|x\|_0$), `l1Norm` ($\|x\|_1$), `linfNorm` ($\|x\|_\infty$), and
  `modPrimeHammingNorm` ($\|x\|_{0;\mathbb{F}_p}$).
* The generalized $M$-turnstile model (`def:fturnstile`, `main.tex:155-163`), together with its
  specializations to the incremental setting ($\mathbb{N}$-turnstile, `main.tex:123-130`), the
  turnstile model ($\mathbb{Z}$-turnstile, `main.tex:136-145`), and the $F$-turnstile model,
  instantiated as `Cslib.Streaming.Algorithm`s.
* The deterministic PCSA (`def:pcsa_sa`, `main.tex:259-265`) and $F$-PCSA (`def:fpcsa_sa`,
  `main.tex:330-336`) sketches, their exact linear invariant, and the bit-complexity bound
  (`Cslib.Streaming.Algorithm.SpaceLE`) for truncated finite-table $F$-PCSA.
* Lemma 1 (`lem:idem`, `main.tex:305-327`): existence of the uniform distribution on a finite
  field $F$, multiplicative invariance $a R_1 \sim R_1$ for $a \ne 0$ (`eq:field_idem`), additive
  idempotence $\sum_{i=1}^k R_i \sim R_1$ (`eq:idem_measure`), and the conditional cell law of
  `FIELDMAP[i, j]` (`main.tex:337-341`).
-/

public section

namespace Papers.arxiv_2310_14977

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Vector Norms (§1.1 Notations) -/

section Norms

/-- The Hamming norm ($L_0$ norm) $\|x\|_0 = |\{v \in U \mid x_v \ne 0\}|$ of a state vector
`x : U → M` over a finite universe `U` and a type `M` with a distinguished zero element. -/
noncomputable def hammingNorm {U M : Type*} [Fintype U] [Zero M] (x : U → M) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v ↦ x v ≠ 0)).card

/-- The $L_1$ norm $\|x\|_1 = \sum_{v \in U} |x_v|$ of an integer state vector `x : U → ℤ`. -/
def l1Norm {U : Type*} [Fintype U] (x : U → ℤ) : ℕ :=
  ∑ v : U, (x v).natAbs

/-- The $L_\infty$ norm $\|x\|_\infty = \max_{v \in U} |x_v|$ of an integer state vector
`x : U → ℤ` (returning `0` on the empty universe). -/
def linfNorm {U : Type*} [Fintype U] (x : U → ℤ) : ℕ :=
  Finset.univ.sup (fun v ↦ (x v).natAbs)

/-- The modulo-$p$ Hamming norm
$\|x\|_{0;\mathbb{F}_p} = |\{v \in U \mid x_v \not\equiv 0 \pmod p\}|$ of an integer vector
`x : U → ℤ`. -/
noncomputable def modPrimeHammingNorm {U : Type*} [Fintype U] (x : U → ℤ) (p : ℕ) : ℕ :=
  hammingNorm (fun v ↦ (x v : ZMod p))

/-- Characterization of `hammingNorm` as the cardinality of the nonzero coordinates. -/
theorem hammingNorm_eq_card_filter {U M : Type*} [Fintype U] [Zero M] [DecidableEq M]
    (x : U → M) :
    hammingNorm x = (Finset.univ.filter (fun v ↦ x v ≠ 0)).card := by
  classical
  unfold hammingNorm
  congr 1
  ext v
  simp

@[simp]
theorem hammingNorm_zero {U M : Type*} [Fintype U] [Zero M] :
    hammingNorm (0 : U → M) = 0 := by
  classical
  simp [hammingNorm]

theorem hammingNorm_le_card {U M : Type*} [Fintype U] [Zero M] (x : U → M) :
    hammingNorm x ≤ Fintype.card U := by
  classical
  exact Finset.card_filter_le Finset.univ (fun v ↦ x v ≠ 0)

theorem hammingNorm_pos_iff {U M : Type*} [Fintype U] [Zero M] {x : U → M} :
    0 < hammingNorm x ↔ ∃ v : U, x v ≠ 0 := by
  classical
  simp [hammingNorm, Finset.card_pos, Finset.filter_nonempty_iff]

theorem hammingNorm_eq_zero_iff {U M : Type*} [Fintype U] [Zero M] {x : U → M} :
    hammingNorm x = 0 ↔ x = 0 := by
  classical
  simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not, funext_iff, Pi.zero_apply]

theorem l1Norm_eq_sum_filter {U : Type*} [Fintype U] (x : U → ℤ) :
    l1Norm x = ∑ v ∈ Finset.univ.filter (fun v ↦ x v ≠ 0), (x v).natAbs := by
  unfold l1Norm
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
  simp [hv]

theorem hammingNorm_le_l1Norm {U : Type*} [Fintype U] (x : U → ℤ) :
    hammingNorm x ≤ l1Norm x := by
  classical
  rw [hammingNorm_eq_card_filter, l1Norm_eq_sum_filter]
  calc
    (Finset.univ.filter (fun v ↦ x v ≠ 0)).card
        = ∑ _v ∈ Finset.univ.filter (fun v ↦ x v ≠ 0), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ x v ≠ 0), (x v).natAbs := by
      apply Finset.sum_le_sum
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv)

theorem natAbs_le_linfNorm {U : Type*} [Fintype U] (x : U → ℤ) (v : U) :
    (x v).natAbs ≤ linfNorm x :=
  Finset.le_sup (f := fun u ↦ (x u).natAbs) (Finset.mem_univ v)

theorem modPrimeHammingNorm_eq_card_not_dvd {U : Type*} [Fintype U] (x : U → ℤ) (p : ℕ) :
    modPrimeHammingNorm x p =
      (Finset.univ.filter (fun v ↦ ¬((p : ℤ) ∣ x v))).card := by
  classical
  unfold modPrimeHammingNorm
  rw [hammingNorm_eq_card_filter]
  congr 1
  ext v
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem modPrimeHammingNorm_le_hammingNorm {U : Type*} [Fintype U] (x : U → ℤ) (p : ℕ) :
    modPrimeHammingNorm x p ≤ hammingNorm x := by
  classical
  rw [modPrimeHammingNorm_eq_card_not_dvd, hammingNorm_eq_card_filter]
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  intro h0
  exact hv (h0 ▸ dvd_zero _)

theorem hammingNorm_sub_modPrimeHammingNorm {U : Type*} [Fintype U] (x : U → ℤ) (p : ℕ) :
    hammingNorm x - modPrimeHammingNorm x p =
      (Finset.univ.filter (fun v ↦ x v ≠ 0 ∧ (p : ℤ) ∣ x v)).card := by
  classical
  rw [hammingNorm_eq_card_filter, modPrimeHammingNorm_eq_card_not_dvd]
  have hsub :
      Finset.univ.filter (fun v ↦ ¬((p : ℤ) ∣ x v)) ⊆
        Finset.univ.filter (fun v ↦ x v ≠ 0) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro h0
    exact hv (h0 ▸ dvd_zero _)
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext v
  simp [Finset.mem_sdiff]

end Norms

/-! ### Generalized $M$-Turnstile Model (§1, Definition `def:fturnstile`) -/

section TurnstileModel

/-- A stream update in the $M$-turnstile model consists of a universe element `v : U` and an
increment `k : M`. -/
abbrev TurnstileUpdate (U M : Type*) := U × M

/-- The state vector $x \in M^U$ produced by applying a stream of updates `(v, k)` starting from
the all-zero state in the $M$-turnstile model (`def:fturnstile`, `main.tex:155-163`). -/
def turnstileState {U M : Type*} [DecidableEq U] [AddCommMonoid M]
    (s : List (TurnstileUpdate U M)) : U → M :=
  s.foldl (fun x uk ↦ Function.update x uk.1 (x uk.1 + uk.2)) 0

/-- The $M$-turnstile model (`def:fturnstile`, `main.tex:155-163`) as a one-pass streaming
algorithm whose state is the frequency vector $x \in M^U$ and whose target output is $\|x\|_0$. -/
noncomputable def turnstileAlgorithm (U M : Type*) [Fintype U] [DecidableEq U] [AddCommMonoid M] :
    Cslib.Streaming.Algorithm (U → M) (TurnstileUpdate U M) ℕ where
  init := 0
  update x uk := Function.update x uk.1 (x uk.1 + uk.2)
  output := hammingNorm

/-- The incremental setting (`main.tex:123-130`) is the $\mathbb{N}$-turnstile model. -/
noncomputable abbrev incrementalAlgorithm (U : Type*) [Fintype U] [DecidableEq U] :
    Cslib.Streaming.Algorithm (U → ℕ) (TurnstileUpdate U ℕ) ℕ :=
  turnstileAlgorithm U ℕ

/-- The classical turnstile model (`main.tex:136-145`) is the $\mathbb{Z}$-turnstile model. -/
noncomputable abbrev intTurnstileAlgorithm (U : Type*) [Fintype U] [DecidableEq U] :
    Cslib.Streaming.Algorithm (U → ℤ) (TurnstileUpdate U ℤ) ℕ :=
  turnstileAlgorithm U ℤ

/-- The finite-field $F$-turnstile model (`main.tex:93, 180`) is the $M$-turnstile model with
$M = F$. -/
noncomputable abbrev fieldTurnstileAlgorithm (U F : Type*) [Fintype U] [DecidableEq U] [Field F] :
    Cslib.Streaming.Algorithm (U → F) (TurnstileUpdate U F) ℕ :=
  turnstileAlgorithm U F

private theorem turnstile_foldl_eq_add {U M : Type*} [DecidableEq U] [AddCommMonoid M]
    (x₀ : U → M) (s : List (TurnstileUpdate U M)) :
    s.foldl (fun x uk ↦ Function.update x uk.1 (x uk.1 + uk.2)) x₀ =
      fun v ↦ x₀ v + ((s.filter (fun uk ↦ uk.1 = v)).map Prod.snd).sum := by
  induction s generalizing x₀ with
  | nil =>
    ext v
    simp
  | cons uk s ih =>
    simp only [List.foldl_cons]
    rw [ih]
    ext v
    by_cases hv : uk.1 = v
    · subst hv
      simp [Function.update_self, add_assoc]
    · simp [Function.update_of_ne (Ne.symm hv), hv]

/-- Coordinatewise characterization of the $M$-turnstile state vector after reading a stream. -/
theorem turnstileState_apply {U M : Type*} [DecidableEq U] [AddCommMonoid M]
    (s : List (TurnstileUpdate U M)) (v : U) :
    turnstileState s v = ((s.filter (fun uk ↦ uk.1 = v)).map Prod.snd).sum := by
  unfold turnstileState
  rw [turnstile_foldl_eq_add]
  simp

theorem turnstileAlgorithm_state_eq {U M : Type*} [Fintype U] [DecidableEq U] [AddCommMonoid M]
    (s : List (TurnstileUpdate U M)) :
    (turnstileAlgorithm U M).state s = turnstileState s := by
  rfl

/-- Merging two streams in the $M$-turnstile model adds their state vectors coordinatewise
(Remark at `main.tex:149-151, 168-170`). -/
theorem turnstileState_append {U M : Type*} [DecidableEq U] [AddCommMonoid M]
    (s₁ s₂ : List (TurnstileUpdate U M)) :
    turnstileState (s₁ ++ s₂) = turnstileState s₁ + turnstileState s₂ := by
  ext v
  simp [turnstileState_apply, List.filter_append, List.map_append, List.sum_append]

/-- Stream updates in the $M$-turnstile model can be reordered arbitrarily without changing the
resulting state vector (Remark at `main.tex:168-170`). -/
theorem turnstileState_comm {U M : Type*} [DecidableEq U] [AddCommMonoid M]
    (s₁ s₂ : List (TurnstileUpdate U M)) :
    turnstileState (s₁ ++ s₂) = turnstileState (s₂ ++ s₁) := by
  rw [turnstileState_append, turnstileState_append, add_comm]

end TurnstileModel

/-! ### PCSA and $F$-PCSA Sketches (§1.3, Definitions `def:pcsa_sa` and `def:fpcsa_sa`) -/

section Sketches

/-- The PCSA sketch update mechanism (`def:pcsa_sa`, `main.tex:259-265`) over a bit table
`BITMAP : Fin m × J → Bool` driven by a hash function `h : U → Fin m × J`, accepting insertions
`v : U` via `BITMAP[h(v)] ← BITMAP[h(v)] ∨ true`. -/
def pcsaAlgorithm {U J : Type*} [DecidableEq J] (m : ℕ) (h : U → Fin m × J) :
    Cslib.Streaming.Algorithm (Fin m × J → Bool) U (Fin m × J → Bool) where
  init := fun _ ↦ false
  update bitmap v := Function.update bitmap (h v) (bitmap (h v) || true)
  output := id

/-- Characterization of `BITMAP[i, j]` in PCSA: it is `true` iff some element in the stream
hashes to `(i, j)`. -/
theorem pcsaAlgorithm_state_apply {U J : Type*} [DecidableEq J] (m : ℕ) (h : U → Fin m × J)
    (s : List U) (p : Fin m × J) :
    (pcsaAlgorithm m h).state s p = decide (∃ v ∈ s, h v = p) := by
  change (s.foldl (fun bitmap v ↦ Function.update bitmap (h v) (bitmap (h v) || true))
    (fun _ ↦ false)) p = _
  suffices ∀ b0 : Fin m × J → Bool,
      (s.foldl (fun bitmap v ↦ Function.update bitmap (h v) (bitmap (h v) || true)) b0) p =
        (b0 p || decide (∃ v ∈ s, h v = p)) by
    simpa using this (fun _ ↦ false)
  induction s with
  | nil =>
    intro b0
    simp
  | cons u s ih =>
    intro b0
    simp only [List.foldl_cons, ih]
    by_cases hup : h u = p
    · subst hup
      simp [Function.update_self]
    · simp [Function.update_of_ne (Ne.symm hup), hup]

/-- The $F$-PCSA sketch (`def:fpcsa_sa`, `main.tex:330-336`) over a table
`FIELDMAP : Fin m × J → F` driven by hash functions `h : U → Fin m × J` and `g : U → F`.
Upon receiving `(v, k)`, it updates `FIELDMAP[h(v)] ← FIELDMAP[h(v)] + k * g(v)`. -/
def fpcsaAlgorithm {U J F : Type*} [DecidableEq J] [Semiring F] (m : ℕ)
    (h : U → Fin m × J) (g : U → F) :
    Cslib.Streaming.Algorithm (Fin m × J → F) (TurnstileUpdate U F) (Fin m × J → F) where
  init := 0
  update fieldmap uk :=
    Function.update fieldmap (h uk.1) (fieldmap (h uk.1) + uk.2 * g uk.1)
  output := id

private theorem fpcsa_foldl_apply {U J F : Type*} [DecidableEq J] [Semiring F] (m : ℕ)
    (h : U → Fin m × J) (g : U → F) (f0 : Fin m × J → F) (s : List (TurnstileUpdate U F))
    (p : Fin m × J) :
    (s.foldl (fun fm uk ↦ Function.update fm (h uk.1) (fm (h uk.1) + uk.2 * g uk.1)) f0) p =
      f0 p + ((s.filter (fun uk ↦ h uk.1 = p)).map (fun uk ↦ uk.2 * g uk.1)).sum := by
  induction s generalizing f0 with
  | nil => simp
  | cons uk s ih =>
    simp only [List.foldl_cons, ih]
    by_cases hup : h uk.1 = p
    · subst hup
      simp [Function.update_self, add_assoc]
    · simp [Function.update_of_ne (Ne.symm hup), hup]

/-- Exact linear invariant of $F$-PCSA (`def:fpcsa_sa`, `main.tex:330-341`): after reading a stream
`s`, the cell `FIELDMAP[p]` equals $\sum_{v \in U : h(v) = p} x_v \cdot g(v)$, where $x$ is the
stream's $F$-turnstile state vector. -/
theorem fpcsaAlgorithm_state_eq_sum {U J F : Type*} [Fintype U] [DecidableEq U] [DecidableEq J]
    [Semiring F] (m : ℕ) (h : U → Fin m × J) (g : U → F) (s : List (TurnstileUpdate U F))
    (p : Fin m × J) :
    (fpcsaAlgorithm m h g).state s p =
      ∑ v ∈ Finset.univ.filter (fun v ↦ h v = p), turnstileState s v * g v := by
  change (s.foldl (fun fm uk ↦ Function.update fm (h uk.1) (fm (h uk.1) + uk.2 * g uk.1))
    (0 : Fin m × J → F)) p = _
  rw [fpcsa_foldl_apply, Pi.zero_apply, zero_add]
  induction s with
  | nil =>
    simp [turnstileState]
  | cons uk s ih =>
    have hstate :
        turnstileState (uk :: s) = turnstileState [uk] + turnstileState s := by
      simpa using turnstileState_append [uk] s
    rw [hstate]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [← ih]
    by_cases hup : h uk.1 = p
    · rw [List.filter_cons_of_pos (by simp [hup]), List.map_cons, List.sum_cons]
      congr 1
      symm
      rw [Finset.sum_eq_single uk.1]
      · simp [turnstileState_apply]
      · intro v _ hvu
        simp [turnstileState_apply, Ne.symm hvu]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ uk.1, hup⟩) hnot
    · rw [List.filter_cons_of_neg (by simp [hup])]
      have hzero :
          ∑ v ∈ Finset.univ.filter (fun v ↦ h v = p), turnstileState [uk] v * g v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        have hvp : h v = p := (Finset.mem_filter.mp hv).2
        have hne : uk.1 ≠ v := fun heq ↦ hup (heq ▸ hvp)
        simp [turnstileState_apply, hne]
      rw [hzero, zero_add]

/-- Space complexity of $F$-PCSA truncated to $m$ rows and $L$ columns (`main.tex:95, 342`):
storing an `m × L` table of elements from a finite field `F` uses at most
`m * L * Nat.clog 2 (Fintype.card F)` bits of memory on streams of any length. -/
theorem fpcsaAlgorithm_spaceLE {U F : Type*} [Fintype F] [Semiring F] (m L len : ℕ)
    (h : U → Fin m × Fin L) (g : U → F) :
    (fpcsaAlgorithm m h g).SpaceLE len (m * L * Nat.clog 2 (Fintype.card F)) := by
  apply Cslib.Streaming.Algorithm.spaceLE_of_card_le
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hle : Fintype.card F ≤ 2 ^ Nat.clog 2 (Fintype.card F) :=
    Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card F)
  calc
    (Fintype.card F) ^ (m * L)
        ≤ (2 ^ Nat.clog 2 (Fintype.card F)) ^ (m * L) := Nat.pow_le_pow_left hle _
    _ = 2 ^ (m * L * Nat.clog 2 (Fintype.card F)) := by rw [← pow_mul, mul_comm]

end Sketches

/-! ### Lemma 1: Uniform Distribution Idempotence over a Finite Field (`lem:idem`) -/

section UniformField

/-- The canonical uniform probability measure on a finite field $F$, defined via the normalized
counting measure (`Cslib.Probability.PMF.uniformOfFintype F`, `main.tex:306, 315`). -/
noncomputable def uniformFieldMeasure (F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] : Measure F :=
  (Cslib.Probability.PMF.uniformOfFintype F).toMeasure

instance instIsProbabilityMeasureUniformFieldMeasure (F : Type*) [Fintype F] [Nonempty F]
    [MeasurableSpace F] : IsProbabilityMeasure (uniformFieldMeasure F) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Probability of a singleton under `uniformFieldMeasure F` equals `|F|⁻¹`. -/
theorem uniformFieldMeasure_singleton {F : Type*} [Fintype F] [Nonempty F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (b : F) :
    uniformFieldMeasure F {b} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  unfold uniformFieldMeasure
  rw [Cslib.Probability.PMF.toMeasure_uniformOfFintype (measurableSet_singleton b)]
  have hcard : (Finset.univ.filter (fun x : F ↦ x ∈ ({b} : Set F))).card = 1 := by
    have : Finset.univ.filter (fun x : F ↦ x ∈ ({b} : Set F)) = {b} := by
      ext x
      simp
    rw [this, Finset.card_singleton]
  rw [hcard, Nat.cast_one, one_mul]

/-- A finite-field-valued random variable `R` is uniformly distributed over `F` iff its law
equals `uniformFieldMeasure F`. -/
theorem map_eq_uniformFieldMeasure_iff {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype F] [Nonempty F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {R : Ω → F} (hR : Measurable R) :
    P.map R = uniformFieldMeasure F ↔
      ∀ b : F, P (R ⁻¹' {b}) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  constructor
  · intro hmap b
    rw [← Measure.map_apply hR (measurableSet_singleton b), hmap, uniformFieldMeasure_singleton]
  · intro hsing
    ext s _
    have hs : s = ⋃ b ∈ s, ({b} : Set F) := (Set.biUnion_of_singleton s).symm
    have hdisj : s.PairwiseDisjoint (fun b ↦ ({b} : Set F)) := fun a _ b _ hab ↦
      Set.disjoint_singleton.mpr hab
    rw [Measure.map_apply hR (MeasurableSet.of_discrete)]
    calc
      P (R ⁻¹' s) = P (⋃ b ∈ s, R ⁻¹' {b}) := by rw [← Set.preimage_iUnion₂, ← hs]
      _ = ∑' b : s, P (R ⁻¹' {b.1}) := by
        rw [Set.biUnion_eq_iUnion, measure_iUnion]
        · intro a b hab
          exact (Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)).preimage R
        · intro b
          exact hR (measurableSet_singleton b.1)
      _ = ∑' b : s, uniformFieldMeasure F {b.1} := by
        congr 1
        ext b
        rw [hsing b.1, uniformFieldMeasure_singleton]
      _ = uniformFieldMeasure F (⋃ b ∈ s, ({b} : Set F)) := by
        rw [Set.biUnion_eq_iUnion, measure_iUnion]
        · intro a b hab
          exact Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hab)
        · intro b
          exact measurableSet_singleton b.1
      _ = uniformFieldMeasure F s := by rw [← hs]

/-- **Lemma 1, part (1)** (`lem:idem`, `eq:field_idem`, `main.tex:305-320`):
If $R_1$ is uniformly distributed over a finite field $F$ and $a \in F$ is nonzero, then
$a R_1 \sim R_1$. -/
theorem lem_idem_mul {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {R₁ : Ω → F} (hR₁ : Measurable R₁) (hunif : P.map R₁ = uniformFieldMeasure F)
    {a : F} (ha : a ≠ 0) :
    IdentDistrib (fun ω ↦ a * R₁ ω) R₁ P P := by
  have hmul : Measurable (fun ω ↦ a * R₁ ω) := Measurable.of_discrete.comp hR₁
  refine ⟨hmul.aemeasurable, hR₁.aemeasurable, ?_⟩
  rw [hunif, (map_eq_uniformFieldMeasure_iff hmul)]
  intro b
  have hpre : (fun ω ↦ a * R₁ ω) ⁻¹' {b} = R₁ ⁻¹' {a⁻¹ * b} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      calc
        R₁ ω = a⁻¹ * (a * R₁ ω) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ * b := by rw [h]
    · intro h
      calc
        a * R₁ ω = a * (a⁻¹ * b) := by rw [h]
        _ = b := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  rw [hpre]
  exact (map_eq_uniformFieldMeasure_iff hR₁).mp hunif (a⁻¹ * b)

/-- Adding an independent uniform random variable over a finite field $F$ to any independent
$F$-valued random variable yields a uniform random variable over $F$. -/
theorem map_add_eq_uniformFieldMeasure {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [AddCommGroup F] [Fintype F] [Nonempty F]
    [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {X R : Ω → F} (hX : Measurable X) (hR : Measurable R)
    (hindep : IndepFun X R P) (hunif : P.map R = uniformFieldMeasure F) :
    P.map (fun ω ↦ X ω + R ω) = uniformFieldMeasure F := by
  have hadd : Measurable (fun ω ↦ X ω + R ω) :=
    (Measurable.of_discrete (f := fun p : F × F ↦ p.1 + p.2)).comp (hX.prodMk hR)
  rw [map_eq_uniformFieldMeasure_iff hadd]
  intro b
  have hpart :
      (fun ω ↦ X ω + R ω) ⁻¹' {b} = ⋃ c : F, (X ⁻¹' {c} ∩ R ⁻¹' {b - c}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨X ω, rfl, eq_sub_of_add_eq' h⟩
    · rintro ⟨c, hc, hr⟩
      rw [hc, hr, add_sub_cancel]
  rw [hpart, measure_iUnion]
  · calc
      ∑' c : F, P (X ⁻¹' {c} ∩ R ⁻¹' {b - c})
          = ∑ c : F, P (X ⁻¹' {c} ∩ R ⁻¹' {b - c}) := tsum_fintype _
      _ = ∑ c : F, P (X ⁻¹' {c}) * P (R ⁻¹' {b - c}) := by
        congr 1
        ext c
        exact hindep.measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton c) (measurableSet_singleton (b - c))
      _ = ∑ c : F, P (X ⁻¹' {c}) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        congr 1
        ext c
        rw [(map_eq_uniformFieldMeasure_iff hR).mp hunif (b - c)]
      _ = (∑ c : F, P (X ⁻¹' {c})) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_mul]
      _ = P (⋃ c : F, X ⁻¹' {c}) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
        congr 1
        rw [measure_iUnion, tsum_fintype]
        · intro c₁ c₂ hne
          exact (Set.disjoint_singleton.mpr hne).preimage X
        · intro c
          exact hX (measurableSet_singleton c)
      _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by
        have huniv : (⋃ c : F, X ⁻¹' {c}) = Set.univ := by
          ext ω
          simp
        rw [huniv, measure_univ, one_mul]
  · intro c₁ c₂ hne
    exact ((Set.disjoint_singleton.mpr hne).preimage X).mono
      Set.inter_subset_left Set.inter_subset_left
  · intro c
    exact (hX (measurableSet_singleton c)).inter (hR (measurableSet_singleton (b - c)))

/-- **Lemma 1, part (2)** (`lem:idem`, `eq:idem_measure`, `main.tex:305-327`):
If $R_1, \dots, R_k$ ($k \ge 1$) are mutually independent uniform random variables over a finite
field $F$, then $\sum_{i=1}^k R_i \sim R_1$. -/
theorem lem_idem_sum {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {k : ℕ} (hk : 0 < k) {R : Fin k → Ω → F}
    (hmeas : ∀ i, Measurable (R i))
    (hindep : iIndepFun R P)
    (hunif : ∀ i, P.map (R i) = uniformFieldMeasure F) :
    IdentDistrib (fun ω ↦ ∑ i : Fin k, R i ω) (R ⟨0, hk⟩) P P := by
  have hsum_meas : ∀ s : Finset (Fin k), Measurable (fun ω ↦ ∑ i ∈ s, R i ω) := by
    intro s
    exact Finset.measurable_sum s (fun i _ ↦ hmeas i)
  have hsum_unif : ∀ s : Finset (Fin k), s.Nonempty →
      P.map (fun ω ↦ ∑ i ∈ s, R i ω) = uniformFieldMeasure F := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | @insert a t hat ih =>
      by_cases ht : t.Nonempty
      · have h_eq : (fun ω ↦ ∑ i ∈ insert a t, R i ω) =
            fun ω ↦ (∑ i ∈ t, R i ω) + R a ω := by
          ext ω
          rw [Finset.sum_insert hat, add_comm]
        rw [h_eq]
        have hind_at : IndepFun (fun ω ↦ ∑ i ∈ t, R i ω) (R a) P := by
          have hpair :
              IndepFun (fun ω (i : t) ↦ R i.1 ω) (fun ω (j : ({a} : Finset (Fin k))) ↦ R j.1 ω)
                P :=
            hindep.indepFun_finset t {a} (Finset.disjoint_singleton_right.mpr hat) hmeas
          have h1 : Measurable (fun f : (i : t) → F ↦ ∑ i : t, f i) := Measurable.of_discrete
          have h2 : Measurable (fun f : (j : ({a} : Finset (Fin k))) → F ↦
              f ⟨a, Finset.mem_singleton_self a⟩) := Measurable.of_discrete
          have hcomp := hpair.comp h1 h2
          convert hcomp using 1
          · ext ω
            simp only [Function.comp_apply]
            exact (Finset.sum_attach t (fun i ↦ R i ω)).symm
          · rfl
        exact map_add_eq_uniformFieldMeasure (hsum_meas t) (hmeas a) hind_at (hunif a)
      · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
        simpa using hunif a
  refine ⟨(hsum_meas Finset.univ).aemeasurable, (hmeas ⟨0, hk⟩).aemeasurable, ?_⟩
  rw [hsum_unif Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩, hunif ⟨0, hk⟩]

/-- General finite-field linear combination lemma (`main.tex:337-341`, `466-470`):
if at least one coefficient `c v₀ ≠ 0`, then the linear combination `∑ v, c v * G v` of
mutually independent uniform $F$-valued random variables is uniformly distributed over $F$. -/
theorem map_linearComb_uniform_of_exists_ne_zero {Ω U F : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype U]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    {c : U → F} {G : U → Ω → F}
    (hmeas : ∀ v, Measurable (G v))
    (hindep : iIndepFun G P)
    (hunif : ∀ v, P.map (G v) = uniformFieldMeasure F)
    (hnonzero : ∃ v : U, c v ≠ 0) :
    P.map (fun ω ↦ ∑ v : U, c v * G v ω) = uniformFieldMeasure F := by
  classical
  obtain ⟨v₀, hv₀⟩ := hnonzero
  let rest : Finset U := Finset.univ.erase v₀
  have hsplit :
      (fun ω ↦ ∑ v : U, c v * G v ω) =
        fun ω ↦ (∑ v ∈ rest, c v * G v ω) + (c v₀ * G v₀ ω) := by
    ext ω
    rw [← Finset.add_sum_erase Finset.univ (fun v ↦ c v * G v ω) (Finset.mem_univ v₀), add_comm]
  rw [hsplit]
  have hmeas_rest : Measurable (fun ω ↦ ∑ v ∈ rest, c v * G v ω) :=
    Finset.measurable_sum rest (fun v _ ↦ Measurable.of_discrete.comp (hmeas v))
  have hmeas_v0 : Measurable (fun ω ↦ c v₀ * G v₀ ω) :=
    Measurable.of_discrete.comp (hmeas v₀)
  have hind_split : IndepFun (fun ω ↦ ∑ v ∈ rest, c v * G v ω) (fun ω ↦ c v₀ * G v₀ ω) P := by
    have hdisj : Disjoint rest {v₀} :=
      Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v₀ Finset.univ)
    have hpair := hindep.indepFun_finset rest {v₀} hdisj hmeas
    have h1 : Measurable (fun f : (v : rest) → F ↦ ∑ v : rest, c v.1 * f v) :=
      Measurable.of_discrete
    have h2 : Measurable (fun f : (w : ({v₀} : Finset U)) → F ↦
        c v₀ * f ⟨v₀, Finset.mem_singleton_self v₀⟩) := Measurable.of_discrete
    have hcomp := hpair.comp h1 h2
    convert hcomp using 1
    · ext ω
      simp only [Function.comp_apply]
      exact (Finset.sum_attach rest (fun v ↦ c v * G v ω)).symm
    · rfl
  have hunif_v0 : P.map (fun ω ↦ c v₀ * G v₀ ω) = uniformFieldMeasure F := by
    have hid := lem_idem_mul (hmeas v₀) (hunif v₀) hv₀
    rw [hid.map_eq, hunif v₀]
  exact map_add_eq_uniformFieldMeasure hmeas_rest hmeas_v0 hind_split hunif_v0

/-- Conditional cell law of $F$-PCSA (`main.tex:337-341`): fixing the hash function `h` and a
stream `s` with turnstile state `x = turnstileState s`, if `g : U → Ω → F` consists of mutually
independent uniform random variables over $F$, then for any cell `p = (i, j)`:
* if `x v = 0` for all `v` with `h v = p`, then `FIELDMAP[p] = 0` identically;
* if `∃ v, h v = p ∧ x v ≠ 0`, then `FIELDMAP[p]` is uniformly distributed over $F$. -/
theorem fpcsa_cell_law {Ω U J F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite U] [DecidableEq U] [DecidableEq J]
    [Field F] [Fintype F] [MeasurableSpace F] [DiscreteMeasurableSpace F]
    (m : ℕ) (h : U → Fin m × J) (g : U → Ω → F)
    (hmeas : ∀ v, Measurable (g v))
    (hindep : iIndepFun g P)
    (hunif : ∀ v, P.map (g v) = uniformFieldMeasure F)
    (s : List (TurnstileUpdate U F)) (p : Fin m × J) :
    ((∀ v, h v = p → turnstileState s v = 0) →
        ∀ ω, (fpcsaAlgorithm m h (fun v ↦ g v ω)).state s p = 0) ∧
    ((∃ v, h v = p ∧ turnstileState s v ≠ 0) →
        P.map (fun ω ↦ (fpcsaAlgorithm m h (fun v ↦ g v ω)).state s p) =
          uniformFieldMeasure F) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let c : U → F := fun v ↦ if h v = p then turnstileState s v else 0
  have hrew : ∀ ω, (fpcsaAlgorithm m h (fun v ↦ g v ω)).state s p =
      ∑ v : U, c v * g v ω := by
    intro ω
    rw [fpcsaAlgorithm_state_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ h v = p)]
    have h1 :
        ∑ v ∈ Finset.univ.filter (fun v ↦ h v = p), c v * g v ω =
          ∑ v ∈ Finset.univ.filter (fun v ↦ h v = p), turnstileState s v * g v ω := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [c, (Finset.mem_filter.mp hv).2]
    have h2 :
        ∑ v ∈ Finset.univ.filter (fun v ↦ ¬h v = p), c v * g v ω = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp [c, (Finset.mem_filter.mp hv).2]
    rw [h1, h2, add_zero]
  constructor
  · intro hzero ω
    rw [hrew ω]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : h v = p
    · simp [c, hv, hzero v hv]
    · simp [c, hv]
  · intro hex
    have hfun : (fun ω ↦ (fpcsaAlgorithm m h (fun v ↦ g v ω)).state s p) =
        fun ω ↦ ∑ v : U, c v * g v ω := funext hrew
    rw [hfun]
    apply map_linearComb_uniform_of_exists_ne_zero hmeas hindep hunif
    obtain ⟨v, hvp, hvx⟩ := hex
    exact ⟨v, by simp [c, hvp, hvx]⟩

end UniformField

end Papers.arxiv_2310_14977
