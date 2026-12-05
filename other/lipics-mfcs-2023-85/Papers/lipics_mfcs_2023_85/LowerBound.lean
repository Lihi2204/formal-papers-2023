module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
public import Papers.lipics_mfcs_2023_85.MatrixRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Threshold Circuits (Section 3)

Formalizes Section 3 of Kei Uchizawa and Haruki Abe, "Exponential Lower Bounds for Threshold
Circuits of Sub-Linear Depth and Energy" (LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`):

* **Claim 7**: `claim7_rank_conjunctionMatrix_le`, bounding the rank of the conjunction matrix
  `M[T]` of `|T|` threshold functions of weight at most `w` by `(2 * n * w + 1) ^ |T|`.
* **Claim 8 (repaired)**: `claim8_profileIndicator_eq_hadamardList` proves the inclusion-exclusion
  Hadamard factorization `M_P = H'[Q_1] ⊙ ⋯ ⊙ H'[Q_d]` using subset cutoff `|T| ≤ e` (see
  `LowerBoundWitnesses.lean` for the 3-gate counterexample to the literal `|T| ≤ e - 1` cutoff).
* **Theorem 1 / Theorem 6**: `theorem1_rank_log_bound` (over `ZMod 2`) and
  `theorem6_rank_log_bound_field` (over any field `K`), proving
  `log₂(rk(M_C)) ≤ e * d * (log₂ s + log₂ w + log₂ n)` via the strong integer bound
  `2 * rk(M_C) ≤ (s * n * w) ^ (e * d)`.
* **Corollaries 9 and 10**: `cor9_cd_lower_bound`, `cor9_cd_size_lower_bound`,
  `cor10_eq_lower_bound`, `cor10_eq_size_lower_bound` for `CD_n` and `EQ_n`.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Matrix
open scoped Matrix

/-! ### Claim 7: Rank Bound for a Conjunction of Threshold Functions -/

section Claim7

/-- Conjunction indicator matrix `M[T]` of a family of two-part Boolean functions over a ring `K`:
entry `(a, b)` is `1` iff every `j ∈ T` evaluates to `true` on `(a, b)`, and `0` otherwise. -/
def conjunctionMatrix (K : Type*) [Zero K] [One K] {ι : Type*} {n : ℕ}
    (T : Finset ι) (f : ι → BitString n → BitString n → Bool) :
    Matrix (BitString n) (BitString n) K :=
  Matrix.of fun a b ↦ if ∀ j ∈ T, f j a b = true then 1 else 0

@[simp]
theorem conjunctionMatrix_apply (K : Type*) [Zero K] [One K] {ι : Type*} {n : ℕ}
    (T : Finset ι) (f : ι → BitString n → BitString n → Bool) (a b : BitString n) :
    conjunctionMatrix K T f a b = if ∀ j ∈ T, f j a b = true then 1 else 0 := by
  rfl

/-- Helper: integer weighted sum of `n` Boolean inputs with `|w_i| ≤ w` lies in `[-n*w, n*w]`. -/
private theorem sum_int_mul_toNat_mem_Icc {n w : ℕ} (wx : Fin n → ℤ)
    (hw : ∀ i, (wx i).natAbs ≤ w) (a : BitString n) :
    (∑ i : Fin n, wx i * ((a i).toNat : ℤ)) ∈
      Finset.Icc (-((n * w : ℕ) : ℤ)) ((n * w : ℕ) : ℤ) := by
  rw [Finset.mem_Icc]
  have hterm : ∀ i : Fin n, -(w : ℤ) ≤ wx i * ((a i).toNat : ℤ) ∧
      wx i * ((a i).toNat : ℤ) ≤ (w : ℤ) := fun i ↦ by
    have hwi : (wx i).natAbs ≤ w := hw i
    cases a i
    · simp
    · simp; omega
  constructor
  · calc -((n * w : ℕ) : ℤ) = ∑ _i : Fin n, (-(w : ℤ)) := by simp [Nat.cast_mul]
      _ ≤ ∑ i : Fin n, wx i * ((a i).toNat : ℤ) := Finset.sum_le_sum fun i _ ↦ (hterm i).1
  · calc ∑ i : Fin n, wx i * ((a i).toNat : ℤ)
        ≤ ∑ _i : Fin n, (w : ℤ) := Finset.sum_le_sum fun i _ ↦ (hterm i).2
      _ = ((n * w : ℕ) : ℤ) := by simp [Nat.cast_mul]

/-- **Claim 7**: over any field `K`, the conjunction matrix `M[T]` of `|T|` integer-weight
threshold functions of weight at most `w` has rank at most `(2 * n * w + 1) ^ |T|`. -/
theorem claim7_rank_conjunctionMatrix_le (K : Type*) [Field K] {ι : Type*} {n w : ℕ}
    (T : Finset ι) (wx : ι → Fin n → ℤ) (wy : ι → Fin n → ℝ) (θ : ι → ℝ)
    (hw : ∀ j ∈ T, ∀ i, (wx j i).natAbs ≤ w) :
    (conjunctionMatrix K T fun j a b ↦
      decide (θ j ≤ (∑ i, (wx j i : ℝ) * (a i).toNat) +
        (∑ i, wy j i * (b i).toNat))).rank ≤ (2 * n * w + 1) ^ T.card := by
  classical
  let I : Finset ℤ := Finset.Icc (-((n * w : ℕ) : ℤ)) ((n * w : ℕ) : ℤ)
  have hIcard : I.card = 2 * n * w + 1 := by
    have h1 : I.card = (((n * w : ℕ) : ℤ) + 1 - (-((n * w : ℕ) : ℤ))).toNat := Int.card_Icc _ _
    have h2 : (((n * w : ℕ) : ℤ) + 1 - (-((n * w : ℕ) : ℤ))) = ((2 * n * w + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, h2, Int.toNat_natCast]
  let px (j : ι) (a : BitString n) : ℤ := ∑ i : Fin n, wx j i * ((a i).toNat : ℤ)
  have hpx_cast : ∀ j a, ((px j a : ℤ) : ℝ) = ∑ i : Fin n, (wx j i : ℝ) * (a i).toNat := by
    intro j a
    simp [px]
  let u (r : T → I) (a : BitString n) : K :=
    if ∀ j : T, px j.1 a = (r j).1 then 1 else 0
  let v (r : T → I) (b : BitString n) : K :=
    if ∀ j : T, θ j.1 ≤ ((r j).1 : ℝ) + ∑ i, wy j.1 i * (b i).toNat then 1 else 0
  have hdecomp :
      conjunctionMatrix K T (fun j a b ↦
        decide (θ j ≤ (∑ i, (wx j i : ℝ) * (a i).toNat) + (∑ i, wy j i * (b i).toNat))) =
      ∑ r : T → I, Matrix.vecMulVec (u r) (v r) := by
    ext a b
    simp only [conjunctionMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    let r₀ : T → I := fun j ↦ ⟨px j.1 a, sum_int_mul_toNat_mem_Icc (wx j.1) (hw j.1 j.2) a⟩
    have hu_eq : ∀ r : T → I, u r a = if r = r₀ then 1 else 0 := fun r ↦ by
      dsimp only [u]
      have hiff : (∀ j : T, px j.1 a = (r j).1) ↔ r = r₀ := by
        constructor
        · intro h; funext j; exact Subtype.ext (h j).symm
        · rintro rfl j; rfl
      exact if_congr hiff rfl rfl
    simp only [hu_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [v, r₀]
    simp only [hpx_cast, decide_eq_true_eq]
    have hiff : (∀ j ∈ T, θ j ≤ (∑ i, (wx j i : ℝ) * (a i).toNat) +
        ∑ i, wy j i * (b i).toNat) ↔
        ∀ j : T, θ j.1 ≤ (∑ i, (wx j.1 i : ℝ) * (a i).toNat) +
          ∑ i, wy j.1 i * (b i).toNat :=
      ⟨fun h j ↦ h j.1 j.2, fun h j hj ↦ h ⟨j, hj⟩⟩
    exact if_congr hiff rfl rfl
  rw [hdecomp]
  calc (∑ r : T → I, Matrix.vecMulVec (u r) (v r)).rank
      ≤ ∑ r : T → I, (Matrix.vecMulVec (u r) (v r)).rank :=
        rank_finset_sum_le Finset.univ _
    _ ≤ ∑ _r : T → I, 1 := Finset.sum_le_sum fun r _ ↦ Matrix.rank_vecMulVec_le (u r) (v r)
    _ = Fintype.card (T → I) := by simp
    _ = (2 * n * w + 1) ^ T.card := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hIcard]

end Claim7

/-! ### Internal Representations and Claim 8 (Repaired) -/

section Claim8

/-- The active-cone gate set of a threshold circuit `c` relative to output gate `g_clf`:
all gates of depth strictly less than `d = depths g_clf`, together with `g_clf` itself. -/
def relevantGates {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) : Finset (Fin c.size) :=
  (Finset.univ.filter fun g : Fin c.size ↦ c.program.depths g < c.program.depths g_clf) ∪ {g_clf}

/-- Level `l : Fin d` of `relevantGates` (representing paper level `l.val + 1` in `[d]`), with
the top level `l.val + 1 = d` equal to `{g_clf}`. -/
def levelGates {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) (l : Fin (c.program.depths g_clf)) : Finset (Fin c.size) :=
  if l.val + 1 < c.program.depths g_clf then
    Finset.univ.filter fun g : Fin c.size ↦ c.program.depths g = l.val + 1
  else {g_clf}

/-- The internal representation `P*(a, b)` arising on input `(a, b)` as the finset of gates in
`relevantGates` that output `true`. -/
noncomputable def activeProfile {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) (a b : BitString n) : Finset (Fin c.size) :=
  (relevantGates c g_clf).filter fun g ↦
    c.program.eval WeightedThreshold.interpretation (combineInputs a b) g = true

/-- The indicator matrix `M_P` of an internal representation `P` over a ring `K`. -/
noncomputable def profileIndicatorMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (P : Finset (Fin c.size)) : Matrix (BitString n) (BitString n) K :=
  Matrix.of fun a b ↦ if activeProfile c g_clf a b = P then 1 else 0

/-- The frozen threshold function `τ[g, P](a, b)` obtained from gate `g` by substituting the fixed
internal representation `P` for all gates of strictly smaller level (Section 3, eq. after (4)). -/
noncomputable def frozenGateEval {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (P : Finset (Fin c.size)) (g : Fin c.size) (a b : BitString n) : Bool :=
  decide ((c.program.lines g).op.threshold -
    (∑ h ∈ P.filter (fun h ↦ c.program.depths h < c.program.depths g),
      WeightedThreshold.gateWeight c.program g h) ≤
    (∑ i : Fin n,
      WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inl i)) * (a i).toNat) +
    (∑ i : Fin n,
      WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inr i)) * (b i).toNat))

/-- The truncated inclusion-exclusion matrix `H_bound[Q_l]` at level `l` with cardinality cutoff
`|T| ≤ bound` over a commutative ring `R`. -/
noncomputable def levelInclusionExclusion (R : Type*) [CommRing R] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (P : Finset (Fin c.size)) (l : Fin (c.program.depths g_clf)) (bound : ℕ) :
    Matrix (BitString n) (BitString n) R :=
  let Gl := levelGates c g_clf l
  let Pl := P ∩ Gl
  ∑ T ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ bound),
    ((-1 : R) ^ (T.card - Pl.card)) • conjunctionMatrix R T (frozenGateEval c P)

/-- Characterization of `relevantGates`. -/
theorem relevantGates_eq {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) :
    relevantGates c g_clf =
      (Finset.univ.filter fun g : Fin c.size ↦ c.program.depths g < c.program.depths g_clf) ∪
        {g_clf} := by
  rfl

/-- Characterization of `levelGates`. -/
theorem levelGates_eq {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) (l : Fin (c.program.depths g_clf)) :
    levelGates c g_clf l =
      if l.val + 1 < c.program.depths g_clf then
        Finset.univ.filter fun g : Fin c.size ↦ c.program.depths g = l.val + 1
      else {g_clf} := by
  rfl

/-- Characterization of `activeProfile`. -/
theorem activeProfile_eq {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (g_clf : Fin c.size) (a b : BitString n) :
    activeProfile c g_clf a b =
      (relevantGates c g_clf).filter fun g ↦
        c.program.eval WeightedThreshold.interpretation (combineInputs a b) g = true := by
  rfl

/-- Entrywise formula for `profileIndicatorMatrix`. -/
theorem profileIndicatorMatrix_apply (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (P : Finset (Fin c.size)) (a b : BitString n) :
    profileIndicatorMatrix K c g_clf P a b = if activeProfile c g_clf a b = P then 1 else 0 := by
  rfl

/-- Characterization of `frozenGateEval`. -/
theorem frozenGateEval_eq {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (P : Finset (Fin c.size)) (g : Fin c.size) (a b : BitString n) :
    frozenGateEval c P g a b =
      decide ((c.program.lines g).op.threshold -
        (∑ h ∈ P.filter (fun h ↦ c.program.depths h < c.program.depths g),
          WeightedThreshold.gateWeight c.program g h) ≤
        (∑ i : Fin n,
          WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inl i)) * (a i).toNat) +
        (∑ i : Fin n,
          WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inr i)) *
            (b i).toNat)) := by
  rfl

/-- Entrywise formula for `levelInclusionExclusion`. -/
theorem levelInclusionExclusion_apply (R : Type*) [CommRing R] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (P : Finset (Fin c.size)) (l : Fin (c.program.depths g_clf)) (bound : ℕ)
    (a b : BitString n) :
    levelInclusionExclusion R c g_clf P l bound a b =
      ∑ T ∈ (levelGates c g_clf l).powerset.filter
          (fun T ↦ P ∩ levelGates c g_clf l ⊆ T ∧ T.card ≤ bound),
        (-1 : R) ^ (T.card - (P ∩ levelGates c g_clf l).card) *
          (if ∀ g ∈ T, frozenGateEval c P g a b = true then 1 else 0) := by
  simp [levelInclusionExclusion]

/-- Any gate with nonzero `gateWeight` feeding into `g` has strictly smaller `Program.depths`. -/
private theorem depths_lt_of_gateWeight_ne_zero {m s : ℕ}
    (p : Program WeightedThreshold.signature m s) {g h : Fin s}
    (hw : WeightedThreshold.gateWeight p g h ≠ 0) :
    p.depths h < p.depths g := by
  unfold WeightedThreshold.gateWeight WeightedThreshold.lineWeight at hw
  obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hwire : (p.lines g).wires a = .gate h := (Finset.mem_filter.mp ha).2
  have hlt := p.wireDepths_lines_lt g a
  rw [hwire, Program.wireDepths_gateWire] at hlt
  exact hlt

/-- Every gate `g ∈ levelGates c g_clf l` lies in `relevantGates c g_clf` and has
`depths g = l.val + 1`. -/
private theorem mem_relevantGates_of_mem_levelGates {n : ℕ}
    {c : Circuit WeightedThreshold.signature (2 * n) 1} {g_clf : Fin c.size}
    {l : Fin (c.program.depths g_clf)} {g : Fin c.size} (hg : g ∈ levelGates c g_clf l) :
    g ∈ relevantGates c g_clf ∧ c.program.depths g = l.val + 1 := by
  rw [levelGates_eq] at hg
  split_ifs at hg with hlt
  · have hdep : c.program.depths g = l.val + 1 := (Finset.mem_filter.mp hg).2
    refine ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), hdep⟩
    omega
  · have hge : g = g_clf := Finset.mem_singleton.mp hg
    rw [hge]
    exact ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), by omega⟩

/-- Every gate `g ∈ relevantGates c g_clf` belongs to `levelGates c g_clf l` for a unique level
`l` (namely `l.val = depths g - 1`). -/
private theorem exists_levelGates_of_mem_relevantGates {n : ℕ}
    {c : Circuit WeightedThreshold.signature (2 * n) 1} {g_clf : Fin c.size}
    {g : Fin c.size} (hg : g ∈ relevantGates c g_clf) :
    ∃ l : Fin (c.program.depths g_clf), g ∈ levelGates c g_clf l := by
  have hpos := c.program.depths_pos g
  rw [relevantGates_eq] at hg
  rcases Finset.mem_union.mp hg with hlt | htop
  · have hdep : c.program.depths g < c.program.depths g_clf := (Finset.mem_filter.mp hlt).2
    refine ⟨⟨c.program.depths g - 1, by omega⟩, ?_⟩
    rw [levelGates_eq]
    have hlt' : c.program.depths g - 1 + 1 < c.program.depths g_clf := by omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt').elim)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change c.program.depths g = c.program.depths g - 1 + 1; omega⟩
  · have heq : g = g_clf := Finset.mem_singleton.mp htop
    rw [heq]
    have hpos' := c.program.depths_pos g_clf
    refine ⟨⟨c.program.depths g_clf - 1, by omega⟩, ?_⟩
    rw [levelGates_eq]
    have hnot : ¬ (c.program.depths g_clf - 1 + 1 < c.program.depths g_clf) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    exact Finset.mem_singleton_self _

/-- Eq. (5) of Section 3: if `P` and `activeProfile c g_clf a b` agree on all levels strictly
below `l`, then for every gate `g ∈ levelGates c g_clf l`, `frozenGateEval c P g a b` equals the
actual gate evaluation `c.program.eval interpretation (combineInputs a b) g`. -/
theorem frozenGateEval_eq_eval_of_agree_below {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (P : Finset (Fin c.size)) (l : Fin (c.program.depths g_clf)) (a b : BitString n)
    (hagree : ∀ l' : Fin (c.program.depths g_clf), l' < l →
      P ∩ levelGates c g_clf l' = activeProfile c g_clf a b ∩ levelGates c g_clf l')
    {g : Fin c.size} (hg : g ∈ levelGates c g_clf l) :
    frozenGateEval c P g a b =
      c.program.eval WeightedThreshold.interpretation (combineInputs a b) g := by
  have hg_dep : c.program.depths g = l.val + 1 := (mem_relevantGates_of_mem_levelGates hg).2
  rw [WeightedThreshold.eval_gate_eq, frozenGateEval_eq]
  rw [sum_fin_two_mul (fun i ↦ WeightedThreshold.inputWeight c.program g i *
    ((combineInputs a b i).toNat : ℝ))]
  simp only [combineInputs_inl, combineInputs_inr]
  have hgate_sum :
      ∑ h : Fin c.size, WeightedThreshold.gateWeight c.program g h *
        ((c.program.eval WeightedThreshold.interpretation (combineInputs a b) h).toNat : ℝ) =
      ∑ h ∈ P.filter (fun h ↦ c.program.depths h < c.program.depths g),
        WeightedThreshold.gateWeight c.program g h := by
    let Q := Finset.univ.filter fun h : Fin c.size ↦
      c.program.depths h < c.program.depths g ∧
        c.program.eval WeightedThreshold.interpretation (combineInputs a b) h = true
    have h1 :
        ∑ h : Fin c.size, WeightedThreshold.gateWeight c.program g h *
          ((c.program.eval WeightedThreshold.interpretation (combineInputs a b) h).toNat : ℝ) =
        ∑ h ∈ Q, WeightedThreshold.gateWeight c.program g h := by
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      · refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hev : c.program.eval WeightedThreshold.interpretation (combineInputs a b) h = true :=
          (Finset.mem_filter.mp hh).2.2
        simp [hev]
      · intro h _ hnot
        by_cases hw : WeightedThreshold.gateWeight c.program g h = 0
        · simp [hw]
        · have hlt := depths_lt_of_gateWeight_ne_zero c.program hw
          have hfalse : c.program.eval WeightedThreshold.interpretation (combineInputs a b) h =
              false := by
            cases hev : c.program.eval WeightedThreshold.interpretation (combineInputs a b) h
            · rfl
            · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hev⟩)).elim
          simp [hfalse]
    rw [h1]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext h
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hev⟩
      have hpos := c.program.depths_pos h
      let l' : Fin (c.program.depths g_clf) := ⟨c.program.depths h - 1, by omega⟩
      have hl' : l' < l := by change c.program.depths h - 1 < l.val; omega
      have hlt_l' : l'.val + 1 < c.program.depths g_clf := by
        change c.program.depths h - 1 + 1 < c.program.depths g_clf; omega
      have hh_lvl : h ∈ levelGates c g_clf l' := by
        rw [levelGates_eq, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt_l').elim)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change c.program.depths h = c.program.depths h - 1 + 1; omega⟩
      have hh_rel : h ∈ relevantGates c g_clf := (mem_relevantGates_of_mem_levelGates hh_lvl).1
      have hh_act : h ∈ activeProfile c g_clf a b ∩ levelGates c g_clf l' :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hh_rel, hev⟩, hh_lvl⟩
      rw [← hagree l' hl'] at hh_act
      exact ⟨(Finset.mem_inter.mp hh_act).1, hlt⟩
    · rintro ⟨hhP, hlt⟩
      have hpos := c.program.depths_pos h
      let l' : Fin (c.program.depths g_clf) := ⟨c.program.depths h - 1, by omega⟩
      have hl' : l' < l := by change c.program.depths h - 1 < l.val; omega
      have hlt_l' : l'.val + 1 < c.program.depths g_clf := by
        change c.program.depths h - 1 + 1 < c.program.depths g_clf; omega
      have hh_lvl : h ∈ levelGates c g_clf l' := by
        rw [levelGates_eq, ite_eq_left_iff.mpr (fun hn ↦ (hn hlt_l').elim)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change c.program.depths h = c.program.depths h - 1 + 1; omega⟩
      have hh_inter : h ∈ P ∩ levelGates c g_clf l' := Finset.mem_inter.mpr ⟨hhP, hh_lvl⟩
      rw [hagree l' hl'] at hh_inter
      exact ⟨hlt, (Finset.mem_filter.mp (Finset.mem_inter.mp hh_inter).1).2⟩
  rw [hgate_sum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor <;> intro h <;> linarith

/-- Alternating sum over subsets `T` in an interval `[A, B]` of a finite set. -/
private theorem sum_filter_powerset_neg_one_pow {α R : Type*} [DecidableEq α] [CommRing R]
    {A B : Finset α} (hAB : A ⊆ B) :
    ∑ T ∈ B.powerset.filter (fun T ↦ A ⊆ T), (-1 : R) ^ (T.card - A.card) =
      if A = B then 1 else 0 := by
  let S := B \ A
  have hbij :
      ∑ T ∈ B.powerset.filter (fun T ↦ A ⊆ T), (-1 : R) ^ (T.card - A.card) =
      ∑ U ∈ S.powerset, (-1 : R) ^ U.card := by
    refine Finset.sum_bij (fun T _ ↦ T \ A) ?_ ?_ ?_ ?_
    · intro T hT
      have hTB := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTB Subset.rfl)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hA₁ := (Finset.mem_filter.mp hT₁).2
      have hA₂ := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.sdiff_union_of_subset hA₁, ← Finset.sdiff_union_of_subset hA₂, heq]
    · intro U hU
      have hUS : U ⊆ S := Finset.mem_powerset.mp hU
      refine ⟨U ∪ A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (hUS.trans Finset.sdiff_subset) hAB),
         Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right
        (Finset.disjoint_of_subset_left hUS Finset.sdiff_disjoint)
    · intro T hT
      have hAT := (Finset.mem_filter.mp hT).2
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAT]
  rw [hbij]
  have hpow : ∑ U ∈ S.powerset, (-1 : R) ^ U.card = if S = ∅ then 1 else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha _ =>
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT hT'
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
        exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
        intro T₁ hT₁ T₂ hT₂ heq
        have h1 : a ∉ T₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₁ hmem)
        have h2 : a ∉ T₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hT₂ hmem)
        ext x
        by_cases hxa : x = a
        · subst hxa; exact iff_of_false h1 h2
        · have := Finset.ext_iff.mp heq x; simpa [hxa] using this
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsum : ∑ T ∈ s.powerset, (-1 : R) ^ (insert a T).card =
          -(∑ T ∈ s.powerset, (-1 : R) ^ T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.card_insert_of_notMem (fun hmem ↦ ha (Finset.mem_powerset.mp hT hmem)),
          pow_succ, mul_neg_one]
      rw [hsum, add_neg_cancel, ite_eq_right_iff.mpr (fun h ↦ (Finset.insert_ne_empty a s h).elim)]
  rw [hpow]
  have hiff : S = ∅ ↔ A = B := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hBA ↦ Finset.Subset.antisymm hAB hBA, fun h ↦ h ▸ Subset.rfl⟩
  simp [hiff]

/-- **Claim 8 (repaired with cardinality cutoff `|T| ≤ e`)**: for any commutative ring `R`, any
threshold circuit `c` of energy at most `e` with output gate `g_clf`, and any profile
`P ⊆ relevantGates c g_clf` with `P.card ≤ e`, the indicator matrix `M_P` equals the Hadamard
product across levels `l = 1, ..., d` of `levelInclusionExclusion R c g_clf P l e`. -/
theorem claim8_profileIndicator_eq_hadamardList (R : Type*) [CommRing R] {n e : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (he : WeightedThreshold.gateActivity c.program ≤ e)
    (P : Finset (Fin c.size)) (hP_sub : P ⊆ relevantGates c g_clf) (hP_card : P.card ≤ e) :
    profileIndicatorMatrix R c g_clf P =
      hadamardList (List.ofFn fun l : Fin (c.program.depths g_clf) ↦
        levelInclusionExclusion R c g_clf P l e) := by
  classical
  ext a b
  rw [profileIndicatorMatrix_apply, hadamardList_apply, List.map_ofFn]
  set Pstar := activeProfile c g_clf a b with hPstar_def
  have hPstar_card : Pstar.card ≤ e := by
    have hact : BitString.weight (c.program.eval WeightedThreshold.interpretation
        (combineInputs a b)) ≤ e :=
      (WeightedThreshold.gateActivity_le_iff c.program).mp he (combineInputs a b)
    have hsub : Pstar ⊆ Finset.univ.filter fun g : Fin c.size ↦
        c.program.eval WeightedThreshold.interpretation (combineInputs a b) g = true :=
      fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
    exact (Finset.card_le_card hsub).trans hact
  by_cases hEq : Pstar = P
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hEq).elim)]
    symm
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hx
    dsimp only [Function.comp_apply]
    rw [levelInclusionExclusion_apply]
    set Gl := levelGates c g_clf l
    set Pl := P ∩ Gl
    have hagree : ∀ l' : Fin (c.program.depths g_clf), l' < l →
        P ∩ levelGates c g_clf l' = activeProfile c g_clf a b ∩ levelGates c g_clf l' := by
      intro l' _; rw [← hPstar_def, hEq]
    have hT_eval : ∀ T ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e),
        (if ∀ g ∈ T, frozenGateEval c P g a b = true then (1 : R) else 0) =
          if T = Pl then 1 else 0 := fun T hT ↦ by
      have hT_sub : T ⊆ Gl := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hPl_sub : Pl ⊆ T := (Finset.mem_filter.mp hT).2.1
      have hiff : (∀ g ∈ T, frozenGateEval c P g a b = true) ↔ T = Pl := by
        constructor
        · intro htrue
          refine Finset.Subset.antisymm (fun g hgT ↦ ?_) hPl_sub
          have hgGl : g ∈ Gl := hT_sub hgT
          have hev : c.program.eval WeightedThreshold.interpretation (combineInputs a b) g =
              true := by
            rw [← frozenGateEval_eq_eval_of_agree_below c g_clf P l a b hagree hgGl]
            exact htrue g hgT
          have hgPstar : g ∈ Pstar :=
            Finset.mem_filter.mpr ⟨(mem_relevantGates_of_mem_levelGates hgGl).1, hev⟩
          rw [hEq] at hgPstar
          exact Finset.mem_inter.mpr ⟨hgPstar, hgGl⟩
        · rintro rfl g hgPl
          have hgGl : g ∈ Gl := (Finset.mem_inter.mp hgPl).2
          have hgPstar : g ∈ Pstar := hEq.symm ▸ (Finset.mem_inter.mp hgPl).1
          rw [frozenGateEval_eq_eval_of_agree_below c g_clf P l a b hagree hgGl]
          exact (Finset.mem_filter.mp hgPstar).2
      simp [hiff]
    calc ∑ T ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e),
            (-1 : R) ^ (T.card - Pl.card) *
              (if ∀ g ∈ T, frozenGateEval c P g a b = true then (1 : R) else 0)
        = ∑ T ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e),
            (-1 : R) ^ (T.card - Pl.card) * (if T = Pl then (1 : R) else 0) :=
          Finset.sum_congr rfl fun T hT ↦ by rw [hT_eval T hT]
      _ = (-1 : R) ^ (Pl.card - Pl.card) := by
          have hmem : Pl ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e) := by
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Subset.rfl, ?_⟩
            exact (Finset.card_le_card Finset.inter_subset_left).trans hP_card
          rw [Finset.sum_eq_single Pl]
          · simp
          · intro T _ hne; simp [hne]
          · intro hnot; exact (hnot hmem).elim
      _ = 1 := by simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hEq h).elim)]
    have hex : ∃ k : ℕ, ∃ hk : k < c.program.depths g_clf,
        P ∩ levelGates c g_clf ⟨k, hk⟩ ≠ Pstar ∩ levelGates c g_clf ⟨k, hk⟩ := by
      by_contra hall
      push Not at hall
      apply hEq
      ext g
      by_cases hg : g ∈ relevantGates c g_clf
      · obtain ⟨l, hl⟩ := exists_levelGates_of_mem_relevantGates hg
        have heq_l := hall l.val l.isLt
        have hmem : g ∈ P ∩ levelGates c g_clf l ↔ g ∈ Pstar ∩ levelGates c g_clf l := by
          rw [heq_l]
        simp only [Finset.mem_inter, hl, and_true] at hmem
        exact hmem.symm
      · exact iff_of_false (fun h ↦ hg (Finset.mem_filter.mp h).1) (fun h ↦ hg (hP_sub h))
    let k₀ := Nat.find hex
    have hk₀_spec : ∃ hk : k₀ < c.program.depths g_clf,
        P ∩ levelGates c g_clf ⟨k₀, hk⟩ ≠ Pstar ∩ levelGates c g_clf ⟨k₀, hk⟩ :=
      Nat.find_spec hex
    obtain ⟨hk₀_lt, hne_l₀⟩ := hk₀_spec
    let l₀ : Fin (c.program.depths g_clf) := ⟨k₀, hk₀_lt⟩
    have hagree : ∀ l' : Fin (c.program.depths g_clf), l' < l₀ →
        P ∩ levelGates c g_clf l' = activeProfile c g_clf a b ∩ levelGates c g_clf l' := by
      intro l' hl'
      rw [← hPstar_def]
      by_contra hne
      exact Nat.find_min hex hl' ⟨l'.isLt, hne⟩
    symm
    refine List.prod_eq_zero (List.mem_ofFn.mpr ⟨l₀, ?_⟩)
    dsimp only [Function.comp_apply]
    rw [levelInclusionExclusion_apply]
    set Gl := levelGates c g_clf l₀
    set Pl := P ∩ Gl
    set Pstarl := Pstar ∩ Gl
    have hT_iff : ∀ T : Finset (Fin c.size), T ⊆ Gl →
        ((∀ g ∈ T, frozenGateEval c P g a b = true) ↔ T ⊆ Pstarl) := fun T hTGl ↦ by
      constructor
      · intro htrue g hgT
        have hgGl := hTGl hgT
        have hev : c.program.eval WeightedThreshold.interpretation (combineInputs a b) g =
            true := by
          rw [← frozenGateEval_eq_eval_of_agree_below c g_clf P l₀ a b hagree hgGl]
          exact htrue g hgT
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨(mem_relevantGates_of_mem_levelGates hgGl).1, hev⟩, hgGl⟩
      · intro hsub g hgT
        have hgGl := hTGl hgT
        rw [frozenGateEval_eq_eval_of_agree_below c g_clf P l₀ a b hagree hgGl]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hsub hgT)).1).2
    by_cases hsub : Pl ⊆ Pstarl
    · have hsub_fam :
          Pstarl.powerset.filter (fun T ↦ Pl ⊆ T) ⊆
            Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e) := by
        intro T hT
        have hTPstar : T ⊆ Pstarl := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hPlT : Pl ⊆ T := (Finset.mem_filter.mp hT).2
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hTPstar.trans Finset.inter_subset_right), hPlT, ?_⟩
        exact (Finset.card_le_card (hTPstar.trans Finset.inter_subset_left)).trans hPstar_card
      have hfilt :
          ∑ T ∈ Gl.powerset.filter (fun T ↦ Pl ⊆ T ∧ T.card ≤ e),
            (-1 : R) ^ (T.card - Pl.card) *
              (if ∀ g ∈ T, frozenGateEval c P g a b = true then (1 : R) else 0) =
          ∑ T ∈ Pstarl.powerset.filter (fun T ↦ Pl ⊆ T), (-1 : R) ^ (T.card - Pl.card) := by
        rw [← Finset.sum_subset hsub_fam]
        · refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTPstar : T ⊆ Pstarl := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hTGl : T ⊆ Gl := hTPstar.trans Finset.inter_subset_right
          have htrue := (hT_iff T hTGl).mpr hTPstar
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn htrue).elim), mul_one]
        · intro T hT hnot
          have hTGl : T ⊆ Gl := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hPlT : Pl ⊆ T := (Finset.mem_filter.mp hT).2.1
          have hnot_sub : ¬ T ⊆ Pstarl := fun hTPstar ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTPstar, hPlT⟩)
          have hnot_true : ¬ (∀ g ∈ T, frozenGateEval c P g a b = true) := fun htrue ↦
            hnot_sub ((hT_iff T hTGl).mp htrue)
          simp [hnot_true]
      rw [hfilt, sum_filter_powerset_neg_one_pow hsub,
        ite_eq_right_iff.mpr (fun h ↦ (hne_l₀ h).elim)]
    · refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTGl : T ⊆ Gl := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hPlT : Pl ⊆ T := (Finset.mem_filter.mp hT).2.1
      have hnot : ¬ (∀ g ∈ T, frozenGateEval c P g a b = true) := fun htrue ↦
        hsub (hPlT.trans ((hT_iff T hTGl).mp htrue))
      simp [hnot]

end Claim8

/-! ### Theorem 1 / Theorem 6: Communication Matrix Rank Bound -/

section MainLowerBound

/-- Bound the number of subsets of `s` of size at most `k` by `∑ j ≤ k, C(|s|, j)`. -/
private theorem card_powerset_card_le {α : Type*} (s : Finset α) (k : ℕ) :
    (s.powerset.filter fun T ↦ T.card ≤ k).card ≤ ∑ j ∈ Finset.range (k + 1), s.card.choose j := by
  classical
  have hpart :
      s.powerset.filter (fun T ↦ T.card ≤ k) =
        (Finset.range (k + 1)).biUnion fun j ↦ s.powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hT, hc⟩ ↦ ⟨T.card, hc, hT, rfl⟩, fun ⟨j, hj, hT, hc⟩ ↦ ⟨hT, hc ▸ hj⟩⟩
  rw [hpart]
  exact (Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun j _ ↦ by rw [Finset.card_powersetCard])

/-- Rank bound on `levelInclusionExclusion` at any level `l` via Claim 7 and Fact 1(i). -/
private theorem rank_levelInclusionExclusion_le (K : Type*) [Field K] {n e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (hw : HasIntWeightsLe c.program w) (P : Finset (Fin c.size))
    (l : Fin (c.program.depths g_clf)) :
    (levelInclusionExclusion K c g_clf P l e).rank ≤
      (∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
        (2 * n * w + 1) ^ min e c.size := by
  classical
  let Gl := levelGates c g_clf l
  let Pl := P ∩ Gl
  let fam := Gl.powerset.filter fun T ↦ Pl ⊆ T ∧ T.card ≤ e
  have hrank :
      (levelInclusionExclusion K c g_clf P l e).rank ≤
        ∑ T ∈ fam, (conjunctionMatrix K T (frozenGateEval c P)).rank := by
    unfold levelInclusionExclusion
    refine (rank_finset_sum_le fam _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
    exact Matrix.rank_smul_le _ _
  have hterm : ∀ T ∈ fam,
      (conjunctionMatrix K T (frozenGateEval c P)).rank ≤ (2 * n * w + 1) ^ min e c.size := by
    intro T hT
    have hT_card_e : T.card ≤ e := (Finset.mem_filter.mp hT).2.2
    have hT_card_s : T.card ≤ c.size := (Finset.card_le_univ T).trans_eq (Fintype.card_fin c.size)
    have hT_min : T.card ≤ min e c.size := le_min hT_card_e hT_card_s
    choose wx hwx_abs hwx_eq using fun g (i : Fin n) ↦
      hw.inputWeight_int g ((inputSplit n).symm (.inl i))
    let wy : Fin c.size → Fin n → ℝ := fun g i ↦
      WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inr i))
    let θ : Fin c.size → ℝ := fun g ↦
      (c.program.lines g).op.threshold -
        ∑ h ∈ P.filter (fun h ↦ c.program.depths h < c.program.depths g),
          WeightedThreshold.gateWeight c.program g h
    have hconj_eq :
        conjunctionMatrix K T (frozenGateEval c P) =
          conjunctionMatrix K T fun g a b ↦
            decide (θ g ≤ (∑ i, (wx g i : ℝ) * (a i).toNat) +
              (∑ i, wy g i * (b i).toNat)) := by
      congr 1
      funext g a b
      rw [frozenGateEval_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      simp_rw [hwx_eq]
      rfl
    rw [hconj_eq]
    have hc7 := claim7_rank_conjunctionMatrix_le K T wx wy θ (fun g _ i ↦ hwx_abs g i)
    exact hc7.trans (Nat.pow_le_pow_right (by omega) hT_min)
  have hfam_card : fam.card ≤ ∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j := by
    have hsub : fam ⊆ (Finset.univ : Finset (Fin c.size)).powerset.filter
        fun T ↦ T.card ≤ min e c.size := by
      intro T hT
      have hTe : T.card ≤ e := (Finset.mem_filter.mp hT).2.2
      have hTs : T.card ≤ c.size := (Finset.card_le_univ T).trans_eq (Fintype.card_fin c.size)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), le_min hTe hTs⟩
    exact (Finset.card_le_card hsub).trans <| by
      simpa [Fintype.card_fin] using
        card_powerset_card_le (Finset.univ : Finset (Fin c.size)) (min e c.size)
  calc (levelInclusionExclusion K c g_clf P l e).rank
      ≤ ∑ T ∈ fam, (conjunctionMatrix K T (frozenGateEval c P)).rank := hrank
    _ ≤ ∑ _T ∈ fam, (2 * n * w + 1) ^ min e c.size := Finset.sum_le_sum hterm
    _ = fam.card * (2 * n * w + 1) ^ min e c.size := by simp
    _ ≤ (∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
          (2 * n * w + 1) ^ min e c.size := Nat.mul_le_mul_right _ hfam_card

/-- Rank bound on `levelInclusionExclusion` at the top level `l = d - 1` when `g_clf ∈ P` and
`1 ≤ e`: the family is the singleton `{{g_clf}}`, giving rank at most `2 * n * w + 1`. -/
private theorem rank_levelInclusionExclusion_top_le (K : Type*) [Field K] {n e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (he : 1 ≤ e) (hw : HasIntWeightsLe c.program w) (P : Finset (Fin c.size))
    (hgP : g_clf ∈ P) :
    (levelInclusionExclusion K c g_clf P
        ⟨c.program.depths g_clf - 1, Nat.sub_lt (c.program.depths_pos g_clf) Nat.zero_lt_one⟩
        e).rank ≤ 2 * n * w + 1 := by
  classical
  let ltop : Fin (c.program.depths g_clf) :=
    ⟨c.program.depths g_clf - 1, Nat.sub_lt (c.program.depths_pos g_clf) Nat.zero_lt_one⟩
  have hGtop : levelGates c g_clf ltop = {g_clf} := by
    rw [levelGates_eq]
    have hpos := c.program.depths_pos g_clf
    have hnot : ¬ (ltop.val + 1 < c.program.depths g_clf) := by dsimp [ltop]; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  have hPtop : P ∩ {g_clf} = {g_clf} := by
    ext x; simp [hgP]
  have hfam : ({g_clf} : Finset (Fin c.size)).powerset.filter
      (fun T ↦ {g_clf} ⊆ T ∧ T.card ≤ e) = {{g_clf}} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, _⟩; exact Finset.Subset.antisymm h1 h2
    · rintro rfl; exact ⟨Subset.rfl, Subset.rfl, by simpa using he⟩
  have heq :
      levelInclusionExclusion K c g_clf P ltop e =
        conjunctionMatrix K {g_clf} (frozenGateEval c P) := by
    ext a b
    rw [levelInclusionExclusion_apply, hGtop, hPtop, hfam]
    simp [conjunctionMatrix_apply]
  rw [heq]
  choose wx hwx_abs hwx_eq using fun g (i : Fin n) ↦
    hw.inputWeight_int g ((inputSplit n).symm (.inl i))
  let wy : Fin c.size → Fin n → ℝ := fun g i ↦
    WeightedThreshold.inputWeight c.program g ((inputSplit n).symm (.inr i))
  let θ : Fin c.size → ℝ := fun g ↦
    (c.program.lines g).op.threshold -
      ∑ h ∈ P.filter (fun h ↦ c.program.depths h < c.program.depths g),
        WeightedThreshold.gateWeight c.program g h
  have hconj_eq :
      conjunctionMatrix K {g_clf} (frozenGateEval c P) =
        conjunctionMatrix K {g_clf} fun g a b ↦
          decide (θ g ≤ (∑ i, (wx g i : ℝ) * (a i).toNat) + (∑ i, wy g i * (b i).toNat)) := by
    congr 1
    funext g a b
    rw [frozenGateEval_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    simp_rw [hwx_eq]
    rfl
  rw [hconj_eq]
  simpa using claim7_rank_conjunctionMatrix_le K {g_clf} wx wy θ (fun g _ i ↦ hwx_abs g i)

/-- Combined combinatorial rank bound (repaired Eq. (3) in integer binomial form): for any
threshold circuit `c` with output gate `g_clf` of depth `d_c = depths g_clf`, energy `≤ e`, and
integer weights `≤ w`, the rank of `M_C` over any field `K` is bounded by the exact binomial-sum
product. -/
private theorem rank_circuitCommMatrix_le_binomial (K : Type*) [Field K] {n e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (g_clf : Fin c.size)
    (hout : c.outputs 0 = .gate g_clf)
    (he1 : 1 ≤ e) (he : WeightedThreshold.gateActivity c.program ≤ e)
    (hw : HasIntWeightsLe c.program w) :
    (circuitCommMatrix K c).rank ≤
      (∑ j ∈ Finset.range (min (e - 1) c.size + 1), c.size.choose j) *
        (((∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
          (2 * n * w + 1) ^ min e c.size) ^ (c.program.depths g_clf - 1) * (2 * n * w + 1)) := by
  classical
  let P₁ : Finset (Finset (Fin c.size)) :=
    ((Finset.univ : Finset (BitString n × BitString n)).image
      fun ab ↦ activeProfile c g_clf ab.1 ab.2).filter fun P ↦ g_clf ∈ P
  have hMdecomp : circuitCommMatrix K c = ∑ P ∈ P₁, profileIndicatorMatrix K c g_clf P := by
    ext a b
    simp only [circuitCommMatrix_apply, thresholdCircuitOutput_eq_gate hout, Matrix.sum_apply,
      profileIndicatorMatrix_apply]
    by_cases hout1 : c.program.eval WeightedThreshold.interpretation
        (combineInputs a b) g_clf = true
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hout1).elim)]
      let P₀ := activeProfile c g_clf a b
      have hP₀_mem : P₀ ∈ P₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, ?_⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _), hout1⟩
      symm
      rw [Finset.sum_eq_single P₀]
      · simp [P₀]
      · intro P _ hne; simp [P₀, Ne.symm hne]
      · intro hnot; exact (hnot hP₀_mem).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hout1 h).elim)]
      symm
      refine Finset.sum_eq_zero fun P hP ↦ ?_
      have hgP : g_clf ∈ P := (Finset.mem_filter.mp hP).2
      have hne : activeProfile c g_clf a b ≠ P := fun heq ↦ by
        rw [← heq] at hgP
        exact hout1 (Finset.mem_filter.mp hgP).2
      simp [hne]
  have hP₁_card : P₁.card ≤ ∑ j ∈ Finset.range (min (e - 1) c.size + 1), c.size.choose j := by
    have hinj : Set.InjOn (fun P : Finset (Fin c.size) ↦ P.erase g_clf) (P₁ : Set _) := by
      intro P hP Q hQ heq
      dsimp only at heq
      have hgP : g_clf ∈ P := (Finset.mem_filter.mp hP).2
      have hgQ : g_clf ∈ Q := (Finset.mem_filter.mp hQ).2
      rw [← Finset.insert_erase hgP, ← Finset.insert_erase hgQ, heq]
    have hsub : P₁.image (fun P ↦ P.erase g_clf) ⊆
        (Finset.univ : Finset (Fin c.size)).powerset.filter
          fun T ↦ T.card ≤ min (e - 1) c.size := by
      intro T hT
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨himg, hgP⟩ := Finset.mem_filter.mp hP
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp himg
      have hact : BitString.weight (c.program.eval WeightedThreshold.interpretation
          (combineInputs a b)) ≤ e :=
        (WeightedThreshold.gateActivity_le_iff c.program).mp he (combineInputs a b)
      have hP_card : (activeProfile c g_clf a b).card ≤ e := by
        have hsub' : activeProfile c g_clf a b ⊆ Finset.univ.filter fun g : Fin c.size ↦
            c.program.eval WeightedThreshold.interpretation (combineInputs a b) g = true :=
          fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
        exact (Finset.card_le_card hsub').trans hact
      have herase_e : ((activeProfile c g_clf a b).erase g_clf).card ≤ e - 1 := by
        have hce : ((activeProfile c g_clf a b).erase g_clf).card =
            (activeProfile c g_clf a b).card - 1 := Finset.card_erase_of_mem hgP
        omega
      have herase_s : ((activeProfile c g_clf a b).erase g_clf).card ≤ c.size :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin c.size)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), le_min herase_e herase_s⟩
    calc P₁.card = (P₁.image fun P ↦ P.erase g_clf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin c.size)).powerset.filter
            fun T ↦ T.card ≤ min (e - 1) c.size).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (min (e - 1) c.size + 1), c.size.choose j := by
          simpa [Fintype.card_fin] using
            card_powerset_card_le (Finset.univ : Finset (Fin c.size)) (min (e - 1) c.size)
  have hP_rank : ∀ P ∈ P₁,
      (profileIndicatorMatrix K c g_clf P).rank ≤
        ((∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
          (2 * n * w + 1) ^ min e c.size) ^ (c.program.depths g_clf - 1) * (2 * n * w + 1) := by
    intro P hP
    obtain ⟨himg, hgP⟩ := Finset.mem_filter.mp hP
    obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp himg
    have hP_sub : activeProfile c g_clf a b ⊆ relevantGates c g_clf :=
      Finset.filter_subset _ _
    have hP_card : (activeProfile c g_clf a b).card ≤ e := by
      have hact := (WeightedThreshold.gateActivity_le_iff c.program).mp he (combineInputs a b)
      have hsub' : activeProfile c g_clf a b ⊆ Finset.univ.filter fun g : Fin c.size ↦
          c.program.eval WeightedThreshold.interpretation (combineInputs a b) g = true :=
        fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩
      exact (Finset.card_le_card hsub').trans hact
    rw [claim8_profileIndicator_eq_hadamardList K c g_clf he _ hP_sub hP_card]
    refine (rank_hadamardList_le _).trans ?_
    rw [List.map_ofFn, List.prod_ofFn]
    let d_c := c.program.depths g_clf
    have hd_pos : 0 < d_c := c.program.depths_pos g_clf
    let B := (∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
      (2 * n * w + 1) ^ min e c.size
    let ltop : Fin d_c := ⟨d_c - 1, Nat.sub_lt hd_pos Nat.zero_lt_one⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ltop), mul_comm]
    refine Nat.mul_le_mul ?_ ?_
    · calc ∏ l ∈ Finset.univ.erase ltop,
              (levelInclusionExclusion K c g_clf (activeProfile c g_clf a b) l e).rank
          ≤ ∏ _l ∈ Finset.univ.erase ltop, B :=
            Finset.prod_le_prod fun l _ ↦
              rank_levelInclusionExclusion_le K c g_clf hw _ l
        _ = B ^ (Finset.univ.erase ltop).card := Finset.prod_const B
        _ = B ^ (d_c - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ltop), Finset.card_fin]
    · exact rank_levelInclusionExclusion_top_le K c g_clf he1 hw _ hgP
  rw [hMdecomp]
  calc (∑ P ∈ P₁, profileIndicatorMatrix K c g_clf P).rank
      ≤ ∑ P ∈ P₁, (profileIndicatorMatrix K c g_clf P).rank := rank_finset_sum_le P₁ _
    _ ≤ ∑ _P ∈ P₁,
          (((∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
            (2 * n * w + 1) ^ min e c.size) ^ (c.program.depths g_clf - 1) * (2 * n * w + 1)) :=
        Finset.sum_le_sum hP_rank
    _ = P₁.card *
          (((∑ j ∈ Finset.range (min e c.size + 1), c.size.choose j) *
            (2 * n * w + 1) ^ min e c.size) ^ (c.program.depths g_clf - 1) * (2 * n * w + 1)) := by
        simp
    _ ≤ _ := Nat.mul_le_mul_right _ hP₁_card

/-- Arithmetic step converting the repaired binomial bound into
`2 * rk(M_C) ≤ (s * n * w) ^ (e * d)` for `1 ≤ n`, `2 ≤ s, d`, `10 ≤ e`, `1 ≤ w`. -/
private theorem two_mul_binomial_bound_le {n s d e w sc dc : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsc : sc ≤ s) (hdc : dc ≤ d) :
    2 * ((∑ j ∈ Finset.range (min (e - 1) sc + 1), sc.choose j) *
      (((∑ j ∈ Finset.range (min e sc + 1), sc.choose j) *
        (2 * n * w + 1) ^ min e sc) ^ (dc - 1) * (2 * n * w + 1))) ≤
      (s * n * w) ^ (e * d) := by
  have hnw_pos : 1 ≤ n * w := Nat.mul_pos hn hw
  have h2nw : 2 * n * w + 1 ≤ 3 * (n * w) := by nlinarith
  have hsc_mono : ∀ k, ∑ j ∈ Finset.range (min k sc + 1), sc.choose j ≤
      ∑ j ∈ Finset.range (min k s + 1), s.choose j := fun k ↦ by
    have hsub : Finset.range (min k sc + 1) ⊆ Finset.range (min k s + 1) :=
      Finset.range_mono (Nat.succ_le_succ (min_le_min_left k hsc))
    calc ∑ j ∈ Finset.range (min k sc + 1), sc.choose j
        ≤ ∑ j ∈ Finset.range (min k sc + 1), s.choose j :=
          Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hsc
      _ ≤ ∑ j ∈ Finset.range (min k s + 1), s.choose j :=
          Finset.sum_le_sum_of_subset hsub
  have h1_mono :
      ((∑ j ∈ Finset.range (min (e - 1) sc + 1), sc.choose j) *
        (((∑ j ∈ Finset.range (min e sc + 1), sc.choose j) *
          (2 * n * w + 1) ^ min e sc) ^ (dc - 1) * (2 * n * w + 1))) ≤
      ((∑ j ∈ Finset.range (min (e - 1) s + 1), s.choose j) *
        (((∑ j ∈ Finset.range (min e s + 1), s.choose j) *
          (2 * n * w + 1) ^ min e s) ^ (d - 1) * (2 * n * w + 1))) := by
    refine Nat.mul_le_mul (hsc_mono (e - 1)) (Nat.mul_le_mul_right _ ?_)
    have hbase : 1 ≤ (∑ j ∈ Finset.range (min e s + 1), s.choose j) *
        (2 * n * w + 1) ^ min e s := by
      have hsum1 : 1 ≤ ∑ j ∈ Finset.range (min e s + 1), s.choose j :=
        (by simp : 1 ≤ s.choose 0).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
      exact Nat.mul_pos hsum1 (Nat.pow_pos (by omega))
    calc ((∑ j ∈ Finset.range (min e sc + 1), sc.choose j) *
            (2 * n * w + 1) ^ min e sc) ^ (dc - 1)
        ≤ ((∑ j ∈ Finset.range (min e s + 1), s.choose j) *
            (2 * n * w + 1) ^ min e s) ^ (dc - 1) :=
          Nat.pow_le_pow_left
            (Nat.mul_le_mul (hsc_mono e)
              (Nat.pow_le_pow_right (by omega) (min_le_min_left e hsc))) _
      _ ≤ ((∑ j ∈ Finset.range (min e s + 1), s.choose j) *
            (2 * n * w + 1) ^ min e s) ^ (d - 1) :=
          Nat.pow_le_pow_right hbase (by omega)
  refine (Nat.mul_le_mul_left 2 h1_mono).trans ?_
  by_cases hes : e ≤ s
  · rw [min_eq_left (by omega : e - 1 ≤ s), min_eq_left hes]
    suffices hreal :
        (2 : ℝ) * ((∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) *
          (((∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) *
            ((2 * n * w + 1 : ℕ) : ℝ) ^ e) ^ (d - 1) * ((2 * n * w + 1 : ℕ) : ℝ))) ≤
          (((s * n * w : ℕ) : ℝ)) ^ (e * d) by
      exact_mod_cast hreal
    have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have hnw_r : (1 : ℝ) ≤ (n * w : ℕ) := by exact_mod_cast hnw_pos
    have h2nw_r : ((2 * n * w + 1 : ℕ) : ℝ) ≤ 3 * ((n * w : ℕ) : ℝ) := by exact_mod_cast h2nw
    have hsum_e1 : (∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) ≤
        ((s : ℝ) / 3) ^ (e - 1) := by
      refine (Cslib.sum_choose_le_exp_one_mul_div_pow (by omega : e - 1 ≤ s)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ (e - 1)
      have he9 : (9 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ e - 1)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hsum_e : (∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) ≤
        (3 * (s : ℝ) / 10) ^ e := by
      refine (Cslib.sum_choose_le_exp_one_mul_div_pow hes).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ e
      have he10 : (10 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
      nlinarith
    have hfactor :
        (∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) * ((2 * n * w + 1 : ℕ) : ℝ) ^ e ≤
          (((s * n * w : ℕ) : ℝ)) ^ e := by
      calc (∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) * ((2 * n * w + 1 : ℕ) : ℝ) ^ e
          ≤ (3 * (s : ℝ) / 10) ^ e * (3 * ((n * w : ℕ) : ℝ)) ^ e :=
            mul_le_mul hsum_e (pow_le_pow_left₀ (by positivity) h2nw_r e) (by positivity)
              (by positivity)
        _ = ((9 / 10 : ℝ) * ((s * n * w : ℕ) : ℝ)) ^ e := by
            rw [← mul_pow]; congr 1; push_cast; ring
        _ ≤ (((s * n * w : ℕ) : ℝ)) ^ e := by
            refine pow_le_pow_left₀ (by positivity) ?_ e
            nlinarith [show (0 : ℝ) ≤ ((s * n * w : ℕ) : ℝ) by positivity]
    have hhead :
        (2 : ℝ) * ((∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) *
          ((2 * n * w + 1 : ℕ) : ℝ)) ≤ (((s * n * w : ℕ) : ℝ)) ^ e := by
      have h3pow : (6 : ℝ) ≤ (3 : ℝ) ^ (e - 1) := by
        have h9 : (6 : ℝ) ≤ (3 : ℝ) ^ (9 : ℕ) := by norm_num
        exact h9.trans (pow_le_pow_right₀ (by norm_num) (by omega : 9 ≤ e - 1))
      have h1 : (2 : ℝ) * (((s : ℝ) / 3) ^ (e - 1) * (3 * ((n * w : ℕ) : ℝ))) ≤
          (s : ℝ) ^ (e - 1) * ((n * w : ℕ) : ℝ) := by
        rw [div_pow]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (e - 1) := by positivity
        have hmul : (2 : ℝ) * ((s : ℝ) ^ (e - 1) / (3 : ℝ) ^ (e - 1) *
            (3 * ((n * w : ℕ) : ℝ))) =
            ((6 : ℝ) / (3 : ℝ) ^ (e - 1)) * ((s : ℝ) ^ (e - 1) * ((n * w : ℕ) : ℝ)) := by ring
        rw [hmul]
        have hfrac : (6 : ℝ) / (3 : ℝ) ^ (e - 1) ≤ 1 := (div_le_one h3pos).mpr h3pow
        nlinarith [show (0 : ℝ) ≤ (s : ℝ) ^ (e - 1) * ((n * w : ℕ) : ℝ) by positivity]
      have h2 : (s : ℝ) ^ (e - 1) * ((n * w : ℕ) : ℝ) ≤ (((s * n * w : ℕ) : ℝ)) ^ e := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
        have hsp : (s : ℝ) ^ (e - 1) ≤ (s : ℝ) ^ e :=
          pow_le_pow_right₀ hs1 (by omega)
        have hnwp : ((n * w : ℕ) : ℝ) ≤ ((n * w : ℕ) : ℝ) ^ e := by
          simpa using pow_le_pow_right₀ hnw_r (by omega : 1 ≤ e)
        have hcast : (((s * n * w : ℕ) : ℝ)) ^ e = (s : ℝ) ^ e * ((n * w : ℕ) : ℝ) ^ e := by
          rw [← mul_pow]; congr 1; push_cast; ring
        rw [hcast]
        exact mul_le_mul hsp hnwp (by positivity) (by positivity)
      calc (2 : ℝ) * ((∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) *
              ((2 * n * w + 1 : ℕ) : ℝ))
          ≤ (2 : ℝ) * (((s : ℝ) / 3) ^ (e - 1) * (3 * ((n * w : ℕ) : ℝ))) := by gcongr
        _ ≤ (s : ℝ) ^ (e - 1) * ((n * w : ℕ) : ℝ) := h1
        _ ≤ (((s * n * w : ℕ) : ℝ)) ^ e := h2
    calc (2 : ℝ) * ((∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) *
            (((∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) *
              ((2 * n * w + 1 : ℕ) : ℝ) ^ e) ^ (d - 1) * ((2 * n * w + 1 : ℕ) : ℝ)))
        = ((2 : ℝ) * ((∑ j ∈ Finset.range ((e - 1) + 1), (s.choose j : ℝ)) *
            ((2 * n * w + 1 : ℕ) : ℝ))) *
          ((∑ j ∈ Finset.range (e + 1), (s.choose j : ℝ)) *
            ((2 * n * w + 1 : ℕ) : ℝ) ^ e) ^ (d - 1) := by ring
      _ ≤ (((s * n * w : ℕ) : ℝ)) ^ e * ((((s * n * w : ℕ) : ℝ)) ^ e) ^ (d - 1) := by
          refine mul_le_mul hhead (pow_le_pow_left₀ (by positivity) hfactor (d - 1))
            (by positivity) (by positivity)
      _ = (((s * n * w : ℕ) : ℝ)) ^ (e * d) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          cases d with
          | zero => omega
          | succ d' => simp [Nat.mul_succ, Nat.add_comm]
  · push Not at hes
    have hmin1 : min (e - 1) s = s := min_eq_right (by omega)
    have hmin2 : min e s = s := min_eq_right (by omega)
    rw [hmin1, hmin2, Nat.sum_range_choose]
    have h6_base : 2 ^ s * (2 * n * w + 1) ^ s ≤ (6 * (n * w)) ^ s := by
      calc 2 ^ s * (2 * n * w + 1) ^ s
          = (2 * (2 * n * w + 1)) ^ s := (Nat.mul_pow 2 _ s).symm
        _ ≤ (6 * (n * w)) ^ s := Nat.pow_le_pow_left (by nlinarith) s
    have h3nw_pos : 1 ≤ 3 * (n * w) := by omega
    have hs1 : 1 ≤ s := by omega
    have h3nw_pow : 3 * (n * w) ≤ (3 * (n * w)) ^ s := by
      simpa using Nat.pow_le_pow_right h3nw_pos hs1
    have h2s_6 : 2 ^ s * (2 * n * w + 1) ≤ (6 * (n * w)) ^ s := by
      calc 2 ^ s * (2 * n * w + 1)
          ≤ 2 ^ s * (3 * (n * w)) ^ s := Nat.mul_le_mul_left _ (h2nw.trans h3nw_pow)
        _ = (6 * (n * w)) ^ s := by rw [← Nat.mul_pow]; congr 1; ring
    have h6_all :
        2 ^ s * ((2 ^ s * (2 * n * w + 1) ^ s) ^ (d - 1) * (2 * n * w + 1)) ≤
          (6 * (n * w)) ^ (s * d) := by
      calc 2 ^ s * ((2 ^ s * (2 * n * w + 1) ^ s) ^ (d - 1) * (2 * n * w + 1))
          = (2 ^ s * (2 * n * w + 1)) * (2 ^ s * (2 * n * w + 1) ^ s) ^ (d - 1) := by ring
        _ ≤ (6 * (n * w)) ^ s * ((6 * (n * w)) ^ s) ^ (d - 1) :=
            Nat.mul_le_mul h2s_6 (Nat.pow_le_pow_left h6_base (d - 1))
        _ = (6 * (n * w)) ^ (s * d) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            cases d with
            | zero => omega
            | succ d' => simp [Nat.mul_succ, Nat.add_comm]
    have h2_6sd : 2 * 6 ^ (s * d) ≤ s ^ (e * d) := by
      by_cases hs6 : 6 ≤ s
      · have hexp_le : s * d + 1 ≤ e * d := by nlinarith
        calc 2 * 6 ^ (s * d) ≤ 6 * 6 ^ (s * d) := Nat.mul_le_mul_right _ (by decide)
          _ = 6 ^ (s * d + 1) := by rw [pow_succ']
          _ ≤ 6 ^ (e * d) := Nat.pow_le_pow_right (by decide) hexp_le
          _ ≤ s ^ (e * d) := Nat.pow_le_pow_left hs6 (e * d)
      · have hsmall : 2 * 6 ^ s ≤ s ^ 10 := by
          interval_cases s <;> decide
        have h2d : 2 ≤ 2 ^ d := by
          have hd1 : 1 ≤ d := by omega
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hd1
        calc 2 * 6 ^ (s * d)
            = 2 * (6 ^ s) ^ d := by rw [pow_mul]
          _ ≤ 2 ^ d * (6 ^ s) ^ d := Nat.mul_le_mul_right _ h2d
          _ = (2 * 6 ^ s) ^ d := (Nat.mul_pow 2 _ d).symm
          _ ≤ (s ^ 10) ^ d := Nat.pow_le_pow_left hsmall d
          _ = s ^ (10 * d) := by rw [← pow_mul]
          _ ≤ s ^ (e * d) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d he)
    calc 2 * (2 ^ s * ((2 ^ s * (2 * n * w + 1) ^ s) ^ (d - 1) * (2 * n * w + 1)))
        ≤ 2 * (6 * (n * w)) ^ (s * d) := Nat.mul_le_mul_left 2 h6_all
      _ = (2 * 6 ^ (s * d)) * (n * w) ^ (s * d) := by rw [Nat.mul_pow]; ring
      _ ≤ s ^ (e * d) * (n * w) ^ (e * d) :=
          Nat.mul_le_mul h2_6sd (Nat.pow_le_pow_right hnw_pos (Nat.mul_le_mul_right d hes.le))
      _ = (s * n * w) ^ (e * d) := by rw [← Nat.mul_pow, Nat.mul_assoc]

/-- **Strong integer rank bound (Theorem 1 / Theorem 6 core)**: over any field `K`, any threshold
circuit `c` on `2n` inputs (`1 ≤ n`) of size `≤ s`, depth `≤ d`, energy `≤ e`, and integer
weights `≤ w` (`2 ≤ s, d`, `10 ≤ e`, `1 ≤ w`) satisfies `2 * rk(M_C) ≤ (s * n * w) ^ (e * d)`.
This includes the case where `c.outputs 0` is an input wire (rank `≤ 1`) as well as a gate wire. -/
theorem two_mul_rank_circuitCommMatrix_le (K : Type*) [Field K] {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w) :
    2 * (circuitCommMatrix K c).rank ≤ (s * n * w) ^ (e * d) := by
  cases hout : c.outputs 0 with
  | input i =>
    have hrank1 : (circuitCommMatrix K c).rank ≤ 1 := by
      rcases hsplit : inputSplit n i with ix | iy
      · let u : BitString n → K := fun a ↦ if a ix then 1 else 0
        have hmat : circuitCommMatrix K c = Matrix.vecMulVec u (fun _ ↦ 1) := by
          ext a b
          simp only [circuitCommMatrix_apply, thresholdCircuitOutput_eq_input hout,
            combineInputs_apply, hsplit, Sum.elim_inl, Matrix.vecMulVec_apply, u, mul_one]
        rw [hmat]
        exact Matrix.rank_vecMulVec_le _ _
      · let v : BitString n → K := fun b ↦ if b iy then 1 else 0
        have hmat : circuitCommMatrix K c = Matrix.vecMulVec (fun _ ↦ 1) v := by
          ext a b
          simp only [circuitCommMatrix_apply, thresholdCircuitOutput_eq_input hout,
            combineInputs_apply, hsplit, Sum.elim_inr, Matrix.vecMulVec_apply, v, one_mul]
        rw [hmat]
        exact Matrix.rank_vecMulVec_le _ _
    have hsnw : 2 ≤ s * n * w := by
      have hnw : 1 ≤ n * w := Nat.mul_pos hn hw
      have hmul : 2 * 1 ≤ s * (n * w) := Nat.mul_le_mul hs hnw
      linarith [Nat.mul_assoc s n w]
    have hsnw1 : 1 ≤ s * n * w := by omega
    have hed1 : 1 ≤ e * d := by nlinarith
    have h2le : 2 ≤ (s * n * w) ^ (e * d) :=
      hsnw.trans (by simpa using Nat.pow_le_pow_right hsnw1 hed1)
    omega
  | gate g_clf =>
    have hdc : c.program.depths g_clf ≤ d :=
      (program_depths_le_circuit_depth_of_output_eq_gate c hout).trans hdepth
    have hbin := rank_circuitCommMatrix_le_binomial K c g_clf hout (by omega) henergy hweight
    exact (Nat.mul_le_mul_left 2 hbin).trans
      (two_mul_binomial_bound_le hn hs hd he hw hsize hdc)

/-- **Theorem 6 (field-general form)**: over any field `K`, a threshold circuit `c` on `2n` inputs
(`1 ≤ n`) of size `≤ s`, depth `≤ d`, energy `≤ e`, and integer weights `≤ w` (`2 ≤ s, d`,
`10 ≤ e`, `1 ≤ w`) satisfies `log₂(rk(M_C)) ≤ e * d * (log₂ s + log₂ w + log₂ n)`. -/
theorem theorem6_rank_log_bound_field (K : Type*) [Field K] {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w) :
    Real.logb 2 ((circuitCommMatrix K c).rank : ℝ) ≤
      (e * d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg :
      0 ≤ (e * d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) := by
    have hls : 0 ≤ Real.logb 2 (s : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
    have hlw : 0 ≤ Real.logb 2 (w : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hw)
    have hln : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
    positivity
  rcases Nat.eq_zero_or_pos (circuitCommMatrix K c).rank with hr0 | hrpos
  · rw [hr0, Nat.cast_zero, Real.logb_zero]
    exact hlog_nonneg
  · have hbound := two_mul_rank_circuitCommMatrix_le K c hn hs hd he hw hsize hdepth henergy hweight
    have hr_le : ((circuitCommMatrix K c).rank : ℝ) ≤ ((s : ℝ) * (n : ℝ) * (w : ℝ)) ^ (e * d) := by
      have h1 : (circuitCommMatrix K c).rank ≤ (s * n * w) ^ (e * d) := by omega
      exact_mod_cast h1
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast hrpos : (0 : ℝ) < ((circuitCommMatrix K c).rank : ℝ)) hr_le
    rw [Real.logb_pow, Real.logb_mul (by positivity) hw_pos.ne',
      Real.logb_mul hs_pos.ne' hn_pos.ne', Nat.cast_mul] at hlog
    linarith

/-- **Theorem 1 / Theorem 6 (over `F_2`)**: if a threshold circuit `c` on `2n` variables (`1 ≤ n`)
has size `≤ s`, depth `≤ d`, energy `≤ e`, and integer weights `≤ w` with `2 ≤ s, d`, `10 ≤ e`,
`1 ≤ w`, then `log₂(rk_{F_2}(M_C)) ≤ e * d * (log₂ s + log₂ w + log₂ n)`. -/
theorem theorem1_rank_log_bound {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w) :
    Real.logb 2 ((circuitCommMatrix (ZMod 2) c).rank : ℝ) ≤
      (e * d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) :=
  theorem6_rank_log_bound_field (ZMod 2) c hn hs hd he hw hsize hdepth henergy hweight

/-! ### Corollaries 9 and 10: Lower Bounds for `CD_n` and `EQ_n` -/

/-- Helper rearranging `n ≤ e * d * (log₂ s + log₂ w + log₂ n)` into
`2 ^ (n / (e * d)) / (n * w) ≤ s`. -/
private theorem size_lower_bound_of_log_ineq {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (h : (n : ℝ) ≤ (e * d : ℝ) *
      (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ))) :
    (2 : ℝ) ^ ((n : ℝ) / ((e * d : ℕ) : ℝ)) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hed_pos : (0 : ℝ) < ((e * d : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < e * d)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_sum :
      Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ) =
        Real.logb 2 ((s : ℝ) * (n : ℝ) * (w : ℝ)) := by
    rw [Real.logb_mul (by positivity) hw_pos.ne', Real.logb_mul hs_pos.ne' hn_pos.ne']
    ring
  have hdiv : (n : ℝ) / ((e * d : ℕ) : ℝ) ≤ Real.logb 2 ((s : ℝ) * (n : ℝ) * (w : ℝ)) := by
    rw [div_le_iff₀ hed_pos, ← hlog_sum]
    push_cast
    linarith
  have hrpow := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hdiv
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Corollary 9**: any threshold circuit `c` of size `≤ s`, depth `≤ d`, energy `≤ e`, and
integer weights `≤ w` (`1 ≤ n`, `2 ≤ s, d`, `10 ≤ e`, `1 ≤ w`) computing `CD_n` satisfies
`n ≤ e * d * (log₂ s + log₂ w + log₂ n)`. Holds verbatim despite `rk(M_{CD_n}) = 2^n - 1` because
`2 * (2^n - 1) ≥ 2^n` for `1 ≤ n` and `2 * rk(M_C) ≤ (s * n * w)^(e * d)`. -/
theorem cor9_cd_lower_bound {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w)
    (hcomp : ComputesTwoPart c (coincidenceDetection n)) :
    (n : ℝ) ≤ (e * d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbound := two_mul_rank_circuitCommMatrix_le (ZMod 2) c hn hs hd he hw
    hsize hdepth henergy hweight
  rw [circuitCommMatrix_eq_of_computes hcomp, cor5_rank_coincidenceDetectionMatrix_zmod2] at hbound
  have h2pow : 2 ^ n ≤ (s * n * w) ^ (e * d) := by
    have hpow2 : 2 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    omega
  have hreal : (2 : ℝ) ^ n ≤ ((s : ℝ) * (n : ℝ) * (w : ℝ)) ^ (e * d) := by
    exact_mod_cast h2pow
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (by positivity : (0 : ℝ) < 2 ^ n) hreal
  rw [Real.logb_two_pow, Real.logb_pow, Real.logb_mul (by positivity) hw_pos.ne',
    Real.logb_mul hs_pos.ne' hn_pos.ne', Nat.cast_mul] at hlog
  linarith

/-- **Corollary 9 (rearranged size lower bound)**: `2 ^ (n / (e * d)) / (n * w) ≤ s` for any
threshold circuit computing `CD_n`. -/
theorem cor9_cd_size_lower_bound {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w)
    (hcomp : ComputesTwoPart c (coincidenceDetection n)) :
    (2 : ℝ) ^ ((n : ℝ) / ((e * d : ℕ) : ℝ)) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) :=
  size_lower_bound_of_log_ineq hn hs hd he hw
    (cor9_cd_lower_bound c hn hs hd he hw hsize hdepth henergy hweight hcomp)

/-- **Corollary 10**: any threshold circuit `c` of size `≤ s`, depth `≤ d`, energy `≤ e`, and
integer weights `≤ w` (`1 ≤ n`, `2 ≤ s, d`, `10 ≤ e`, `1 ≤ w`) computing `EQ_n` satisfies
`n ≤ e * d * (log₂ s + log₂ w + log₂ n)`. -/
theorem cor10_eq_lower_bound {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w)
    (hcomp : ComputesTwoPart c (equalityFun n)) :
    (n : ℝ) ≤ (e * d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) := by
  have h1 := theorem1_rank_log_bound c hn hs hd he hw hsize hdepth henergy hweight
  rw [circuitCommMatrix_eq_of_computes hcomp, rank_equalityMatrix_zmod2] at h1
  have hpow : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  linarith

/-- **Corollary 10 (rearranged size lower bound)**: `2 ^ (n / (e * d)) / (n * w) ≤ s` for any
threshold circuit computing `EQ_n`. -/
theorem cor10_eq_size_lower_bound {n s d e w : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : WeightedThreshold.gateActivity c.program ≤ e)
    (hweight : HasIntWeightsLe c.program w)
    (hcomp : ComputesTwoPart c (equalityFun n)) :
    (2 : ℝ) ^ ((n : ℝ) / ((e * d : ℕ) : ℝ)) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) :=
  size_lower_bound_of_log_ineq hn hs hd he hw
    (cor10_eq_lower_bound c hn hs hd he hw hsize hdepth henergy hweight hcomp)

end MainLowerBound

end Papers.lipics_mfcs_2023_85
