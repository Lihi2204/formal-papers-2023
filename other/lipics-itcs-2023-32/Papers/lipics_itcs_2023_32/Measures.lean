module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import Papers.lipics_itcs_2023_32.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Measures for Certificate Games

This module formalizes Section 3 and the auxiliary measures of *Certificate Games*
(Chakraborty, Gál, Laplante, Mittal, Sunny, ITCS 2023):

- **Definition 10**: Positive adversary bound, Minimax formulation (`minimaxAdversary`, `MM(f)`).
- **Definition 11**: Certificate complexity (`certificateComplexity`, `certificateComplexityZero`,
  `certificateComplexityOne`), reusing `Cslib.QueryComplexity.certificateComplexity` and
  `Cslib.QueryComplexity.certificateComplexityFor`.
- **Definition 12**: Fractional certificate complexity (`fractionalCertificateAt`,
  `fractionalCertificate`, `FC(f)`) and its equivalent ratio formulation
  (`fractionalCertificate_eq_ratio`).
- **Definition 13**: Expectational certificate complexity (`expectationalCertificate`, `EC(f)`).
- **Definition 24**: Classical adversary bound (`classicalAdversary`, `CMM(f)`).
- **Partial randomized query complexity** (`partialRandomizedComplexity`) agreeing with
  `Cslib.QueryComplexity.randomizedComplexity` on total Boolean functions.
- **Sabotage complexity** (`sabotageComplexity`, `RS(f)`).
- Structural inequalities for total Boolean functions:
  - `fractionalCertificate_le_expectationalCertificate` (`FC ≤ EC`)
  - `expectationalCertificate_le_certificateComplexity` (`EC ≤ C`)
  - `expectationalCertificate_le_max_fcZero_certOne` (`EC ≤ max(FC⁰, C¹)`)
  - `expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity` (`EC ≤ 2 · FC · √s`)
  - `certificateComplexity_le_zeroErrorComplexity` (`C ≤ R₀`)
  - `sensitivity_le_fractionalCertificate` (`s ≤ FC`)
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Cslib.QueryComplexity Convexity Finset Function
open scoped BigOperators NNReal

/-! ## Positive adversary method, Minimax formulation (Definition 10) -/

/-- Pairwise adversary score `∑_{i : x_i ≠ y_i} √(p_{x,i} p_{y,i})`. -/
@[expose] noncomputable def minimaxPairScore {n : ℕ} {f : PartialBooleanFunction n}
    (p : DefinedInputs f → Fin n → ℝ) (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ i : Fin n,
    if x.1 i ≠ y.1 i then Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i) else 0

/-- Reciprocal of `MM(f)`: `sup_p inf_{x, y} ∑_{i : x_i ≠ y_i} √(p_{x,i} p_{y,i})`. -/
@[expose] noncomputable def minimaxAdversaryVal {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ minimaxPairScore p x y}

/-- **Definition 10 (Positive adversary method, Minimax formulation)**:
`MM(f) = min_p max_{x, y} 1 / ∑_{i : x_i ≠ y_i} √(p_{x,i} p_{y,i})`. -/
@[expose] noncomputable def minimaxAdversary {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (minimaxAdversaryVal f)⁻¹

theorem minimaxAdversaryVal_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < minimaxAdversaryVal f := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  let p : DefinedInputs f → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹
  have hp : IsPrivateStrategy f p :=
    ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [p, hn_pos.ne']⟩
  have hmem : (n : ℝ)⁻¹ ∈
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ minimaxPairScore p x y} := by
    refine ⟨p, hp, fun x y => ?_⟩
    obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
    unfold minimaxPairScore
    calc (n : ℝ)⁻¹ = Real.sqrt ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) :=
          (Real.sqrt_mul_self (inv_nonneg.2 hn_pos.le)).symm
      _ = if x.1 i ≠ y.1 i then Real.sqrt (p (zeroToDefined x) i * p (oneToDefined y) i) else 0 :=
          by simp [p, hi]
      _ ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then
            Real.sqrt (p (zeroToDefined x) j * p (oneToDefined y) j) else 0 :=
          Finset.single_le_sum (f := fun j => if x.1 j ≠ y.1 j then
            Real.sqrt (p (zeroToDefined x) j * p (oneToDefined y) j) else 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  have hbdd : BddAbove
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ minimaxPairScore p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨q, hq, hle⟩
    calc ω ≤ minimaxPairScore q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ i : Fin n, Real.sqrt (q (zeroToDefined x₀) i * q (oneToDefined y₀) i) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]
      _ ≤ ∑ i : Fin n, (q (zeroToDefined x₀) i + q (oneToDefined y₀) i) / 2 :=
          Finset.sum_le_sum fun i _ => by
            have ha := hq.1 (zeroToDefined x₀) i
            have hb := hq.1 (oneToDefined y₀) i
            have hsq : Real.sqrt (q (zeroToDefined x₀) i * q (oneToDefined y₀) i) ^ 2 ≤
                ((q (zeroToDefined x₀) i + q (oneToDefined y₀) i) / 2) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg ha hb)]
              nlinarith [sq_nonneg (q (zeroToDefined x₀) i - q (oneToDefined y₀) i)]
            nlinarith [Real.sqrt_nonneg (q (zeroToDefined x₀) i * q (oneToDefined y₀) i)]
      _ = 1 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, hq.2, hq.2]; norm_num
  exact lt_of_lt_of_le (inv_pos.2 hn_pos) (le_csSup hbdd hmem)

/-! ## Certificate complexity (Definition 11, reusing `Cslib`) -/

/-- **Definition 11 (`C(f)`)**: certificate complexity of a total Boolean function. -/
abbrev certificateComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexity f

/-- **Definition 11 (`C⁰(f)`)**: `0`-certificate complexity of a total Boolean function. -/
abbrev certificateComplexityZero {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityFor f false

/-- **Definition 11 (`C¹(f)`)**: `1`-certificate complexity of a total Boolean function. -/
abbrev certificateComplexityOne {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityFor f true

/-! ## Fractional certificate complexity (Definition 12) -/

/-- Feasibility of a fractional certificate `v` at a defined input `z` of `f`. -/
@[expose] def IsFractionalCertAt {n : ℕ} (f : PartialBooleanFunction n)
    (z : DefinedInputs f) (v : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧
  ∀ z' : DefinedInputs f, f z.1 ≠ f z'.1 →
    1 ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then v i else 0

/-- **Definition 12 (`FC(f, z)`)**: minimum total weight of a fractional certificate for `z`. -/
@[expose] noncomputable def fractionalCertificateAt {n : ℕ} (f : PartialBooleanFunction n)
    (z : DefinedInputs f) : ℝ :=
  sInf {c : ℝ | ∃ v, IsFractionalCertAt f z v ∧ ∑ i : Fin n, v i ≤ c}

/-- **Definition 12 (`FC(f)`)**: maximum of `FC(f, z)` over all defined inputs `z ∈ f⁻¹`. -/
@[expose] noncomputable def fractionalCertificate {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ v : DefinedInputs f → Fin n → ℝ,
    (∀ z, IsFractionalCertAt f z (v z)) ∧ ∀ z, ∑ i : Fin n, v z i ≤ M}

/-- One-sided `0`-fractional certificate complexity `FC⁰(f)` (maximum over `0`-inputs). -/
@[expose] noncomputable def fractionalCertificateZero {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ v : ZeroInputs f → Fin n → ℝ,
    (∀ x, IsFractionalCertAt f (zeroToDefined x) (v x)) ∧ ∀ x, ∑ i : Fin n, v x i ≤ M}

private theorem fractionalCert_feasible_allOnes {n : ℕ} (f : PartialBooleanFunction n)
    (z : DefinedInputs f) : IsFractionalCertAt f z (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun z' hne => ?_⟩
  have hdiff : ∃ i : Fin n, z.1 i ≠ z'.1 i := by
    by_contra h
    push Not at h
    exact hne (congrArg f (funext h))
  obtain ⟨i, hi⟩ := hdiff
  calc (1 : ℝ) = if z.1 i ≠ z'.1 i then 1 else 0 := by simp [hi]
    _ ≤ ∑ j : Fin n, if z.1 j ≠ z'.1 j then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j => if z.1 j ≠ z'.1 j then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)

theorem fractionalCertificateAt_le {n : ℕ} {f : PartialBooleanFunction n} {z : DefinedInputs f}
    {v : Fin n → ℝ} {c : ℝ} (hv : IsFractionalCertAt f z v) (hc : ∑ i, v i ≤ c) :
    fractionalCertificateAt f z ≤ c :=
  csInf_le ⟨0, fun _ ⟨_, hw, hle⟩ => (Finset.sum_nonneg fun i _ => hw.1 i).trans hle⟩ ⟨v, hv, hc⟩

theorem le_fractionalCertificateAt {n : ℕ} {f : PartialBooleanFunction n} {z : DefinedInputs f}
    {c : ℝ} (hc : ∀ v, IsFractionalCertAt f z v → c ≤ ∑ i, v i) :
    c ≤ fractionalCertificateAt f z :=
  le_csInf ⟨n, fun _ => 1, fractionalCert_feasible_allOnes f z, by simp⟩
    fun _ ⟨v, hv, hle⟩ => (hc v hv).trans hle

theorem fractionalCertificate_le {n : ℕ} {f : PartialBooleanFunction n}
    {v : DefinedInputs f → Fin n → ℝ} {M : ℝ}
    (hv : ∀ z, IsFractionalCertAt f z (v z)) (hM : ∀ z, ∑ i, v z i ≤ M)
    (hf : IsNonconstant f) :
    fractionalCertificate f ≤ M := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  refine csInf_le ⟨0, fun _ ⟨_, hw, hle⟩ =>
    (Finset.sum_nonneg fun i _ => (hw (zeroToDefined x₀)).1 i).trans (hle _)⟩ ⟨v, hv, hM⟩

theorem le_fractionalCertificate {n : ℕ} {f : PartialBooleanFunction n} {M : ℝ}
    (hM : ∀ (v : DefinedInputs f → Fin n → ℝ) (c : ℝ),
      (∀ z, IsFractionalCertAt f z (v z)) → (∀ z, ∑ i, v z i ≤ c) → M ≤ c) :
    M ≤ fractionalCertificate f :=
  le_csInf ⟨n, fun _ _ => 1, fun z => fractionalCert_feasible_allOnes f z, fun _ => by simp⟩
    fun _ ⟨v, hv, hle⟩ => hM v _ hv hle

theorem fractionalCertificateAt_le_fractionalCertificate {n : ℕ} {f : PartialBooleanFunction n}
    (z : DefinedInputs f) :
    fractionalCertificateAt f z ≤ fractionalCertificate f :=
  le_fractionalCertificate fun _ _ hv hle => fractionalCertificateAt_le (hv z) (hle z)

theorem fractionalCertificate_eq_sup_at {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    fractionalCertificate f = sSup (Set.range (fractionalCertificateAt f)) := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  have hne : (Set.range (fractionalCertificateAt f)).Nonempty := ⟨_, zeroToDefined x₀, rfl⟩
  have hbdd : BddAbove (Set.range (fractionalCertificateAt f)) :=
    ⟨fractionalCertificate f, Set.forall_mem_range.2
      (fractionalCertificateAt_le_fractionalCertificate)⟩
  refine le_antisymm ?_ (csSup_le hne (Set.forall_mem_range.2
    (fractionalCertificateAt_le_fractionalCertificate)))
  -- For every ε > 0, pick a feasible v_z within ε of FC(f, z).
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hex : ∀ z : DefinedInputs f,
      ∃ v : Fin n → ℝ, IsFractionalCertAt f z v ∧
        ∑ i, v i ≤ fractionalCertificateAt f z + ε := by
    intro z
    have hlt : fractionalCertificateAt f z < fractionalCertificateAt f z + ε := by linarith
    have hne_z : {c : ℝ | ∃ v, IsFractionalCertAt f z v ∧ ∑ i : Fin n, v i ≤ c}.Nonempty :=
      ⟨n, fun _ => 1, fractionalCert_feasible_allOnes f z, by simp⟩
    obtain ⟨c, ⟨v, hv, hvc⟩, hclt⟩ := exists_lt_of_csInf_lt hne_z hlt
    exact ⟨v, hv, hvc.trans hclt.le⟩
  choose v hv hsum using hex
  refine fractionalCertificate_le hv (fun z => ?_) hf
  have hle_sup : fractionalCertificateAt f z ≤ sSup (Set.range (fractionalCertificateAt f)) :=
    le_csSup hbdd ⟨z, rfl⟩
  linarith [hsum z]

theorem one_le_fractionalCertificateAt {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) (z : DefinedInputs f) :
    1 ≤ fractionalCertificateAt f z := by
  refine le_fractionalCertificateAt fun v hv => ?_
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  have hne : ∃ z' : DefinedInputs f, f z.1 ≠ f z'.1 := by
    cases hz : f z.1 with
    | none => exact absurd (by simp [hz] : (f z.1).isSome = false) (by simp [z.2])
    | some b =>
      cases b
      · exact ⟨oneToDefined y₀, by change some false ≠ f y₀.1; rw [y₀.2]; simp⟩
      · exact ⟨zeroToDefined x₀, by change some true ≠ f x₀.1; rw [x₀.2]; simp⟩
  obtain ⟨z', hz'⟩ := hne
  calc (1 : ℝ) ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then v i else 0 := hv.2 z' hz'
    _ ≤ ∑ i : Fin n, v i :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hv.1 i]

theorem one_le_fractionalCertificate {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) : 1 ≤ fractionalCertificate f := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  exact (one_le_fractionalCertificateAt hf (zeroToDefined x₀)).trans
    (fractionalCertificateAt_le_fractionalCertificate _)

/-- **Definition 12 (Equivalent ratio formulation of `FC(f)`)**:
`FC(f) = (sup_{p priv strat} inf_{z, z' : f(z) ≠ f(z')} ∑_{i : z_i ≠ z'_i} p_{z,i})⁻¹`. -/
theorem fractionalCertificate_eq_ratio {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    fractionalCertificate f =
      (sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
        ∀ (z z' : DefinedInputs f), f z.1 ≠ f z'.1 →
          ω ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0})⁻¹ := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  set S := {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧
    ∀ (z z' : DefinedInputs f), f z.1 ≠ f z'.1 →
      ω ≤ ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0}
  have hmem_invn : (n : ℝ)⁻¹ ∈ S := by
    refine ⟨fun _ _ => (n : ℝ)⁻¹,
      ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [hn_pos.ne']⟩,
      fun z z' hne => ?_⟩
    have hdiff : ∃ i : Fin n, z.1 i ≠ z'.1 i := by
      by_contra h; push Not at h; exact hne (congrArg f (funext h))
    obtain ⟨i, hi⟩ := hdiff
    calc (n : ℝ)⁻¹ = if z.1 i ≠ z'.1 i then (n : ℝ)⁻¹ else 0 := by simp [hi]
      _ ≤ ∑ j : Fin n, if z.1 j ≠ z'.1 j then (n : ℝ)⁻¹ else 0 :=
          Finset.single_le_sum (f := fun j => if z.1 j ≠ z'.1 j then (n : ℝ)⁻¹ else 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  have hS_ne : S.Nonempty := ⟨(n : ℝ)⁻¹, hmem_invn⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro ω ⟨p, hp, hω⟩
    have hne : f (zeroToDefined x₀).1 ≠ f (oneToDefined y₀).1 := by
      simp [x₀.2, y₀.2]
    calc ω ≤ ∑ i : Fin n, if (zeroToDefined x₀).1 i ≠ (oneToDefined y₀).1 i then
          p (zeroToDefined x₀) i else 0 := hω (zeroToDefined x₀) (oneToDefined y₀) hne
      _ ≤ ∑ i : Fin n, p (zeroToDefined x₀) i :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact hp.1 _ _]
      _ = 1 := hp.2 _
  have hS_pos : 0 < sSup S :=
    lt_of_lt_of_le (inv_pos.2 hn_pos) (le_csSup hS_bdd hmem_invn)
  have hFC_pos : 0 < fractionalCertificate f :=
    lt_of_lt_of_le zero_lt_one (one_le_fractionalCertificate hf)
  apply le_antisymm
  · -- `FC(f) ≤ (sSup S)⁻¹`, equivalently `sSup S ≤ (FC(f))⁻¹`.
    rw [← inv_inv (fractionalCertificate f)]
    refine inv_anti₀ hS_pos ?_
    refine csSup_le hS_ne ?_
    rintro ω ⟨p, hp, hω⟩
    rcases le_or_gt ω 0 with hω0 | hω0
    · exact hω0.trans (inv_nonneg.2 hFC_pos.le)
    · rw [le_inv_comm₀ hω0 hFC_pos]
      refine fractionalCertificate_le (v := fun z i => p z i / ω) (fun z => ?_) (fun z => ?_) hf
      · refine ⟨fun i => div_nonneg (hp.1 z i) hω0.le, fun z' hne => ?_⟩
        calc (1 : ℝ) = ω / ω := (div_self hω0.ne').symm
          _ ≤ (∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0) / ω :=
              div_le_div_of_nonneg_right (hω z z' hne) hω0.le
          _ = ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i / ω else 0 := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · rw [← Finset.sum_div, hp.2 z, one_div]
  · -- `(sSup S)⁻¹ ≤ FC(f)`, equivalently `∀ v, c, feasible → (sSup S)⁻¹ ≤ c`.
    refine le_fractionalCertificate fun v c hv hc => ?_
    have hc_pos : 0 < c := by
      have h1 : 1 ≤ ∑ i, v (zeroToDefined x₀) i := by
        have hne : f (zeroToDefined x₀).1 ≠ f (oneToDefined y₀).1 := by
          simp [x₀.2, y₀.2]
        calc (1 : ℝ) ≤ ∑ i, if (zeroToDefined x₀).1 i ≠ (oneToDefined y₀).1 i then
              v (zeroToDefined x₀) i else 0 := (hv _).2 _ hne
          _ ≤ ∑ i, v (zeroToDefined x₀) i :=
              Finset.sum_le_sum fun i _ => by split_ifs <;> [exact le_rfl; exact (hv _).1 i]
      linarith [hc (zeroToDefined x₀)]
    have hsum_pos : ∀ z : DefinedInputs f, 0 < ∑ i : Fin n, v z i := by
      intro z
      have h1 : 1 ≤ ∑ i, v z i :=
        (one_le_fractionalCertificateAt hf z).trans (fractionalCertificateAt_le (hv z) le_rfl)
      linarith
    let p : DefinedInputs f → Fin n → ℝ := fun z i => v z i / ∑ j : Fin n, v z j
    have hp : IsPrivateStrategy f p := by
      refine ⟨fun z i => div_nonneg ((hv z).1 i) (hsum_pos z).le, fun z => ?_⟩
      simp only [p, ← Finset.sum_div]
      exact div_self (hsum_pos z).ne'
    have hmem : c⁻¹ ∈ S := by
      refine ⟨p, hp, fun z z' hne => ?_⟩
      calc c⁻¹ ≤ (∑ j : Fin n, v z j)⁻¹ := inv_anti₀ (hsum_pos z) (hc z)
        _ = 1 / ∑ j : Fin n, v z j := (one_div _).symm
        _ ≤ (∑ i : Fin n, if z.1 i ≠ z'.1 i then v z i else 0) / ∑ j : Fin n, v z j :=
            div_le_div_of_nonneg_right ((hv z).2 z' hne) (hsum_pos z).le
        _ = ∑ i : Fin n, if z.1 i ≠ z'.1 i then p z i else 0 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [p]
    have hle : c⁻¹ ≤ sSup S := le_csSup hS_bdd hmem
    exact (inv_anti₀ (inv_pos.2 hc_pos) hle).trans_eq (inv_inv c)

/-! ## Expectational certificate complexity (Definition 13) -/

/-- Feasibility of an expectational certificate `w` for `f`. -/
@[expose] def IsExpectationalCert {n : ℕ} (f : PartialBooleanFunction n)
    (w : DefinedInputs f → Fin n → ℝ) : Prop :=
  (∀ z i, 0 ≤ w z i ∧ w z i ≤ 1) ∧
  ∀ (x : ZeroInputs f) (y : OneInputs f),
    1 ≤ ∑ i : Fin n, if x.1 i ≠ y.1 i then w (zeroToDefined x) i * w (oneToDefined y) i else 0

/-- **Definition 13 (Expectational certificate complexity)**:
`EC(f) = min_w max_{z ∈ f⁻¹} ∑_i w_{z, i}` with `0 ≤ w_{z, i} ≤ 1` and
`∑_{i : x_i ≠ y_i} w_{x, i} w_{y, i} ≥ 1`. -/
@[expose] noncomputable def expectationalCertificate {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {M : ℝ | ∃ w, IsExpectationalCert f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}

private theorem expectationalCert_feasible_allOnes {n : ℕ} (f : PartialBooleanFunction n) :
    IsExpectationalCert f (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun x y => ?_⟩
  obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
  calc (1 : ℝ) = if x.1 i ≠ y.1 i then 1 * 1 else 0 := by simp [hi]
    _ ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0 :=
        Finset.single_le_sum (f := fun j => if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)

theorem expectationalCertificate_le {n : ℕ} {f : PartialBooleanFunction n}
    {w : DefinedInputs f → Fin n → ℝ} {M : ℝ}
    (hw : IsExpectationalCert f w) (hM : ∀ z, ∑ i, w z i ≤ M) (hf : IsNonconstant f) :
    expectationalCertificate f ≤ M := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  exact csInf_le ⟨0, fun _ ⟨_, hu, hle⟩ =>
    (Finset.sum_nonneg fun i _ => (hu.1 (zeroToDefined x₀) i).1).trans (hle _)⟩ ⟨w, hw, hM⟩

theorem le_expectationalCertificate {n : ℕ} {f : PartialBooleanFunction n} {M : ℝ}
    (hM : ∀ (w : DefinedInputs f → Fin n → ℝ) (c : ℝ),
      IsExpectationalCert f w → (∀ z, ∑ i, w z i ≤ c) → M ≤ c) :
    M ≤ expectationalCertificate f :=
  le_csInf ⟨n, fun _ _ => 1, expectationalCert_feasible_allOnes f, fun _ => by simp⟩
    fun _ ⟨w, hw, hle⟩ => hM w _ hw hle

/-- `FC(f) ≤ EC(f)` for every (possibly partial) Boolean function `f`. -/
theorem fractionalCertificate_le_expectationalCertificate {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    fractionalCertificate f ≤ expectationalCertificate f := by
  refine le_expectationalCertificate fun w c hw hc => ?_
  refine fractionalCertificate_le (v := w) (fun z => ?_) hc hf
  refine ⟨fun i => (hw.1 z i).1, fun z' hne => ?_⟩
  cases hz : f z.1 with
  | none => exact absurd (by simp [hz] : (f z.1).isSome = false) (by simp [z.2])
  | some b =>
    cases hz' : f z'.1 with
    | none => exact absurd (by simp [hz'] : (f z'.1).isSome = false) (by simp [z'.2])
    | some b' =>
      have hbb' : b ≠ b' := fun h => hne (by rw [hz, hz', h])
      cases b <;> cases b'
      · exact absurd rfl hbb'
      · have hxy := hw.2 ⟨z.1, hz⟩ ⟨z'.1, hz'⟩
        refine hxy.trans (Finset.sum_le_sum fun i _ => ?_)
        split_ifs
        · calc w (zeroToDefined ⟨z.1, hz⟩) i * w (oneToDefined ⟨z'.1, hz'⟩) i
              ≤ w (zeroToDefined ⟨z.1, hz⟩) i * 1 :=
                mul_le_mul_of_nonneg_left (hw.1 _ i).2 (hw.1 _ i).1
            _ = w z i := by rw [mul_one]; exact congrArg (fun u => w u i) (Subtype.ext rfl)
        · exact le_rfl
      · have hxy := hw.2 ⟨z'.1, hz'⟩ ⟨z.1, hz⟩
        refine hxy.trans (Finset.sum_le_sum fun i _ => ?_)
        by_cases hi : z.1 i ≠ z'.1 i
        · have hi' : z'.1 i ≠ z.1 i := hi.symm
          rw [ite_eq_left hi', ite_eq_left hi]
          calc w (zeroToDefined ⟨z'.1, hz'⟩) i * w (oneToDefined ⟨z.1, hz⟩) i
              ≤ 1 * w (oneToDefined ⟨z.1, hz⟩) i :=
                mul_le_mul_of_nonneg_right (hw.1 _ i).2 (hw.1 _ i).1
            _ = w z i := by rw [one_mul]; exact congrArg (fun u => w u i) (Subtype.ext rfl)
        · have hi' : ¬ z'.1 i ≠ z.1 i := fun h => hi h.symm
          simp [hi, hi']
      · exact absurd rfl hbb'

theorem one_le_expectationalCertificate {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) : 1 ≤ expectationalCertificate f :=
  (one_le_fractionalCertificate hf).trans (fractionalCertificate_le_expectationalCertificate hf)

/-! ## Classical adversary bound (Definition 24) -/

/-- Pairwise classical adversary score `∑_{i : x_i ≠ y_i} min(p_{x,i}, p_{y,i})`. -/
@[expose] def classicalAdversaryPairScore {n : ℕ} {f : PartialBooleanFunction n}
    (p : DefinedInputs f → Fin n → ℝ) (x : ZeroInputs f) (y : OneInputs f) : ℝ :=
  ∑ i : Fin n, if x.1 i ≠ y.1 i then min (p (zeroToDefined x) i) (p (oneToDefined y) i) else 0

/-- Reciprocal of `CMM(f)`. -/
@[expose] noncomputable def classicalAdversaryVal {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ classicalAdversaryPairScore p x y}

/-- **Definition 24 (Classical adversary bound)**:
`CMM(f) = min_p max_{x, y} 1 / ∑_{i : x_i ≠ y_i} min(p_{x,i}, p_{y,i})`. -/
@[expose] noncomputable def classicalAdversary {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  (classicalAdversaryVal f)⁻¹

theorem classicalAdversaryVal_pos {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    0 < classicalAdversaryVal f := by
  have hn : 0 < n := pos_of_isNonconstant hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  let p : DefinedInputs f → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹
  have hp : IsPrivateStrategy f p :=
    ⟨fun _ _ => inv_nonneg.2 hn_pos.le, fun _ => by simp [p, hn_pos.ne']⟩
  have hmem : (n : ℝ)⁻¹ ∈
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ classicalAdversaryPairScore p x y} := by
    refine ⟨p, hp, fun x y => ?_⟩
    obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
    unfold classicalAdversaryPairScore
    calc (n : ℝ)⁻¹ = if x.1 i ≠ y.1 i then
          min (p (zeroToDefined x) i) (p (oneToDefined y) i) else 0 := by simp [p, hi]
      _ ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then
            min (p (zeroToDefined x) j) (p (oneToDefined y) j) else 0 :=
          Finset.single_le_sum (f := fun j => if x.1 j ≠ y.1 j then
            min (p (zeroToDefined x) j) (p (oneToDefined y) j) else 0)
            (fun j _ => by
              split_ifs
              · exact le_min (hp.1 (zeroToDefined x) j) (hp.1 (oneToDefined y) j)
              · exact le_rfl) (Finset.mem_univ i)
  have hbdd : BddAbove
      {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ classicalAdversaryPairScore p x y} := by
    refine ⟨1, ?_⟩
    rintro ω ⟨q, hq, hle⟩
    calc ω ≤ classicalAdversaryPairScore q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ i : Fin n, q (zeroToDefined x₀) i :=
          Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact min_le_left _ _
            · exact hq.1 _ _
      _ = 1 := hq.2 _
  exact lt_of_lt_of_le (inv_pos.2 hn_pos) (le_csSup hbdd hmem)

/-! ## Partial randomized query complexity and Sabotage complexity -/

/-- A randomized decision tree computes a partial Boolean function `f` with error at most `ε`
when on every defined input `x` with `f x = some b`, its error probability against `b` is `≤ ε`. -/
@[expose] def PartialRandomizedComputes {n : ℕ} (f : PartialBooleanFunction n)
    (μ : RandomizedDecisionTree (Fin n) Bool) (ε : ℝ) : Prop :=
  ∀ (x : BitString n) (b : Bool), f x = some b →
    StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval x = b) μ ≤ ε

/-- Bounded-error randomized query complexity `R_ε(f)` of a partial Boolean function `f`. -/
@[expose] noncomputable def partialRandomizedComplexity {n : ℕ} (ε : ℝ≥0)
    (f : PartialBooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ μ : RandomizedDecisionTree (Fin n) Bool,
    PartialRandomizedComputes f μ ε ∧ μ.depth ≤ d}

/-- On total Boolean functions, `partialRandomizedComplexity` equals
`Cslib.QueryComplexity.randomizedComplexity`. -/
theorem partialRandomizedComplexity_ofTotal {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    partialRandomizedComplexity ε (ofTotal f) =
      Cslib.QueryComplexity.randomizedComplexity ε f := by
  have hiff : ∀ μ : RandomizedDecisionTree (Fin n) Bool,
      PartialRandomizedComputes (ofTotal f) μ ε ↔ μ.Computes ε f := by
    intro μ
    constructor
    · intro h x; exact h x (f x) rfl
    · intro h x b hb
      simp only [ofTotal_apply, Option.some.injEq] at hb
      subst hb
      exact h x
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ, hd⟩ := QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
    exact Nat.sInf_le ⟨μ, (hiff μ).2 hμ, hd.le⟩
  · refine le_csInf ?_ ?_
    · obtain ⟨μ, hμ, hd⟩ :=
        QueryComplexity.exists_computes_depth_eq_randomizedComplexity (ε := ε) f
      exact ⟨μ.depth, μ, (hiff μ).2 hμ, le_rfl⟩
    · rintro d ⟨μ, hμ, hd⟩
      exact (QueryComplexity.randomizedComplexity_le_depth ((hiff μ).1 hμ)).trans hd

/-- Number of queries a decision tree makes on `(x, y)` before hitting a coordinate where `x` and
`y` differ (stopping immediately upon querying a differing coordinate). -/
@[expose] def sabotageCost {n : ℕ} : DecisionTree (Fin n) Unit → BitString n → BitString n → ℕ
  | .leaf (), _, _ => 0
  | .node i t₀ t₁, x, y =>
      if x i ≠ y i then 1 else 1 + cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y)

/-- Whether a decision tree hits a coordinate where `x` and `y` differ. -/
@[expose] def SabotageHits {n : ℕ} : DecisionTree (Fin n) Unit → BitString n → BitString n → Prop
  | .leaf (), _, _ => False
  | .node i t₀ t₁, x, y =>
      x i ≠ y i ∨ cond (x i) (SabotageHits t₁ x y) (SabotageHits t₀ x y)

/-- A deterministic sabotage tree solves `f` if it hits a differing coordinate on every pair
`(x, y) ∈ f⁻¹(0) × f⁻¹(1)`. -/
@[expose] def SabotageSolves {n : ℕ} (f : PartialBooleanFunction n)
    (t : DecisionTree (Fin n) Unit) : Prop :=
  ∀ (x : ZeroInputs f) (y : OneInputs f), SabotageHits t x.1 y.1

/-- Expected sabotage query cost of a randomized sabotage tree `μ` on `(x, y)`. -/
@[expose] noncomputable def sabotageExpectedCost {n : ℕ}
    (μ : StdSimplex ℝ (DecisionTree (Fin n) Unit)) (x y : BitString n) : ℝ :=
  μ.weights.sum fun t w => w * (sabotageCost t x y : ℝ)

/-- **Sabotage complexity `RS(f)`** [Ben-David–Kothari 2016]: minimum worst-case expected number
of queries of a zero-error randomized sabotage tree solving `f`. -/
@[expose] noncomputable def sabotageComplexity {n : ℕ} (f : PartialBooleanFunction n) : ℝ :=
  sInf {c : ℝ | ∃ μ : StdSimplex ℝ (DecisionTree (Fin n) Unit),
    (∀ t ∈ μ.weights.support, SabotageSolves f t) ∧
    ∀ (x : ZeroInputs f) (y : OneInputs f), sabotageExpectedCost μ x.1 y.1 ≤ c}

private def fullQueryTree : (n : ℕ) → DecisionTree (Fin n) Unit
  | 0 => .leaf ()
  | n + 1 => .node ⟨0, Nat.zero_lt_succ n⟩
      ((fullQueryTree n).mapQueries Fin.succ)
      ((fullQueryTree n).mapQueries Fin.succ)

private theorem sabotageHits_mapQueries {m n : ℕ} (g : Fin m → Fin n)
    (t : DecisionTree (Fin m) Unit) (x y : BitString n) :
    SabotageHits (t.mapQueries g) x y ↔ SabotageHits t (x ∘ g) (y ∘ g) := by
  induction t with
  | leaf u => cases u; rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.mapQueries, SabotageHits, Function.comp_apply]
    cases x (g i) <;> simp [ih₀, ih₁]

private theorem sabotageHits_fullQueryTree {n : ℕ} {x y : BitString n} (h : ∃ i, x i ≠ y i) :
    SabotageHits (fullQueryTree n) x y := by
  induction n with
  | zero => obtain ⟨i, _⟩ := h; exact Fin.elim0 i
  | succ n ih =>
    simp only [fullQueryTree, SabotageHits]
    by_cases h0 : x 0 ≠ y 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ := h
      have hi0 : i ≠ 0 := fun h' => h0 (h' ▸ hi)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
      cases x ⟨0, Nat.zero_lt_succ n⟩
      · dsimp only [cond]; rw [sabotageHits_mapQueries]
        exact ih (x := x ∘ Fin.succ) (y := y ∘ Fin.succ) ⟨j, hi⟩
      · dsimp only [cond]; rw [sabotageHits_mapQueries]
        exact ih (x := x ∘ Fin.succ) (y := y ∘ Fin.succ) ⟨j, hi⟩

theorem sabotageHits_pos_cost {n : ℕ} {t : DecisionTree (Fin n) Unit} {x y : BitString n}
    (h : SabotageHits t x y) : 1 ≤ sabotageCost t x y := by
  cases t with
  | leaf u => cases u; exact False.elim h
  | node i t₀ t₁ =>
    simp only [sabotageCost]
    split_ifs <;> omega

theorem one_le_sabotageComplexity {n : ℕ} {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    1 ≤ sabotageComplexity f := by
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  refine le_csInf ?_ ?_
  · refine ⟨(n : ℝ), StdSimplex.single (fullQueryTree n), fun t ht => ?_, fun x y => ?_⟩
    · have : t = fullQueryTree n := by
        simpa [StdSimplex.weights_single] using ht
      subst this
      exact fun x y => sabotageHits_fullQueryTree (exists_ne_of_zero_one x y)
    · have hle : ∀ {m : ℕ} (u v : BitString m), sabotageCost (fullQueryTree m) u v ≤ m := by
        intro m
        induction m with
        | zero => intro u v; simp [fullQueryTree, sabotageCost]
        | succ m ih =>
          intro u v
          simp only [fullQueryTree, sabotageCost]
          split_ifs
          · omega
          · have hmap : ∀ {k l : ℕ} (g : Fin k → Fin l) (t : DecisionTree (Fin k) Unit)
                (a b : BitString l),
                sabotageCost (t.mapQueries g) a b = sabotageCost t (a ∘ g) (b ∘ g) := by
              intro k l g t
              induction t with
              | leaf w => cases w; intro a b; rfl
              | node i t₀ t₁ ih₀ ih₁ =>
                intro a b
                simp only [DecisionTree.mapQueries, sabotageCost, Function.comp_apply]
                split_ifs
                · rfl
                · cases a (g i) <;> simp [ih₀, ih₁]
            cases u 0 <;> simp [hmap] <;> have := ih (u ∘ Fin.succ) (v ∘ Fin.succ) <;> omega
      have h1 : sabotageExpectedCost (StdSimplex.single (fullQueryTree n)) x.1 y.1 =
          (sabotageCost (fullQueryTree n) x.1 y.1 : ℝ) := by
        rw [sabotageExpectedCost, StdSimplex.weights_single,
          Finsupp.sum_single_index (by simp), one_mul]
      rw [h1]
      exact_mod_cast hle x.1 y.1
  · rintro c ⟨μ, hsol, hc⟩
    calc (1 : ℝ) = μ.weights.sum fun _ w => w * 1 := by
          simp only [Finsupp.sum, mul_one]; exact μ.total.symm
      _ ≤ μ.weights.sum fun t w => w * (sabotageCost t x₀.1 y₀.1 : ℝ) := by
          refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (μ.weights_nonneg t)
          exact_mod_cast sabotageHits_pos_cost (hsol t ht x₀ y₀)
      _ ≤ c := hc x₀ y₀

/-! ## Structural inequalities for total Boolean functions -/

/-- For a total Boolean function `f`, `s(f) ≤ FC(f)`. -/
theorem sensitivity_le_fractionalCertificate {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    (BitString.sensitivity f : ℝ) ≤ fractionalCertificate (ofTotal f) := by
  have _ := isNonconstant_ofTotal hf
  refine le_fractionalCertificate fun v c hv hc => ?_
  -- Pick `x` attaining `sensitivity f`.
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image Finset.univ (sensitivityAt f) Finset.univ_nonempty
  have hsens_eq : sensitivity f = sensitivityAt f x :=
    le_antisymm (Finset.sup_le fun y hy => hx y hy) (sensitivityAt_le_sensitivity f x)
  rw [hsens_eq]
  let hx_def : DefinedInputs (ofTotal f) := ⟨x, by simp⟩
  have hterm : ∀ i ∈ sensitiveCoords f x, (1 : ℝ) ≤ v hx_def i := by
    intro i hi
    rw [mem_sensitiveCoords] at hi
    let y : DefinedInputs (ofTotal f) := ⟨Function.update x i (!x i), by simp⟩
    have hne : ofTotal f hx_def.1 ≠ ofTotal f y.1 := by
      simp only [ofTotal_apply, hx_def, y, ne_eq, Option.some.injEq]
      exact hi.symm
    have h1 := (hv hx_def).2 y hne
    have hsum : (∑ j : Fin n, if hx_def.1 j ≠ y.1 j then v hx_def j else 0) = v hx_def i := by
      rw [Finset.sum_eq_single i]
      · simp [hx_def, y]
      · intro j _ hj; simp [hx_def, y, Function.update_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  calc (sensitivityAt f x : ℝ) = ∑ _i ∈ sensitiveCoords f x, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    _ ≤ ∑ i ∈ sensitiveCoords f x, v hx_def i := Finset.sum_le_sum hterm
    _ ≤ ∑ i : Fin n, v hx_def i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => (hv hx_def).1 i
    _ ≤ c := hc hx_def

/-- Key total-function bridge: `EC(f) ≤ max(FC⁰(f), C¹(f))`. -/
theorem expectationalCertificate_le_max_fcZero_certOne {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    expectationalCertificate (ofTotal f) ≤
      max (fractionalCertificateZero (ofTotal f)) (certificateComplexityOne f : ℝ) := by
  have hnc := isNonconstant_ofTotal hf
  -- For every 1-input y, pick a minimum 1-certificate S_y of size ≤ C¹(f).
  have hcert1 : ∀ y : OneInputs (ofTotal f),
      ∃ S : Finset (Fin n), IsCertificate f y.1 S ∧ S.card ≤ certificateComplexityOne f := by
    intro y
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f y.1
    have hy : f y.1 = true := Option.some.inj y.2
    exact ⟨S, hS, hSc.le.trans (certificateComplexityAt_le_certificateComplexityFor hy)⟩
  choose S hScert hScard using hcert1
  -- Show `EC(f) ≤ max M (C¹ f)` for every feasible `M` of `FC⁰(f)`.
  have hle_fc : ∀ M, (∃ v : ZeroInputs (ofTotal f) → Fin n → ℝ,
      (∀ x, IsFractionalCertAt (ofTotal f) (zeroToDefined x) (v x)) ∧
      ∀ x, ∑ i, v x i ≤ M) →
      expectationalCertificate (ofTotal f) ≤ max M (certificateComplexityOne f : ℝ) := by
    rintro M ⟨v, hv, hM⟩
    let w : DefinedInputs (ofTotal f) → Fin n → ℝ := fun z i =>
      if h0 : f z.1 = false then min 1 (v ⟨z.1, by simp [h0]⟩ i)
      else if h1 : f z.1 = true then (if i ∈ S ⟨z.1, by simp [h1]⟩ then 1 else 0)
      else 0
    have hw_zero : ∀ (x : ZeroInputs (ofTotal f)) (i : Fin n),
        w (zeroToDefined x) i = min 1 (v x i) := by
      intro x i
      have hx0 : f x.1 = false := Option.some.inj x.2
      simp only [w, zeroToDefined_val, hx0, ↓reduceDIte]
    have hw_one : ∀ (y : OneInputs (ofTotal f)) (i : Fin n),
        w (oneToDefined y) i = if i ∈ S y then 1 else 0 := by
      intro y i
      have hy1 : f y.1 = true := Option.some.inj y.2
      simp only [w, oneToDefined_val, hy1, Bool.true_eq_false, ↓reduceDIte]; rfl
    have hw : IsExpectationalCert (ofTotal f) w := by
      refine ⟨fun z i => ?_, fun x y => ?_⟩
      · dsimp only [w]
        split_ifs with h0 h1
        · exact ⟨le_min zero_le_one ((hv ⟨z.1, by simp [h0]⟩).1 i), min_le_left _ _⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · -- Define `y'` agreeing with `y` on `S y` and with `x` outside `S y`.
        let y' : BitString n := fun i => if i ∈ S y then y.1 i else x.1 i
        have hy' : f y' = f y.1 := (hScert y) y' (fun i hi => by simp [y', hi])
        have hx0 : f x.1 = false := Option.some.inj x.2
        have hy1 : f y.1 = true := Option.some.inj y.2
        have hne : ofTotal f (zeroToDefined x).1 ≠ ofTotal f y' := by
          simp [hy', hx0, hy1]
        have hsum := (hv x).2 ⟨y', by simp⟩ hne
        have hnn_term : ∀ j : Fin n, 0 ≤ w (zeroToDefined x) j * w (oneToDefined y) j := by
          intro j
          rw [hw_zero, hw_one]
          refine mul_nonneg (le_min zero_le_one ((hv x).1 j)) ?_
          split_ifs <;> norm_num
        by_cases hbig : ∃ i ∈ S y, x.1 i ≠ y.1 i ∧ 1 ≤ v x i
        · obtain ⟨i, hiS, hxy, hvi⟩ := hbig
          have hwx : w (zeroToDefined x) i = 1 := by rw [hw_zero]; exact min_eq_left hvi
          have hwy : w (oneToDefined y) i = 1 := by rw [hw_one]; simp [hiS]
          calc (1 : ℝ) = if x.1 i ≠ y.1 i then
                w (zeroToDefined x) i * w (oneToDefined y) i else 0 := by simp [hxy, hwx, hwy]
            _ ≤ ∑ j : Fin n, if x.1 j ≠ y.1 j then
                  w (zeroToDefined x) j * w (oneToDefined y) j else 0 :=
                Finset.single_le_sum (f := fun j => if x.1 j ≠ y.1 j then
                  w (zeroToDefined x) j * w (oneToDefined y) j else 0)
                  (fun j _ => by split_ifs <;> [exact hnn_term j; exact le_rfl]) (Finset.mem_univ i)
        · push Not at hbig
          refine hsum.trans (Finset.sum_le_sum fun i _ => ?_)
          by_cases hiS : i ∈ S y
          · by_cases hxy : x.1 i ≠ y.1 i
            · have hxy' : x.1 i ≠ y' i := by simp [y', hiS, hxy]
              have hlt := hbig i hiS hxy
              have hwx : w (zeroToDefined x) i = v x i := by rw [hw_zero]; exact min_eq_right hlt.le
              have hwy : w (oneToDefined y) i = 1 := by rw [hw_one]; simp [hiS]
              simp [hxy, hxy', hwx, hwy]
            · have hxy' : ¬ x.1 i ≠ y' i := by simp [y', hiS, hxy]
              simp [hxy, hxy']
          · have hxy' : ¬ (zeroToDefined x).1 i ≠ y' i := by simp [y', hiS]
            simp only [hxy', ↓reduceIte]
            split_ifs
            · exact hnn_term i
            · exact le_rfl
    refine expectationalCertificate_le hw (fun z => ?_) hnc
    cases hfz : f z.1
    · have hsum_z : ∑ i : Fin n, w z i =
          ∑ i : Fin n, min 1 (v ⟨z.1, by simp [hfz]⟩ i) :=
        Finset.sum_congr rfl fun i _ => by simp only [w, hfz, ↓reduceDIte]
      rw [hsum_z]
      calc ∑ i : Fin n, min 1 (v ⟨z.1, by simp [hfz]⟩ i)
          ≤ ∑ i : Fin n, v ⟨z.1, by simp [hfz]⟩ i :=
            Finset.sum_le_sum fun i _ => min_le_right _ _
        _ ≤ M := hM _
        _ ≤ max M (certificateComplexityOne f : ℝ) := le_max_left _ _
    · have hsum_z : ∑ i : Fin n, w z i =
          ∑ i : Fin n, if i ∈ S ⟨z.1, by simp [hfz]⟩ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ => by simp only [w, hfz, Bool.true_eq_false, ↓reduceDIte]
      rw [hsum_z]
      have hcard : (∑ i : Fin n, if i ∈ S ⟨z.1, by simp [hfz]⟩ then (1 : ℝ) else 0) =
          ((S ⟨z.1, by simp [hfz]⟩).card : ℝ) := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hcard]
      exact (Nat.cast_le.2 (hScard _)).trans (le_max_right _ _)
  -- Pass to infimum over `M`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hne : {M : ℝ | ∃ v : ZeroInputs (ofTotal f) → Fin n → ℝ,
      (∀ x, IsFractionalCertAt (ofTotal f) (zeroToDefined x) (v x)) ∧
      ∀ x, ∑ i, v x i ≤ M}.Nonempty :=
    ⟨n, fun _ _ => 1, fun x => fractionalCert_feasible_allOnes (ofTotal f) (zeroToDefined x),
      fun _ => by simp⟩
  obtain ⟨M, hM_mem, hM_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (fractionalCertificateZero (ofTotal f)) hε)
  have h1 := hle_fc M hM_mem
  have h2 : max M (certificateComplexityOne f : ℝ) ≤
      max (fractionalCertificateZero (ofTotal f)) (certificateComplexityOne f : ℝ) + ε := by
    refine max_le ?_ ?_
    · have := le_max_left (fractionalCertificateZero (ofTotal f)) (certificateComplexityOne f : ℝ)
      linarith
    · have := le_max_right (fractionalCertificateZero (ofTotal f)) (certificateComplexityOne f : ℝ)
      linarith
  exact h1.trans h2

/-- `EC(f) ≤ C(f)` for every nonconstant total Boolean function `f`. -/
theorem expectationalCertificate_le_certificateComplexity {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    expectationalCertificate (ofTotal f) ≤ (certificateComplexity f : ℝ) := by
  have hnc := isNonconstant_ofTotal hf
  have hfc0 : fractionalCertificateZero (ofTotal f) ≤ (certificateComplexity f : ℝ) := by
    have hcert0 : ∀ x : ZeroInputs (ofTotal f),
        ∃ S : Finset (Fin n), IsCertificate f x.1 S ∧ S.card ≤ certificateComplexity f := by
      intro x
      obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f x.1
      exact ⟨S, hS, hSc.le.trans (certificateComplexityAt_le_certificateComplexity f x.1)⟩
    choose S hScert hScard using hcert0
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    refine csInf_le ⟨0, fun _ ⟨_, hw, hle⟩ =>
      (Finset.sum_nonneg fun i _ => (hw x₀).1 i).trans (hle x₀)⟩ ?_
    refine ⟨fun x i => if i ∈ S x then 1 else 0, fun x => ?_, fun x => ?_⟩
    · refine ⟨fun i => by dsimp only; split_ifs <;> norm_num, fun z' hne => ?_⟩
      have hdiff : ∃ i ∈ S x, x.1 i ≠ z'.1 i := by
        by_contra h
        push Not at h
        have heq := hScert x z'.1 (fun i hi => (h i hi).symm)
        exact hne (by simp [heq])
      obtain ⟨i, hiS, hne_i⟩ := hdiff
      calc (1 : ℝ) = if (zeroToDefined x).1 i ≠ z'.1 i then
            (if i ∈ S x then 1 else 0) else 0 := by simp [hiS, hne_i]
        _ ≤ ∑ j : Fin n, if (zeroToDefined x).1 j ≠ z'.1 j then
              (if j ∈ S x then (1 : ℝ) else 0) else 0 :=
            Finset.single_le_sum (f := fun j => if (zeroToDefined x).1 j ≠ z'.1 j then
              (if j ∈ S x then (1 : ℝ) else 0) else 0)
              (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    · have hcard : (∑ i : Fin n, if i ∈ S x then (1 : ℝ) else 0) = ((S x).card : ℝ) := by
        simp
      rw [hcard]
      exact_mod_cast hScard x
  have hc1 : (certificateComplexityOne f : ℝ) ≤ (certificateComplexity f : ℝ) :=
    Nat.cast_le.2 (certificateComplexityFor_le_certificateComplexity f true)
  exact (expectationalCertificate_le_max_fcZero_certOne f hf).trans (max_le hfc0 hc1)

/-- **Kulkarni–Tal style upper bound**: for every nonconstant total Boolean function `f`,
`EC(f) ≤ 2 · FC(f) · √s(f)`. -/
theorem expectationalCertificate_le_two_mul_fc_mul_sqrt_sensitivity {n : ℕ}
    (f : BooleanFunction n) (hf : ∃ x y, f x ≠ f y) :
    expectationalCertificate (ofTotal f) ≤
      2 * fractionalCertificate (ofTotal f) * Real.sqrt (BitString.sensitivity f : ℝ) := by
  classical
  have hnc := isNonconstant_ofTotal hf
  -- Since `f` is nonconstant, `sensitivity f ≥ 1`.
  have hs_pos : 1 ≤ BitString.sensitivity f := by
    obtain ⟨x, y, hxy⟩ := hf
    -- Pick a minimum-cardinality set `B` with `f (flipBlock B x) ≠ f x`.
    let P : Finset (Fin n) → Prop := fun B => f (flipBlock B x) ≠ f x
    have hP_ne : (Finset.univ.filter P).Nonempty := by
      refine ⟨Finset.univ.filter (fun i => x i ≠ y i), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have hfl : flipBlock (Finset.univ.filter (fun i => x i ≠ y i)) x = y := by
        funext i
        by_cases hi : x i ≠ y i
        · rw [flipBlock_apply_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)]
          cases hx : x i <;> cases hy : y i <;> simp_all
        · rw [flipBlock_apply_of_notMem (by simp [hi])]; push Not at hi; exact hi
      dsimp only [P]
      rwa [hfl, ne_comm]
    obtain ⟨B, hBmem, hBmin⟩ :=
      Finset.exists_min_image (Finset.univ.filter P) Finset.card hP_ne
    have hBP : f (flipBlock B x) ≠ f x := (Finset.mem_filter.1 hBmem).2
    have hBne : B.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty] at hBP
      have : flipBlock ∅ x = x := flipBlock_empty x
      exact hBP (congrArg f this)
    obtain ⟨i₀, hi₀⟩ := hBne
    have hsens : IsSensitiveCoord f (flipBlock B x) i₀ := by
      have hlt : (B.erase i₀).card < B.card := Finset.card_erase_lt_of_mem hi₀
      have hnotP : ¬ P (B.erase i₀) := fun h =>
        (not_le_of_gt hlt) (hBmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      simp only [P, not_not] at hnotP
      have hupd : Function.update (flipBlock B x) i₀ (!(flipBlock B x i₀)) =
          flipBlock (B.erase i₀) x := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · by_cases hjB : j ∈ B <;> simp [hj, hjB]
      change f (Function.update (flipBlock B x) i₀ (!(flipBlock B x i₀))) ≠ f (flipBlock B x)
      rw [hupd, hnotP]
      exact hBP.symm
    have h1 : 1 ≤ sensitivityAt f (flipBlock B x) := by
      have := card_le_sensitivityAt (S := {i₀}) (fun i hi => by
        rw [Finset.mem_singleton.1 hi]; exact hsens)
      simpa using this
    exact h1.trans (sensitivityAt_le_sensitivity f _)
  set s : ℝ := (BitString.sensitivity f : ℝ)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs_pos
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
  have hsqrt_pos : 0 < Real.sqrt s := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  -- Show `EC(f) ≤ 2 * M * √s` for every feasible fractional certificate `v` of total weight ≤ `M`.
  have hstep : ∀ (v : DefinedInputs (ofTotal f) → Fin n → ℝ) (M : ℝ),
      (∀ z, IsFractionalCertAt (ofTotal f) z (v z)) → (∀ z, ∑ i, v z i ≤ M) →
      expectationalCertificate (ofTotal f) ≤ 2 * M * Real.sqrt s := by
    intro v M hv hM
    let w : DefinedInputs (ofTotal f) → Fin n → ℝ := fun z i => min 1 (2 * Real.sqrt s * v z i)
    have hw : IsExpectationalCert (ofTotal f) w := by
      refine ⟨fun z i => ⟨le_min zero_le_one (by have := (hv z).1 i; positivity),
        min_le_left _ _⟩, fun x y => ?_⟩
      let xD := zeroToDefined x
      let yD := oneToDefined y
      let D : Finset (Fin n) := Finset.univ.filter fun i => x.1 i ≠ y.1 i
      let A : Finset (Fin n) := D.filter fun i => 1 ≤ 2 * Real.sqrt s * v xD i
      let B : Finset (Fin n) := D.filter fun i => 1 ≤ 2 * Real.sqrt s * v yD i
      let Cx : Finset (Fin n) := D.filter fun i => (2 * s)⁻¹ ≤ v xD i
      have hA_sub_Cx : A ⊆ Cx := by
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have h1 : 1 ≤ 2 * Real.sqrt s * v xD i := hi.2
        have h2 : Real.sqrt s ≤ s := by
          have : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
          nlinarith
        have h3 : 1 ≤ 2 * s * v xD i := by nlinarith [(hv xD).1 i]
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith
      -- Rewrite goal sum over `D`.
      have hgoal_eq : (∑ i : Fin n, if x.1 i ≠ y.1 i then w xD i * w yD i else 0) =
          ∑ i ∈ D, w xD i * w yD i := by
        simp [D, Finset.sum_filter]
      rw [hgoal_eq]
      -- Case 0: `A ∩ B` is nonempty.
      by_cases hAB : (A ∩ B).Nonempty
      · obtain ⟨i, hi⟩ := hAB
        have hiA : i ∈ A := (Finset.mem_inter.1 hi).1
        have hiB : i ∈ B := (Finset.mem_inter.1 hi).2
        have hiD : i ∈ D := (Finset.mem_filter.1 hiA).1
        have hwx : w xD i = 1 := min_eq_left (Finset.mem_filter.1 hiA).2
        have hwy : w yD i = 1 := min_eq_left (Finset.mem_filter.1 hiB).2
        calc (1 : ℝ) = w xD i * w yD i := by rw [hwx, hwy, mul_one]
          _ ≤ ∑ j ∈ D, w xD j * w yD j :=
              Finset.single_le_sum (f := fun j => w xD j * w yD j)
                (fun j _ => mul_nonneg
                  (le_min zero_le_one (by have := (hv xD).1 j; positivity))
                  (le_min zero_le_one (by have := (hv yD).1 j; positivity))) hiD
      · -- `A ∩ B = ∅`.
        rw [Finset.not_nonempty_iff_eq_empty] at hAB
        let T : Finset (Fin n) := Cx \ B
        have hT_sub_D : T ⊆ D := (Finset.sdiff_subset).trans (Finset.filter_subset _ _)
        let u : BitString n := flipBlock T y.1
        have hx0 : f x.1 = false := Option.some.inj x.2
        have hy1 : f y.1 = true := Option.some.inj y.2
        cases hfu : f u with
        | false =>
          -- Case 1: `f u = false ≠ true = f y`, and `u` and `y` differ only on `T`.
          have hne : ofTotal f yD.1 ≠ ofTotal f u := by
            simp [yD, hy1, hfu]
          have hsum_y := (hv yD).2 ⟨u, by simp⟩ hne
          have hsum_T : (∑ i : Fin n, if yD.1 i ≠ u i then v yD i else 0) =
              ∑ i ∈ T, v yD i := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext i
            rw [Finset.mem_filter]
            by_cases hi : i ∈ T <;> simp [u, yD, hi]
          rw [hsum_T] at hsum_y
          calc (1 : ℝ) ≤ ∑ i ∈ T, v yD i := hsum_y
            _ ≤ ∑ i ∈ T, w xD i * w yD i := Finset.sum_le_sum fun i hi => by
                have hiCx : i ∈ Cx := (Finset.mem_sdiff.1 hi).1
                have hiNB : i ∉ B := (Finset.mem_sdiff.1 hi).2
                have hiD : i ∈ D := (Finset.mem_filter.1 hiCx).1
                have hvy_lt : 2 * Real.sqrt s * v yD i < 1 := by
                  by_contra hge
                  push Not at hge
                  exact hiNB (Finset.mem_filter.2 ⟨hiD, hge⟩)
                have hwy : w yD i = 2 * Real.sqrt s * v yD i := min_eq_right hvy_lt.le
                have hvx_ge : (2 * s)⁻¹ ≤ v xD i := (Finset.mem_filter.1 hiCx).2
                have hwx_ge : (Real.sqrt s)⁻¹ ≤ w xD i := by
                  simp only [w]
                  refine le_min (inv_le_one_of_one_le₀ hsqrt_ge1) ?_
                  calc (Real.sqrt s)⁻¹ = 2 * Real.sqrt s * (2 * s)⁻¹ := by
                        have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
                        field_simp [hsqrt_pos.ne', hs0.ne']
                        nlinarith
                    _ ≤ 2 * Real.sqrt s * v xD i :=
                        mul_le_mul_of_nonneg_left hvx_ge (by positivity)
                calc v yD i ≤ 2 * v yD i := by linarith [(hv yD).1 i]
                  _ = (Real.sqrt s)⁻¹ * (2 * Real.sqrt s * v yD i) := by
                      field_simp [hsqrt_pos.ne']
                  _ ≤ w xD i * w yD i := by
                      rw [hwy]
                      exact mul_le_mul_of_nonneg_right hwx_ge (by have := (hv yD).1 i; positivity)
            _ ≤ ∑ i ∈ D, w xD i * w yD i :=
                Finset.sum_le_sum_of_subset_of_nonneg hT_sub_D fun j _ _ =>
                  mul_nonneg (le_min zero_le_one (by have := (hv xD).1 j; positivity))
                    (le_min zero_le_one (by have := (hv yD).1 j; positivity))
        | true =>
          -- Case 2: `f u = true ≠ false = f x`, and `x` and `u` differ only on `D \ T`.
          have hdiff_xu : flipBlock (D \ T) x.1 = u := by
            funext i
            dsimp only [u]
            by_cases hiD : i ∈ D
            · have hxy : x.1 i ≠ y.1 i := (Finset.mem_filter.1 hiD).2
              by_cases hiT : i ∈ T
              · rw [flipBlock_apply_of_notMem (by simp [hiD, hiT]), flipBlock_apply_of_mem hiT]
                cases hx' : x.1 i <;> cases hy' : y.1 i <;> simp_all
              · rw [flipBlock_apply_of_mem (Finset.mem_sdiff.2 ⟨hiD, hiT⟩),
                  flipBlock_apply_of_notMem hiT]
                cases hx' : x.1 i <;> cases hy' : y.1 i <;> simp_all
            · have hxy : x.1 i = y.1 i := by
                by_contra h; exact hiD (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              have hiT : i ∉ T := fun h => hiD (hT_sub_D h)
              rw [flipBlock_apply_of_notMem (by simp [hiD]), flipBlock_apply_of_notMem hiT, hxy]
          -- Pick a minimum-cardinality subset `Mb ⊆ D \ T` with `f (flipBlock Mb x.1) = true`.
          let Q : Finset (Fin n) → Prop := fun Mb => Mb ⊆ D \ T ∧ f (flipBlock Mb x.1) = true
          have hQ_ne : (Finset.univ.filter Q).Nonempty :=
            ⟨D \ T, Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl, hdiff_xu ▸ hfu⟩⟩
          obtain ⟨Mb, hMb_mem, hMb_min⟩ :=
            Finset.exists_min_image (Finset.univ.filter Q) Finset.card hQ_ne
          have hMb_sub : Mb ⊆ D \ T := (Finset.mem_filter.1 hMb_mem).2.1
          have hMb_val : f (flipBlock Mb x.1) = true := (Finset.mem_filter.1 hMb_mem).2.2
          -- Every `j ∈ Mb` is sensitive at `flipBlock Mb x.1`, so `Mb.card ≤ sensitivity f`.
          have hMb_card : (Mb.card : ℝ) ≤ s := by
            have hsens_all : ∀ j ∈ Mb, IsSensitiveCoord f (flipBlock Mb x.1) j := by
              intro j hj
              have hlt : (Mb.erase j).card < Mb.card := Finset.card_erase_lt_of_mem hj
              have hnotQ : ¬ Q (Mb.erase j) := fun h =>
                (not_le_of_gt hlt) (hMb_min _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
              have hsub_er : Mb.erase j ⊆ D \ T := (Finset.erase_subset j Mb).trans hMb_sub
              have hval_er : f (flipBlock (Mb.erase j) x.1) = false := by
                cases h : f (flipBlock (Mb.erase j) x.1)
                · rfl
                · exact absurd ⟨hsub_er, h⟩ hnotQ
              have hupd : Function.update (flipBlock Mb x.1) j (!(flipBlock Mb x.1 j)) =
                  flipBlock (Mb.erase j) x.1 := by
                funext k
                by_cases hk : k = j
                · subst hk; simp [hj]
                · by_cases hkM : k ∈ Mb <;> simp [hk, hkM]
              change f (Function.update (flipBlock Mb x.1) j (!(flipBlock Mb x.1 j))) ≠
                f (flipBlock Mb x.1)
              rw [hupd, hval_er, hMb_val]
              decide
            exact Nat.cast_le.2 (card_le_sensitivity_of_forall_isSensitiveCoord hsens_all)
          -- Fractional certificate `v xD` must sum to `≥ 1` on `Mb`.
          have hsum_Mb : 1 ≤ ∑ i ∈ Mb, v xD i := by
            have hne : ofTotal f xD.1 ≠ ofTotal f (flipBlock Mb x.1) := by
              simp [xD, hx0, hMb_val]
            have h1 := (hv xD).2 ⟨flipBlock Mb x.1, by simp⟩ hne
            have h2 : (∑ i : Fin n, if xD.1 i ≠ flipBlock Mb x.1 i then v xD i else 0) =
                ∑ i ∈ Mb, v xD i := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext i
              rw [Finset.mem_filter]
              by_cases hi : i ∈ Mb <;> simp [xD, hi]
            linarith
          -- Split `Mb = (Mb \ Cx) ∪ (Mb ∩ Cx)`.
          have hMb_split : ∑ i ∈ Mb, v xD i =
              (∑ i ∈ Mb \ Cx, v xD i) + (∑ i ∈ Mb ∩ Cx, v xD i) := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Mb Cx), Finset.sdiff_union_inter]
          have hMb_out : ∑ i ∈ Mb \ Cx, v xD i ≤ 1 / 2 := by
            calc ∑ i ∈ Mb \ Cx, v xD i ≤ ∑ _i ∈ Mb \ Cx, (2 * s)⁻¹ := by
                  refine Finset.sum_le_sum fun i hi => ?_
                  have hiD : i ∈ D := (Finset.mem_sdiff.1 (hMb_sub (Finset.mem_sdiff.1 hi).1)).1
                  have hiNCx : i ∉ Cx := (Finset.mem_sdiff.1 hi).2
                  by_contra hgt
                  push Not at hgt
                  exact hiNCx (Finset.mem_filter.2 ⟨hiD, hgt.le⟩)
              _ = ((Mb \ Cx).card : ℝ) * (2 * s)⁻¹ := by simp
              _ ≤ (Mb.card : ℝ) * (2 * s)⁻¹ := by gcongr; exact Finset.sdiff_subset
              _ ≤ s * (2 * s)⁻¹ := by gcongr
              _ = 1 / 2 := by field_simp [hs0.ne']
          have hMb_in : 1 / 2 ≤ ∑ i ∈ Mb ∩ Cx, v xD i := by linarith
          -- Note `Mb ∩ Cx ⊆ B`, since `Mb ⊆ D \ T = D \ (Cx \ B)`.
          have hMbCx_sub_B : Mb ∩ Cx ⊆ B := by
            intro i hi
            have hiMb : i ∈ Mb := (Finset.mem_inter.1 hi).1
            have hiCx : i ∈ Cx := (Finset.mem_inter.1 hi).2
            have hiNT : i ∉ T := (Finset.mem_sdiff.1 (hMb_sub hiMb)).2
            by_contra hiNB
            exact hiNT (Finset.mem_sdiff.2 ⟨hiCx, hiNB⟩)
          have hMbCx_sub_D : Mb ∩ Cx ⊆ D :=
            hMbCx_sub_B.trans (Finset.filter_subset _ _)
          calc (1 : ℝ) ≤ Real.sqrt s := hsqrt_ge1
            _ = 2 * Real.sqrt s * (1 / 2) := by ring
            _ ≤ 2 * Real.sqrt s * ∑ i ∈ Mb ∩ Cx, v xD i := by gcongr
            _ = ∑ i ∈ Mb ∩ Cx, 2 * Real.sqrt s * v xD i := Finset.mul_sum _ _ _
            _ ≤ ∑ i ∈ Mb ∩ Cx, w xD i * w yD i := Finset.sum_le_sum fun i hi => by
                have hiB : i ∈ B := hMbCx_sub_B hi
                have hiNA : i ∉ A := fun hiA => by
                  have : i ∈ A ∩ B := Finset.mem_inter.2 ⟨hiA, hiB⟩
                  rw [hAB] at this; exact Finset.notMem_empty i this
                have hiD : i ∈ D := (Finset.mem_filter.1 hiB).1
                have hvx_lt : 2 * Real.sqrt s * v xD i < 1 := by
                  by_contra hge
                  push Not at hge
                  exact hiNA (Finset.mem_filter.2 ⟨hiD, hge⟩)
                have hwx : w xD i = 2 * Real.sqrt s * v xD i := min_eq_right hvx_lt.le
                have hwy : w yD i = 1 := min_eq_left (Finset.mem_filter.1 hiB).2
                rw [hwx, hwy, mul_one]
            _ ≤ ∑ i ∈ D, w xD i * w yD i :=
                Finset.sum_le_sum_of_subset_of_nonneg hMbCx_sub_D fun j _ _ =>
                  mul_nonneg (le_min zero_le_one (by have := (hv xD).1 j; positivity))
                    (le_min zero_le_one (by have := (hv yD).1 j; positivity))
    refine expectationalCertificate_le hw (fun z => ?_) hnc
    calc ∑ i : Fin n, w z i
        ≤ ∑ i : Fin n, 2 * Real.sqrt s * v z i := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = 2 * Real.sqrt s * ∑ i : Fin n, v z i := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Real.sqrt s * M := mul_le_mul_of_nonneg_left (hM z) (by positivity)
      _ = 2 * M * Real.sqrt s := by ring
  -- Pass to infimum over `M`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (2 * Real.sqrt s) := by positivity
  have hne : {M : ℝ | ∃ v : DefinedInputs (ofTotal f) → Fin n → ℝ,
      (∀ z, IsFractionalCertAt (ofTotal f) z (v z)) ∧ ∀ z, ∑ i, v z i ≤ M}.Nonempty :=
    ⟨n, fun _ _ => 1, fun z => fractionalCert_feasible_allOnes (ofTotal f) z, fun _ => by simp⟩
  obtain ⟨M, ⟨v, hv, hM⟩, hMlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (fractionalCertificate (ofTotal f)) hε')
  calc expectationalCertificate (ofTotal f) ≤ 2 * M * Real.sqrt s := hstep v M hv hM
    _ ≤ 2 * (fractionalCertificate (ofTotal f) + ε / (2 * Real.sqrt s)) * Real.sqrt s := by
        gcongr
    _ = 2 * fractionalCertificate (ofTotal f) * Real.sqrt s + ε := by
        field_simp [hsqrt_pos.ne']

/-- `C(f) ≤ R₀(f)` for every total Boolean function `f`: every tree in the support of a zero-error
randomized decision tree computes `f`, so its queried coordinates at `x` form a certificate. -/
theorem certificateComplexity_le_zeroErrorComplexity {n : ℕ} (f : BooleanFunction n) :
    (certificateComplexity f : ℝ) ≤ QueryComplexity.zeroErrorComplexity f := by
  refine QueryComplexity.le_zeroErrorComplexity fun μ c hμ hc => ?_
  obtain ⟨x, -, hx⟩ :=
    Finset.exists_max_image Finset.univ (certificateComplexityAt f) Finset.univ_nonempty
  have hcert_eq : certificateComplexity f = certificateComplexityAt f x :=
    le_antisymm (Finset.sup_le fun y hy => hx y hy)
      (certificateComplexityAt_le_certificateComplexity f x)
  rw [hcert_eq]
  have htree : ∀ t ∈ μ.weights.support, (certificateComplexityAt f x : ℝ) ≤ (t.cost x : ℝ) := by
    intro t ht
    have hcomp : t.Computes f := (RandomizedDecisionTree.computes_zero_iff.1 hμ) t ht
    have hisCert : IsCertificate f x (t.queries x) := by
      intro y hy
      rw [← hcomp x, ← hcomp y]
      exact DecisionTree.eval_eq_of_forall_mem_queries t (fun i hi => hy i hi)
    exact_mod_cast (certificateComplexityAt_le hisCert).trans (t.card_queries_le_cost x)
  calc (certificateComplexityAt f x : ℝ)
      = μ.weights.sum fun _ w => w * (certificateComplexityAt f x : ℝ) := by
        simp only [Finsupp.sum, ← Finset.sum_mul]
        rw [show (∑ i ∈ μ.weights.support, μ.weights i) = 1 from μ.total, one_mul]
    _ ≤ μ.weights.sum fun t w => w * (t.cost x : ℝ) :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (htree t ht) (μ.weights_nonneg t)
    _ = μ.expectedCost x := (RandomizedDecisionTree.expectedCost_eq_sum μ x).symm
    _ ≤ c := hc x

/-! ## Semantic API lemmas -/

theorem minimaxAdversary_eq_inv {n : ℕ} (f : PartialBooleanFunction n) :
    minimaxAdversary f = (minimaxAdversaryVal f)⁻¹ := rfl

theorem fractionalCertificateZero_eq_sInf {n : ℕ} (f : PartialBooleanFunction n) :
    fractionalCertificateZero f =
      sInf {M : ℝ | ∃ v : ZeroInputs f → Fin n → ℝ,
        (∀ x, IsFractionalCertAt f (zeroToDefined x) (v x)) ∧ ∀ x, ∑ i : Fin n, v x i ≤ M} := rfl

theorem classicalAdversaryPairScore_eq_sum {n : ℕ} {f : PartialBooleanFunction n}
    (p : DefinedInputs f → Fin n → ℝ) (x : ZeroInputs f) (y : OneInputs f) :
    classicalAdversaryPairScore p x y =
      ∑ i : Fin n,
        if x.1 i ≠ y.1 i then min (p (zeroToDefined x) i) (p (oneToDefined y) i) else 0 := rfl

theorem classicalAdversaryVal_eq_sSup {n : ℕ} (f : PartialBooleanFunction n) :
    classicalAdversaryVal f =
      sSup {ω : ℝ | ∃ p, IsPrivateStrategy f p ∧ ∀ x y, ω ≤ classicalAdversaryPairScore p x y} :=
  rfl

@[simp]
theorem sabotageCost_leaf {n : ℕ} (x y : BitString n) :
    sabotageCost (.leaf ()) x y = 0 := rfl

theorem sabotageCost_node {n : ℕ} (i : Fin n) (t₀ t₁ : DecisionTree (Fin n) Unit)
    (x y : BitString n) :
    sabotageCost (.node i t₀ t₁) x y =
      if x i ≠ y i then 1 else 1 + cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y) := rfl

@[simp]
theorem sabotageHits_leaf {n : ℕ} (x y : BitString n) :
    SabotageHits (.leaf ()) x y ↔ False := Iff.rfl

theorem sabotageHits_node {n : ℕ} (i : Fin n) (t₀ t₁ : DecisionTree (Fin n) Unit)
    (x y : BitString n) :
    SabotageHits (.node i t₀ t₁) x y ↔
      x i ≠ y i ∨ cond (x i) (SabotageHits t₁ x y) (SabotageHits t₀ x y) := Iff.rfl

theorem sabotageComplexity_eq_sInf {n : ℕ} (f : PartialBooleanFunction n) :
    sabotageComplexity f =
      sInf {c : ℝ | ∃ μ : StdSimplex ℝ (DecisionTree (Fin n) Unit),
        (∀ t ∈ μ.weights.support, SabotageSolves f t) ∧
        ∀ (x : ZeroInputs f) (y : OneInputs f), sabotageExpectedCost μ x.1 y.1 ≤ c} := rfl

end Papers.lipics_itcs_2023_32
